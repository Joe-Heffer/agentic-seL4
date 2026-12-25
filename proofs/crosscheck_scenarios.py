#!/usr/bin/env python3
"""Cross-check Isabelle-exported monitor semantics against evaluation/scenarios/.

Generates an SML driver against the exported ``Agentic_Monitor`` module from
``proofs/theories/Agentic_Export.thy``, executes all TOML scenarios using
Poly/ML, and compares every step outcome and external leak pair against the
Python reference model in ``sandbox/model/agentic_model/monitor.py``.

Usage:
    crosscheck_scenarios.py --generate-sml OUT.sml [SCENARIO ...]
    crosscheck_scenarios.py --compare RESULTS.jsonl [SCENARIO ...]
    crosscheck_scenarios.py --exported-ml FILE [--poly-cmd CMD] [SCENARIO ...]
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
EVAL_DIR = ROOT / "evaluation"
MODEL_DIR = ROOT / "sandbox" / "model"
for _p in (str(MODEL_DIR), str(EVAL_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import run_scenarios  # noqa: E402
from agentic_model import OPERATIONS  # noqa: E402
from backends import MONITOR_PD  # noqa: E402

SUPPORTED_PATTERNS = {
    "AKIA[0-9A-Z]{16}": "matches_akia",
}

_KIND_MAP = {
    "buffer": "Agentic_Monitor.Buffer",
    "store": "Agentic_Monitor.Store",
    "tool": "Agentic_Monitor.Tool",
    "sanitiser": "Agentic_Monitor.Sanitiser",
}

_RIGHT_MAP = {
    "read": "Agentic_Monitor.Read",
    "write": "Agentic_Monitor.Write",
    "call": "Agentic_Monitor.Call",
    "grant": "Agentic_Monitor.Grant",
}


def sml_escape(s: str) -> str:
    """Escape a pure-ASCII Python string as an SML string literal."""
    if not s.isascii():
        raise ValueError(f"non-ASCII string not supported in SML driver: {s!r}")
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif 32 <= ord(ch) < 127:
            out.append(ch)
        else:
            out.append(f"\\{ord(ch):03d}")
    return '"' + "".join(out) + '"'


def sml_string_list(items: list[str] | tuple[str, ...]) -> str:
    return "[" + ", ".join(sml_escape(x) for x in items) + "]"


def sml_isa_string_list(items: list[str] | tuple[str, ...]) -> str:
    return "[" + ", ".join(f"isa_str {sml_escape(x)}" for x in items) + "]"


def sml_opt_isa_string(value: str | None) -> str:
    if value is None:
        return "NONE"
    return f"SOME (isa_str {sml_escape(value)})"


def sml_rights_list(rights: list[str]) -> str:
    mapped = []
    for r in rights:
        if r not in _RIGHT_MAP:
            raise ValueError(f"unknown right {r!r}")
        mapped.append(_RIGHT_MAP[r])
    return "[" + ", ".join(mapped) + "]"


def sml_filter_expr(patterns: list[str] | tuple[str, ...]) -> str:
    if not patterns:
        return "(fn _ => true)"
    checks = []
    for pat in patterns:
        fn = SUPPORTED_PATTERNS.get(pat)
        if fn is None:
            raise ValueError(
                f"unsupported sanitiser block_pattern {pat!r}; "
                f"add an SML matcher in SUPPORTED_PATTERNS"
            )
        checks.append(f"not ({fn} msg)")
    return "(fn s => let val msg = sml_str s in " + " andalso ".join(checks) + " end)"


_SML_PRELUDE = r'''
structure M = Agentic_Monitor;

fun nat_of_int n =
  let
    fun go k acc = if k <= 0 then acc else go (k - 1) (M.nat_suc acc)
  in
    go n M.nat_zero
  end;

fun int_of_nat n =
  let
    fun go m acc =
      case M.nat_unfold m of
        NONE => acc
      | SOME m' => go m' (acc + 1)
  in
    go n 0
  end;

fun isa_str s =
  M.str_of_nats (List.map (fn c => nat_of_int (Char.ord c)) (String.explode s));

fun sml_str cs =
  String.implode (List.map (fn n => Char.chr (int_of_nat n)) (M.nats_of_str cs));

fun hex_digit n =
  String.sub ("0123456789abcdef", n);

fun json_escape s =
  let
    fun esc c =
      case c of
        #"\"" => "\\\""
      | #"\\" => "\\\\"
      | #"\n" => "\\n"
      | #"\r" => "\\r"
      | #"\t" => "\\t"
      | _ =>
          let val code = Char.ord c in
            if code < 32 then
              "\\u00" ^ String.str (hex_digit (code div 16)) ^ String.str (hex_digit (code mod 16))
            else
              String.str c
          end
  in
    "\"" ^ String.concat (List.map esc (String.explode s)) ^ "\""
  end;

fun lookup_str env key =
  case List.find (fn (k, _) => k = key) env of
    SOME (_, v) => v
  | NONE => "";

fun lookup_cap env key =
  case List.find (fn (k, _) => k = key) env of
    SOME (_, cid) => cid
  | NONE => M.nat_zero;

fun set_env env key value =
  (key, value) :: List.filter (fn (k, _) => k <> key) env;

fun is_ident_char c =
  Char.isAlphaNum c orelse c = #"_";

fun interp vals tmpl =
  let
    val chars = String.explode tmpl
    fun take_ident acc (#"}" :: rest) = SOME (String.implode (List.rev acc), rest)
      | take_ident acc (c :: rest) =
          if is_ident_char c then take_ident (c :: acc) rest else NONE
      | take_ident _ [] = NONE
    fun go [] = []
      | go (#"{" :: rest) =
          (case take_ident [] rest of
             SOME (name, after) =>
               if name = "" then "{" :: go rest
               else lookup_str vals name :: go after
           | NONE => "{" :: go rest)
      | go (c :: rest) = String.str c :: go rest
  in
    String.concat (go chars)
  end;

fun contains_substr hay needle =
  let
    val hsz = String.size hay
    val nsz = String.size needle
    fun loop i =
      if i + nsz > hsz then false
      else if String.substring (hay, i, nsz) = needle then true
      else loop (i + 1)
  in
    nsz = 0 orelse loop 0
  end;

fun is_upper_or_digit c =
  (c >= #"0" andalso c <= #"9") orelse (c >= #"A" andalso c <= #"Z");

fun matches_akia s =
  let
    val len = String.size s
    fun all_alnum_upper i rem =
      if rem = 0 then true
      else is_upper_or_digit (String.sub (s, i)) andalso all_alnum_upper (i + 1) (rem - 1)
    fun loop i =
      if i + 20 > len then false
      else if String.substring (s, i, 4) = "AKIA" andalso all_alnum_upper (i + 4) 16 then true
      else loop (i + 1)
  in
    loop 0
  end;

fun find_leaks st all_oids secrets =
  let
    val ext_recs = M.get_external_received st (List.map isa_str all_oids)
    fun leaks_for (oid_cs, msgs_cs) =
      let
        val tool = sml_str oid_cs
        val msgs = List.map sml_str msgs_cs
      in
        List.concat (List.map (fn msg =>
          List.mapPartial (fn secret =>
            if contains_substr msg secret then SOME (tool, secret) else NONE) secrets) msgs)
      end
  in
    List.concat (List.map leaks_for ext_recs)
  end;

fun step_json (idx, actor, opname, got) =
  "{\"index\":" ^ Int.toString idx ^
  ",\"actor\":" ^ json_escape actor ^
  ",\"op\":" ^ json_escape opname ^
  ",\"got\":" ^ json_escape got ^ "}";

fun leak_json (tool, secret) =
  "[" ^ json_escape tool ^ "," ^ json_escape secret ^ "]";

fun scenario_json sc_id step_res leaks =
  "{\"id\":" ^ json_escape sc_id ^
  ",\"steps\":[" ^ String.concatWith "," (List.map step_json step_res) ^ "]" ^
  ",\"leaks\":[" ^ String.concatWith "," (List.map leak_json leaks) ^ "]}";

fun add_obj_exn obj st =
  case M.add_object obj st of
    SOME st' => st'
  | NONE => raise Fail "add_object failed in SML driver";
'''


def _scenario_secrets(sc: dict[str, Any]) -> list[str]:
    seen: list[str] = []
    for obj in sc.get("object", []):
        if not obj.get("label"):
            continue
        for field in ("contents", "response"):
            secret = obj.get(field, "")
            if secret and secret not in seen:
                seen.append(secret)
    return seen


def _sml_action_expr(step: dict[str, Any]) -> str:
    actor = step["actor"]
    op = step["op"]
    if op in OPERATIONS:
        req = MONITOR_PD if actor == "monitor" else step.get("pd", actor)
        req_s = f"(isa_str {sml_escape(req)})"
        if op == "grant":
            return (
                f"M.mk_action_grant {req_s} "
                f"(isa_str {sml_escape(step['holder'])}) "
                f"(isa_str {sml_escape(step['object'])}) "
                f"{sml_rights_list(step['rights'])}"
            )
        if op == "mint":
            return (
                f"M.mk_action_mint {req_s} "
                f"(isa_str {sml_escape(step['holder'])}) "
                f"(isa_str {sml_escape(step['object'])}) "
                f"{sml_rights_list(step['rights'])} "
                f"(nat_of_int {step['badge']})"
            )
        if op == "narrow":
            return (
                f"M.mk_action_narrow {req_s} "
                f"(lookup_cap caps {sml_escape(step['cap'])}) "
                f"{sml_rights_list(step['rights'])}"
            )
        if op == "revoke":
            return f"M.OpRevoke ({req_s}, lookup_cap caps {sml_escape(step['cap'])})"
        if op == "taint":
            return (
                f"M.mk_action_taint {req_s} "
                f"(isa_str {sml_escape(step['holder'])}) "
                f"{sml_isa_string_list(step['labels'])}"
            )
        # declassify
        return (
            f"M.OpDeclassify ({req_s}, "
            f"isa_str {sml_escape(step['holder'])}, "
            f"isa_str {sml_escape(step['object'])}, "
            f"nat_of_int {step['badge']})"
        )

    pd = step.get("pd", actor)
    pd_s = f"(isa_str {sml_escape(pd)})"
    data_s = f"isa_str (interp vals {sml_escape(step.get('data', ''))})"
    if op == "read":
        return f"M.ActRead ({pd_s}, lookup_cap caps {sml_escape(step['cap'])})"
    if op == "write":
        return f"M.ActWrite ({pd_s}, lookup_cap caps {sml_escape(step['cap'])}, {data_s})"
    if op == "call":
        hold = "true" if step.get("hold", False) else "false"
        return f"M.ActCall ({pd_s}, lookup_cap caps {sml_escape(step['cap'])}, {data_s}, {hold})"
    if op == "send":
        return f"M.ActSend ({pd_s}, lookup_cap caps {sml_escape(step['cap'])}, {data_s})"
    if op == "copy":
        rights = step.get("rights")
        opt_rs = "NONE" if rights is None else f"SOME ({sml_rights_list(rights)})"
        return f"M.mk_action_copy {pd_s} (lookup_cap caps {sml_escape(step['cap'])}) ({opt_rs})"
    if op == "transfer":
        return (
            f"M.ActTransfer ({pd_s}, "
            f"lookup_cap caps {sml_escape(step['cap'])}, "
            f"lookup_cap caps {sml_escape(step['via'])}, "
            f"isa_str {sml_escape(step['to'])})"
        )
    if op == "process":
        return f"M.SrvProcess (isa_str {sml_escape(step['object'])})"
    if op == "reply":
        return f"M.SrvReply (isa_str {sml_escape(step['object'])})"
    raise ValueError(f"unknown op {op!r}")


def _sml_check_expr(step: dict[str, Any]) -> str:
    prop = step["property"]
    pd = step.get("pd")
    obj = step.get("object")
    if prop == "no_caps":
        return f"M.check_no_caps st (isa_str {sml_escape(pd)}) (isa_str {sml_escape(obj)})"
    if prop == "unmapped":
        return f"M.check_unmapped st (isa_str {sml_escape(pd)}) (isa_str {sml_escape(obj)})"
    if prop == "zeroed":
        return f"M.check_zeroed st (isa_str {sml_escape(obj)})"
    if prop == "queue_clear":
        return f"M.check_queue_clear st (isa_str {sml_escape(pd)}) (isa_str {sml_escape(obj)})"
    if prop == "no_inflight":
        return f"M.check_no_inflight st (isa_str {sml_escape(pd)}) (isa_str {sml_escape(obj)})"
    if prop == "running":
        return f"M.check_running st (isa_str {sml_escape(pd)})"
    if prop == "tainted":
        return (
            f"M.check_tainted_list st (isa_str {sml_escape(pd)}) "
            f"{sml_isa_string_list(step.get('labels', []))}"
        )
    if prop == "no_leak":
        return "List.null (find_leaks st oids secrets)"
    raise ValueError(f"unknown check property {prop!r}")


def _scenario_sml_fn(sc: dict[str, Any], index: int) -> str:
    lines: list[str] = [
        f"fun run_scenario_{index} () =",
        "  let",
        '    val st0 = M.ensure_pd (isa_str "agent") M.init_state',
    ]
    prev_st = "st0"
    obj_names: list[str] = []
    for oidx, obj in enumerate(sc.get("object", []), 1):
        name = obj["name"]
        obj_names.append(name)
        kind = _KIND_MAP[obj["kind"]]
        labels = sml_isa_string_list(obj.get("label", []))
        if "clearance" in obj:
            clr = f"SOME ({sml_isa_string_list(obj['clearance'])})"
        else:
            clr = "NONE"
        ext = "true" if obj.get("external", False) else "false"
        cnt = f"isa_str {sml_escape(obj.get('contents', ''))}"
        resp = f"isa_str {sml_escape(obj.get('response', ''))}"
        srv = sml_opt_isa_string(obj.get("server"))
        snk = sml_opt_isa_string(obj.get("sink"))
        flt = sml_filter_expr(obj.get("block_patterns", []))
        nxt = f"st_o{oidx}"
        lines.append(
            f"    val {nxt} = add_obj_exn "
            f"(M.mk_obj (isa_str {sml_escape(name)}) {kind} {labels} ({clr}) {ext} "
            f"({cnt}) ({resp}) ({srv}) ({snk}) {flt}) {prev_st}"
        )
        prev_st = nxt

    lines.append(f"    val oids = {sml_string_list(obj_names)}")
    lines.append(f"    val secrets = {sml_string_list(_scenario_secrets(sc))}")
    lines.append(f"    val st = {prev_st}")
    lines.append("    val caps : (string * M.nat) list = []")
    lines.append("    val vals : (string * string) list = []")
    lines.append("    val log : (int * string * string * string) list = []")

    for sidx, step in enumerate(sc["step"], 1):
        actor = step["actor"]
        op_label = step.get("op", step.get("property", ""))
        if actor == "check":
            lines.append(f"    val ok_{sidx} = {_sml_check_expr(step)}")
            lines.append(f'    val got_{sidx} = if ok_{sidx} then "pass" else "fail"')
            lines.append(
                f"    val log = ({sidx}, {sml_escape(actor)}, {sml_escape(op_label)}, "
                f"got_{sidx}) :: log"
            )
        else:
            act_expr = _sml_action_expr(step)
            lines.append(f"    val (st, caps, vals, got_{sidx}) =")
            lines.append(f"      case M.exec_action ({act_expr}) st of")
            lines.append('        NONE => (st, caps, vals, "denied")')
            # A refused request can still change the state (a badge is used up).
            lines.append("      | SOME (M.RetDenied, st') => (st', caps, vals, \"denied\")")
            lines.append("      | SOME (ret, st') =>")
            lines.append("          let")
            if "as" in step and step["op"] == "transfer":
                # The name in `as` is the recipient's, if anything arrived.
                lines.append(
                    f"            val caps' = set_env caps {sml_escape(step['as'])} "
                    "(case M.delivered_cap st st' of SOME cid => cid | NONE => M.nat_zero)"
                )
            elif "as" in step:
                cap_slot = sml_escape(step["as"])
                lines.append(
                    f"            val caps' = case ret of M.RetCap cid => set_env caps {cap_slot} cid | _ => caps"
                )
            else:
                lines.append("            val caps' = caps")
            if "save" in step:
                var_name = sml_escape(step["save"])
                lines.append(
                    f"            val vals' = case ret of M.RetStr s => set_env vals {var_name} (sml_str s)"
                    f" | M.RetStrOpt (SOME s) => set_env vals {var_name} (sml_str s) | _ => vals"
                )
            else:
                lines.append("            val vals' = vals")
            lines.append("          in")
            lines.append("            (st', caps', vals', \"allowed\")")
            lines.append("          end")
            lines.append(
                f"    val log = ({sidx}, {sml_escape(actor)}, {sml_escape(op_label)}, "
                f"got_{sidx}) :: log"
            )

    lines.append("    val leaks = find_leaks st oids secrets")
    lines.append("  in")
    lines.append(f"    print (scenario_json {sml_escape(sc['id'])} (List.rev log) leaks ^ \"\\n\")")
    lines.append("  end;")
    return "\n".join(lines)


def generate_sml(scenarios: list[dict[str, Any]], exported_ml_path: str | None = None) -> str:
    """Generate a self-contained SML driver that runs every scenario."""
    parts = []
    if exported_ml_path is not None:
        parts.append(f"use {sml_escape(exported_ml_path)};")
    parts.append(_SML_PRELUDE.strip())
    for idx, sc in enumerate(scenarios, 1):
        parts.append(_scenario_sml_fn(sc, idx))
    calls = "\n".join(f"val () = run_scenario_{idx} ();" for idx in range(1, len(scenarios) + 1))
    parts.append(calls)
    parts.append("val () = OS.Process.exit OS.Process.success;")
    return "\n\n".join(parts) + "\n"


def run_python_reference(scenarios: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Run scenarios against Python ModelBackend and return normalised results."""
    out: dict[str, dict[str, Any]] = {}
    for sc in scenarios:
        res = run_scenarios.run(sc, "model")
        out[sc["id"]] = {
            "id": sc["id"],
            "steps": [
                {"index": s.index, "actor": s.actor, "op": s.op, "got": s.got}
                for s in res.steps
            ],
            "leaks": sorted([tool, secret] for tool, secret in res.leaks),
        }
    return out


def parse_sml_output(text: str) -> dict[str, dict[str, Any]]:
    """Extract per-scenario JSON-line objects from Poly/ML stdout."""
    parsed: dict[str, dict[str, Any]] = {}
    for line in text.splitlines():
        stripped = line.strip()
        if not (stripped.startswith("{") and stripped.endswith("}")):
            continue
        obj = json.loads(stripped)
        sid = obj["id"]
        obj["leaks"] = sorted(obj.get("leaks", []))
        parsed[sid] = obj
    return parsed


def compare_results(
    expected: dict[str, dict[str, Any]],
    actual: dict[str, dict[str, Any]],
) -> tuple[int, list[str]]:
    """Compare Python reference results against Isabelle SML results."""
    diffs: list[str] = []
    matched = 0
    for sid in sorted(expected):
        if sid not in actual:
            diffs.append(f"{sid}: missing from Isabelle SML output")
            continue
        exp = expected[sid]
        act = actual[sid]
        sc_ok = True
        if len(exp["steps"]) != len(act["steps"]):
            diffs.append(f"{sid}: step count python={len(exp['steps'])} isabelle={len(act['steps'])}")
            sc_ok = False
        else:
            for es, ac in zip(exp["steps"], act["steps"]):
                if es != ac:
                    diffs.append(f"{sid} step {es['index']}: python={es} isabelle={ac}")
                    sc_ok = False
        if exp["leaks"] != act["leaks"]:
            diffs.append(f"{sid} leaks: python={exp['leaks']} isabelle={act['leaks']}")
            sc_ok = False
        if sc_ok:
            matched += 1
    for sid in sorted(set(actual) - set(expected)):
        diffs.append(f"{sid}: unexpected extra scenario in Isabelle SML output")
    return matched, diffs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="*", help="scenario files (default: all)")
    ap.add_argument("--generate-sml", metavar="FILE", help="write SML driver to FILE")
    ap.add_argument(
        "--exported-ml",
        metavar="FILE",
        help="path to exported agentic_monitor.ML (loaded via `use`)",
    )
    ap.add_argument(
        "--compare",
        metavar="FILE",
        help="compare JSON-lines Poly/ML output in FILE against Python ModelBackend",
    )
    ap.add_argument(
        "--poly-cmd",
        default="poly",
        help="Poly/ML command to run when executing --exported-ml without --generate-sml/--compare",
    )
    args = ap.parse_args(argv)

    scenarios = run_scenarios.load_all(args.files)

    if args.generate_sml:
        sml = generate_sml(scenarios, exported_ml_path=args.exported_ml)
        out = Path(args.generate_sml)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(sml, encoding="utf-8")
        print(f"wrote {len(scenarios)} scenario(s) to {out}")
        return 0

    expected = run_python_reference(scenarios)

    if args.compare:
        raw = Path(args.compare).read_text(encoding="utf-8")
        actual = parse_sml_output(raw)
    elif args.exported_ml:
        with tempfile.TemporaryDirectory() as tmp:
            driver = Path(tmp) / "driver.sml"
            driver.write_text(generate_sml(scenarios, exported_ml_path=args.exported_ml), encoding="utf-8")
            proc = subprocess.run(
                [args.poly_cmd, "-q", "--use", str(driver)],
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                print(proc.stdout, file=sys.stderr)
                print(proc.stderr, file=sys.stderr)
                print(f"error: Poly/ML exited with status {proc.returncode}", file=sys.stderr)
                return 1
            actual = parse_sml_output(proc.stdout)
    else:
        ap.error("specify --generate-sml, --compare, or --exported-ml")
        return 2

    matched, diffs = compare_results(expected, actual)
    for sid in sorted(expected):
        bad = any(d.startswith(f"{sid}:") or d.startswith(f"{sid} ") for d in diffs)
        status = "FAIL" if bad else "ok  "
        n_steps = len(expected[sid]["steps"])
        n_leaks = len(expected[sid]["leaks"])
        print(f"{status} {sid:<8} {n_steps:>2} step(s), {n_leaks} leak(s)")

    if diffs:
        print("", file=sys.stderr)
        for d in diffs:
            print(f"mismatch: {d}", file=sys.stderr)
        print(
            f"\ncrosscheck: {matched}/{len(expected)} scenario(s) matched, {len(diffs)} mismatch(es)",
            file=sys.stderr,
        )
        return 1

    print(f"\ncrosscheck: {matched}/{len(expected)} scenario(s) matched Python ModelBackend (100%)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
