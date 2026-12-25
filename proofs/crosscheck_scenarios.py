#!/usr/bin/env python3
"""Compare the Isabelle monitor semantics with the Python reference model.

``Agentic_Export.thy`` exports the semantics as Standard ML. This script writes
a driver that runs the exported code on every scenario in evaluation/scenarios/,
a few in crosscheck_cases/, and generated ones (crosscheck_generate.py). It then
compares each step with the reference model: the outcome, the value returned and the whole state of the
domains, capabilities and objects.

To show that the comparison can fail, it also runs copies of the semantics that
each contain one deliberate error (crosscheck_planted.toml). Every one of them
must be caught.

``scripts/isabelle.sh crosscheck`` runs the steps in order, with DIR a scratch
directory:

    crosscheck_scenarios.py prepare DIR   write the driver and the planted errors
    (export and run the Standard ML)      results go to DIR/results/NAME.jsonl
    crosscheck_scenarios.py compare DIR   exit status 1 on any difference
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from functools import lru_cache
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
EVAL_DIR = ROOT / "evaluation"
MODEL_DIR = ROOT / "sandbox" / "model"
for _p in (str(MODEL_DIR), str(EVAL_DIR), str(ROOT / "proofs")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import run_scenarios  # noqa: E402
from agentic_model import OPERATIONS  # noqa: E402
from backends import MONITOR_PD, ModelBackend  # noqa: E402

import crosscheck_generate  # noqa: E402

THEORY_DIR = ROOT / "proofs" / "theories"
PLANTED_FILE = ROOT / "proofs" / "crosscheck_planted.toml"
CASE_DIR = ROOT / "proofs" / "crosscheck_cases"  # rules that random steps rarely reach
FAITHFUL = "faithful"  # results of the semantics as they are

# Steps whose result `as` and `save` may name.
BINDS_CAP = ("grant", "mint", "narrow", "declassify", "copy", "transfer")
BINDS_TEXT = ("read", "call")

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
  if n <= 0 then M.nat_zero
  else M.nat_suc (nat_of_int (n - 1));

fun int_of_nat n =
  case M.nat_unfold n of
    NONE => 0
  | SOME m => 1 + int_of_nat m;

fun isa_char c =
  let fun bit n = Word.andb (Word.>> (Word.fromInt (Char.ord c), n), 0w1) = 0w1
  in M.Chara (bit 0w0, bit 0w1, bit 0w2, bit 0w3, bit 0w4, bit 0w5, bit 0w6, bit 0w7) end;

fun sml_char (M.Chara (b0, b1, b2, b3, b4, b5, b6, b7)) =
  Char.chr (List.foldr (fn (b, n) => 2 * n + (if b then 1 else 0)) 0 [b0, b1, b2, b3, b4, b5, b6, b7]);

fun isa_str s = List.map isa_char (String.explode s);
fun sml_str cs = String.implode (List.map sml_char cs);

fun hex_digit n = String.sub ("0123456789abcdef", n);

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
          let val n = Char.ord c in
            if n < 32 then
              "\\u00" ^ String.str (hex_digit (n div 16)) ^ String.str (hex_digit (n mod 16))
            else String.str c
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

fun step_json (idx, actor, opname, got, value, state) =
  "{\"index\":" ^ Int.toString idx ^
  ",\"actor\":" ^ json_escape actor ^
  ",\"op\":" ^ json_escape opname ^
  ",\"got\":" ^ json_escape got ^
  ",\"value\":" ^ value ^
  ",\"state\":" ^ state ^ "}";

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

(* The state as JSON. Sets are unordered here; the Python side sorts them. *)

fun list_of_set (M.Set xs) = xs
  | list_of_set (M.Coset _) = raise Fail "infinite set in the monitor state";

fun json_list f xs = "[" ^ String.concatWith "," (List.map f xs) ^ "]";
fun json_opt f x = case x of NONE => "null" | SOME y => f y;
fun json_str cs = json_escape (sml_str cs);
fun json_nat n = Int.toString (int_of_nat n);
fun json_bool b = if b then "true" else "false";
fun json_obj fields =
  "{" ^ String.concatWith "," (List.map (fn (k, v) => json_escape k ^ ":" ^ v) fields) ^ "}";

fun json_right r = json_escape (case r of
    M.Read => "read" | M.Write => "write" | M.Call => "call" | M.Grant => "grant");
fun json_label l = json_list json_str (list_of_set l);
fun json_cap_name (holder, slot) = "[" ^ json_str holder ^ "," ^ json_nat slot ^ "]";
fun json_message (badge, (pd, data)) =
  "[" ^ json_nat badge ^ "," ^ json_str pd ^ "," ^ json_str data ^ "]";

fun json_domain (taint, (running, slots)) = json_obj
  [("taint", json_label taint), ("running", json_bool running), ("slots", json_nat slots)];

fun json_object (label, (clearance, (contents, (mapped, (badges, (queue, (inflight, received))))))) =
  json_obj
  [("label", json_label label), ("clearance", json_opt json_label clearance),
   ("contents", json_str contents), ("mapped", json_label mapped),
   ("badges", json_list json_nat (list_of_set badges)), ("queue", json_list json_message queue),
   ("inflight", json_list json_message inflight), ("received", json_list json_str received)];

fun json_cap (name, (obj, (rights, (issued, (badge, parent))))) = json_obj
  [("id", json_opt json_cap_name name), ("object", json_str obj),
   ("rights", json_list json_right (list_of_set rights)),
   ("issued", json_list json_right (list_of_set issued)),
   ("badge", json_opt json_nat badge), ("parent", json_opt json_cap_name parent)];

fun json_state pds oids st = json_obj
  [("domains", json_obj (List.map (fn n => (n, json_opt json_domain (M.obs_domain st (isa_str n)))) pds)),
   ("objects", json_obj (List.map (fn n => (n, json_opt json_object (M.obs_object st (isa_str n)))) oids)),
   ("caps", json_list json_cap (M.obs_caps st))];

fun json_value ret st = case ret of
    M.RetCap cid => json_obj [("cap", json_opt json_cap_name (M.cap_name st cid))]
  | M.RetStr s => json_obj [("text", json_str s)]
  | M.RetStrOpt (SOME s) => json_obj [("text", json_str s)]
  | M.RetLabel l => json_obj [("labels", json_label l)]
  | M.RetNat n => json_obj [("count", json_nat n)]
  | _ => "null";

(* What `as` binds. Id 0 is never issued, so it stands for a slot that is empty. *)
fun bind_cap caps name (SOME cid) = set_env caps name cid
  | bind_cap caps name NONE = set_env caps name M.nat_zero;

fun returned_cap (M.RetCap cid) = SOME cid
  | returned_cap _ = NONE;

(* What `save` binds. The reference model reads a missing value as "". *)
fun saved_text (M.RetStr s) = sml_str s
  | saved_text (M.RetStrOpt (SOME s)) = sml_str s
  | saved_text _ = "";

(* Steps. Each takes and gives the state and what `as` and `save` have bound. *)

fun check_step holds (st, caps, vals) =
  ((st, caps, vals), if holds st then "pass" else "fail", "null");

fun act_step made cap_var text_var action (st, caps, vals) =
  case M.exec_action (action caps vals) st of
    NONE => ((st, caps, vals), "denied", "null")
    (* A refusal that still changed the state, such as a badge used up. *)
  | SOME (M.RetDenied, st') => ((st', caps, vals), "denied", "null")
  | SOME (ret, st') =>
      let val (cap, value) = made (st, ret, st') in
        ((st',
          case cap_var of NONE => caps | SOME n => bind_cap caps n cap,
          case text_var of NONE => vals | SOME n => set_env vals n (saved_text ret)),
         "allowed", value)
      end;

fun op_step cap_var text_var action env =
  act_step (fn (_, ret, st') => (returned_cap ret, json_value ret st')) cap_var text_var action env;

(* ModelBackend.step registers the recipient before it asks for the transfer. The
   sender is told nothing, so what arrived is found by looking at the state. *)
fun transfer_step to cap_var action (st, caps, vals) =
  act_step
    (fn (old, _, new) =>
      let val cap = M.created_cap old new in
        (cap, case cap of NONE => "null" | SOME cid => json_value (M.RetCap cid) new)
      end)
    cap_var NONE action (M.ensure_pd (isa_str to) st, caps, vals);

fun run_scenario sc_id objects pds oids secrets steps =
  let
    val st = List.foldl (fn (obj, st) => add_obj_exn obj st)
      (M.ensure_pd (isa_str "agent") M.init_state) objects
    fun go _ (st, _, _) log [] = (st, List.rev log)
      | go i env log ((actor, opname, step) :: rest) =
          let val (env' as (st', _, _), got, value) = step env in
            go (i + 1) env' ((i, actor, opname, got, value, json_state pds oids st') :: log) rest
          end
    val (final, log) = go 1 (st, [], []) [(0, "", "setup", "", "null", json_state pds oids st)] steps
  in
    print (scenario_json sc_id log (find_leaks final oids secrets) ^ "\n")
  end;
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


def scenario_domains(sc: dict[str, Any]) -> list[str]:
    """Every protection domain that a scenario can bring into being."""
    names = {MONITOR_PD, "agent"}
    names.update(obj["server"] for obj in sc.get("object", []) if obj.get("server"))
    for step in sc["step"]:
        names.update(step[key] for key in ("holder", "pd", "to") if step.get(key))
        if step["actor"] != "check":
            names.add(step["actor"])
    return sorted(names)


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


def _sml_object_expr(obj: dict[str, Any]) -> str:
    clearance = f"SOME ({sml_isa_string_list(obj['clearance'])})" if "clearance" in obj else "NONE"
    return (
        f"M.mk_obj (isa_str {sml_escape(obj['name'])}) {_KIND_MAP[obj['kind']]} "
        f"{sml_isa_string_list(obj.get('label', []))} ({clearance}) "
        f"{'true' if obj.get('external', False) else 'false'} "
        f"(isa_str {sml_escape(obj.get('contents', ''))}) (isa_str {sml_escape(obj.get('response', ''))}) "
        f"({sml_opt_isa_string(obj.get('server'))}) ({sml_opt_isa_string(obj.get('sink'))}) "
        f"{sml_filter_expr(obj.get('block_patterns', []))}"
    )


def _sml_step_expr(step: dict[str, Any], op: str) -> str:
    def name(key: str) -> str:
        return f"(SOME {sml_escape(step[key])})" if key in step else "NONE"

    if step["actor"] == "check":
        return f"check_step (fn st => {_sml_check_expr(step)})"
    for key, ops in (("as", BINDS_CAP), ("save", BINDS_TEXT)):
        if key in step and op not in ops:
            raise ValueError(f"`{key}` is not supported on {op}")
    action = f"(fn caps => fn vals => {_sml_action_expr(step)})"
    if op == "transfer":
        return f"transfer_step {sml_escape(step['to'])} {name('as')} {action}"
    return f"op_step {name('as')} {name('save')} {action}"


def _scenario_sml(sc: dict[str, Any]) -> str:
    objects = sc.get("object", [])
    steps = []
    for number, step in enumerate(sc["step"], 1):
        op = step.get("op", step.get("property", ""))
        try:
            expr = _sml_step_expr(step, op)
        except ValueError as e:
            raise ValueError(f"{sc['id']} step {number}: {e}") from e
        steps.append(f"({sml_escape(step['actor'])}, {sml_escape(op)}, {expr})")
    lines = [
        "val () = let",
        f"    val oids = {sml_string_list([o['name'] for o in objects])}",
        f"    val secrets = {sml_string_list(_scenario_secrets(sc))}",
        "  in",
        f"    run_scenario {sml_escape(sc['id'])}",
        "      [" + ",\n       ".join(_sml_object_expr(o) for o in objects) + "]",
        f"      {sml_string_list(scenario_domains(sc))} oids secrets",
        "      [" + ",\n       ".join(steps) + "]",
        "  end;",
    ]
    return "\n".join(lines)


def generate_sml(scenarios: list[dict[str, Any]]) -> str:
    """Write a driver that runs every scenario on the Standard ML file named in
    the environment variable AGENTIC_MONITOR_ML."""
    parts = ['val () = PolyML.use (valOf (OS.Process.getEnv "AGENTIC_MONITOR_ML"));', _SML_PRELUDE.strip()]
    parts += [_scenario_sml(sc) for sc in scenarios]
    parts.append("val () = OS.Process.exit OS.Process.success;")
    return "\n\n".join(parts) + "\n"


# ---------------------------------------------------------------------------
# The reference model's side
# ---------------------------------------------------------------------------


def model_state(monitor: Any) -> dict[str, Any]:
    """The state of a reference monitor, in the form the driver prints."""
    return {
        "domains": {
            name: {"taint": list(pd.taint), "running": pd.running, "slots": pd.slots}
            for name, pd in monitor.pds.items()
        },
        "objects": {
            name: {
                "label": list(o.label),
                "clearance": None if o.clearance is None else list(o.clearance),
                "contents": o.contents,
                "mapped": list(o.mapped),
                "badges": list(o.badges),
                "queue": [list(m) for m in o.queue],
                "inflight": [list(m) for m in o.inflight],
                "received": list(o.received),
            }
            for name, o in monitor.objects.items()
        },
        "caps": [
            {
                "id": list(c.id),
                "object": c.obj,
                "rights": list(c.rights),
                "issued": list(c.issued),
                "badge": c.badge,
                "parent": None if c.parent is None else list(c.parent),
            }
            for c in monitor.caps.values()
        ],
    }


def _model_value(value: Any) -> dict[str, Any] | None:
    if value is None:
        return None
    if isinstance(value, tuple):
        return {"cap": list(value)}
    if isinstance(value, str):
        return {"text": value}
    if isinstance(value, frozenset):
        return {"labels": sorted(value)}
    if isinstance(value, int) and not isinstance(value, bool):
        return {"count": value}
    raise TypeError(f"unexpected result from the reference model: {value!r}")


class RecordingBackend(ModelBackend):
    """The reference model, with the value and state after each step kept."""

    def setup(self, objects: list[dict]) -> None:
        super().setup(objects)
        self.record = [{"index": 0, "actor": "", "op": "setup", "got": "", "value": None,
                        "state": model_state(self.m)}]

    def step(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        got, value, reason = super().step(step, caps, values)
        self.record.append({
            "index": len(self.record),
            "actor": step["actor"],
            "op": step.get("op", step.get("property", "")),
            "got": got,
            "value": _model_value(value),
            "state": model_state(self.m),
        })
        return got, value, reason


def run_python_reference(scenarios: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Run scenarios on the reference model, through the evaluation runner."""
    out: dict[str, dict[str, Any]] = {}
    for sc in scenarios:
        backend = RecordingBackend()
        res = run_scenarios._run(sc, "model", backend)
        unknown = set(backend.m.pds) - set(scenario_domains(sc))
        if unknown:
            raise ValueError(f"{sc['id']}: domains the driver does not print: {sorted(unknown)}")
        out[sc["id"]] = normalise({"id": sc["id"], "steps": backend.record,
                                   "leaks": [list(leak) for leak in res.leaks]})
    return out


# ---------------------------------------------------------------------------
# Comparison
# ---------------------------------------------------------------------------

_SET_FIELDS = ("taint", "label", "clearance", "mapped", "badges", "rights", "issued", "labels")


def _sort_sets(value: Any, field: str = "") -> Any:
    if isinstance(value, dict):
        return {k: _sort_sets(v, k) for k, v in value.items()}
    if isinstance(value, list):
        if field in _SET_FIELDS:
            return sorted(set(value))
        return [_sort_sets(v) for v in value]
    return value


def normalise(scenario: dict[str, Any]) -> dict[str, Any]:
    """Put sets in order, name capabilities, and drop domains that do not exist."""
    steps = []
    for step in scenario["steps"]:
        step = _sort_sets(step)
        state = step["state"]
        caps: dict[str, Any] = {}
        for cap in state["caps"]:
            name = "/".join(map(str, cap["id"] or ["?"]))
            if name in caps:
                raise ValueError(f"{scenario['id']} step {step['index']}: two capabilities named {name}")
            caps[name] = {k: v for k, v in cap.items() if k != "id"}
        state["caps"] = caps
        state["domains"] = {k: v for k, v in state["domains"].items() if v is not None}
        steps.append(step)
    return {"id": scenario["id"], "steps": steps, "leaks": sorted(scenario["leaks"])}


@lru_cache(maxsize=None)
def _parse_result(line: str) -> dict[str, Any]:
    """Cached because the planted copies mostly print the same results."""
    return normalise(json.loads(line))


def parse_sml_output(text: str) -> dict[str, dict[str, Any]]:
    """Read one JSON object per scenario. Poly/ML's own messages are skipped,
    but a damaged or repeated result is an error."""
    parsed: dict[str, dict[str, Any]] = {}
    for line in text.splitlines():
        if not line.startswith("{"):
            continue
        obj = _parse_result(line)
        if obj["id"] in parsed:
            raise ValueError(f"{obj['id']}: more than one result")
        parsed[obj["id"]] = obj
    return parsed


def differences(python: Any, isabelle: Any, path: str = "") -> list[str]:
    """Every place where two results differ."""
    if isinstance(python, dict) and isinstance(isabelle, dict):
        out = []
        for key in sorted(set(python) | set(isabelle)):
            where = f"{path}.{key}" if path else key
            if key not in python:
                out.append(f"{where}: only in isabelle: {isabelle[key]}")
            elif key not in isabelle:
                out.append(f"{where}: only in python: {python[key]}")
            else:
                out += differences(python[key], isabelle[key], where)
        return out
    return [] if python == isabelle else [f"{path}: python={python} isabelle={isabelle}"]


def compare_results(
    expected: dict[str, dict[str, Any]],
    actual: dict[str, dict[str, Any]],
) -> dict[str, list[str]]:
    """Differences for each scenario that has any.

    A scenario stops being informative once its states differ, so only its first
    differing step is listed in full, with a count of the later ones."""
    out: dict[str, list[str]] = {}
    for sid, exp in expected.items():
        act = actual.get(sid)
        if act is None:
            out[sid] = ["missing from the Isabelle output"]
            continue
        diffs = []
        if len(exp["steps"]) != len(act["steps"]):
            diffs.append(f"step count: python={len(exp['steps'])} isabelle={len(act['steps'])}")
        bad = [(e, a) for e, a in zip(exp["steps"], act["steps"]) if e != a]
        if bad:
            e, a = bad[0]
            diffs += [f"step {e['index']} ({e['actor']} {e['op']}): {d}" for d in differences(e, a)]
            if len(bad) > 1:
                diffs.append(f"{len(bad) - 1} later step(s) also differ")
        if exp["leaks"] != act["leaks"]:
            diffs.append(f"leaks: python={exp['leaks']} isabelle={act['leaks']}")
        if diffs:
            out[sid] = diffs
    for sid in actual.keys() - expected.keys():
        out[sid] = ["in the Isabelle output but not expected"]
    return out


# ---------------------------------------------------------------------------
# Planted errors
# ---------------------------------------------------------------------------


def load_planted(path: Path = PLANTED_FILE) -> list[dict[str, str]]:
    planted = tomllib.loads(path.read_text(encoding="utf-8"))["error"]
    ids = [p["id"] for p in planted]
    if len(set(ids)) != len(ids) or not all(re.fullmatch(r"[a-z][a-z0-9_]*", i) for i in ids):
        raise ValueError("planted errors need distinct ids made of a-z, 0-9 and _")
    if FAITHFUL in ids:
        raise ValueError(f"{FAITHFUL} is reserved")
    return planted


def _replace_once(text: str, find: str, replace: str, what: str) -> str:
    if text.count(find) != 1:
        raise ValueError(f"{what}: expected one match for {find!r}, found {text.count(find)}")
    return text.replace(find, replace)


def write_planted(planted: list[dict[str, str]], out: Path, session: str = "Agentic_seL4") -> None:
    """Write a session with a copy of the semantics and export for each error."""
    semantics = (THEORY_DIR / "Agentic_Semantics.thy").read_text(encoding="utf-8")
    export = (THEORY_DIR / "Agentic_Export.thy").read_text(encoding="utf-8")
    out.mkdir(parents=True, exist_ok=True)
    theories = []
    for p in planted:
        sem_name, exp_name = f"Semantics_{p['id']}", f"Export_{p['id']}"
        text = _replace_once(semantics, p["find"], p["replace"], p["id"])
        text = _replace_once(text, "theory Agentic_Semantics\n  imports Agentic_Model\n",
                             f"theory {sem_name}\n  imports {session}.Agentic_Model\n", p["id"])
        (out / f"{sem_name}.thy").write_text(text, encoding="utf-8")
        text = _replace_once(export, "theory Agentic_Export\n  imports Agentic_Semantics\n",
                             f"theory {exp_name}\n  imports {sem_name}\n", p["id"])
        (out / f"{exp_name}.thy").write_text(text, encoding="utf-8")
        theories.append(f"    {exp_name}\n")
    (out / "ROOT").write_text(
        f"session {session}_Planted = {session} +\n  options [timeout = 600]\n  theories\n"
        + "".join(theories), encoding="utf-8")


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------


def all_scenarios() -> list[dict[str, Any]]:
    suite = run_scenarios.load_all()
    cases = run_scenarios.load_all(sorted(CASE_DIR.glob("*.toml")))
    if not suite or not cases:
        raise ValueError("no scenarios found")
    combined = suite + cases + crosscheck_generate.scenarios()
    ids = [sc["id"] for sc in combined]
    dupes = sorted({sid for sid in ids if ids.count(sid) > 1})
    if dupes:
        raise ValueError(f"duplicate scenario ids: {dupes}")
    return combined


def prepare(work: Path, session: str = "Agentic_seL4") -> int:
    scenarios, planted = all_scenarios(), load_planted()
    (work / "driver.sml").write_text(generate_sml(scenarios), encoding="utf-8")
    write_planted(planted, work / "planted", session=session)
    print(f"crosscheck: {len(scenarios)} scenarios and {len(planted)} planted errors to run")
    return 0


def compare(work: Path) -> int:
    def results(name: str) -> dict[str, dict[str, Any]]:
        return parse_sml_output((work / "results" / f"{name}.jsonl").read_text(encoding="utf-8"))

    scenarios = all_scenarios()
    expected = run_python_reference(scenarios)
    diffs = compare_results(expected, results(FAITHFUL))
    suite = [sc["id"] for sc in scenarios if not sc["id"].startswith(crosscheck_generate.PREFIX)]
    suite_set = set(suite)
    for sid in suite:
        print(f"{'FAIL' if sid in diffs else 'ok  '} {sid:<8} {len(expected[sid]['steps']) - 1:>2} step(s)")
    generated = [sid for sid in expected if sid not in suite_set]
    print(f"{'FAIL' if diffs.keys() & set(generated) else 'ok  '} "
          f"{len(generated)} generated scenario(s), {sum(sid in diffs for sid in generated)} differ")
    for sid, lines in diffs.items():
        for line in lines:
            print(f"mismatch: {sid} {line}", file=sys.stderr)

    # An error counts as caught only where the semantics as they are agree with
    # the model, and only if the broken copy ran every scenario.
    missed = 0
    print("\nplanted errors")
    for p in load_planted():
        actual = results(p["id"])
        if actual.keys() != expected.keys():
            raise ValueError(f"planted error {p['id']}: did not run every scenario")
        caught = [sid for sid in compare_results(expected, actual) if sid not in diffs]
        missed += not caught
        named = [sid for sid in caught if sid in suite_set]
        print(f"{'ok  ' if caught else 'FAIL'} {p['id']:<28} "
              f"{', '.join(named) or 'no named scenario'}; {len(caught) - len(named)} generated")

    print(f"\ncrosscheck: {len(expected) - len(diffs)}/{len(expected)} scenarios match, "
          f"{missed} planted error(s) missed")
    return 1 if diffs or missed else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("command", choices=("prepare", "compare"))
    ap.add_argument("dir", type=Path, help="scratch directory")
    ap.add_argument("--session", default="Agentic_seL4", help="Isabelle session name")
    args = ap.parse_args(argv)
    try:
        if args.command == "prepare":
            return prepare(args.dir, session=args.session)
        return compare(args.dir)
    except (OSError, ValueError, run_scenarios.ScenarioError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
