"""Reject ML in theories, apart from the reviewed checks in Agentic_Checks.thy.

ML is the language Isabelle is written in. ML in a theory can switch off proof
checking or replace the function that reports oracles, after which a false
theorem builds. A list of forbidden ML names is easy to get round, so this
allows no ML at all:

* Only commands on ``ALLOWED`` may be used. Every other command of Isabelle's
  ``Main`` is rejected, whether or not it is known to run ML.
* Proof methods that take ML are rejected, and so are document antiquotations
  that are not on ``ALLOWED_ANTIQUOTATIONS``: ``text`` runs the ML inside
  ``@{ML ...}`` and the proof inside ``@{lemma ...}``.
* Text that Isabelle may read differently from this script is rejected.

The exception is the ML of ``Agentic_Checks.thy``. Each block must match reviewed
text, not only be in that file.
"""

from __future__ import annotations

import hashlib
import re

from prover.extraction import mask_source

CHECK_THEORY = "Agentic_Checks"

# ALLOWED and OTHER_COMMANDS are together every command of Main in this version.
# When it changes, list the commands again, and check each new one before allowing it:
#   isabelle ML_process -l HOL -e 'List.app writeln (Keyword.dest_commands
#     (Thy_Header.get_keywords (Thy_Info.get_theory "Main")))'
ISABELLE_VERSION = "Isabelle2025-2"
ALLOWED = frozenset(
    """
    chapter section subsection subsubsection paragraph subparagraph text txt text_raw
    theory end context locale class bundle open_bundle unbundle experiment notepad
    instantiation instance interpretation global_interpretation sublocale subclass overloading
    lemma theorem corollary proposition schematic_goal lemmas named_theorems declare
    abbreviation axiomatization bnf coinductive coinductive_set codatatype consts copy_bnf
    datatype definition free_constructors fun fun_cases function inductive inductive_cases
    inductive_set inductive_simps lift_bnf lift_definition partial_function primcorec
    primcorecursive primrec quotient_definition quotient_type record setup_lifting
    specification termination type_synonym typedecl typedef
    adhoc_overloading alias default_sort hide_class hide_const hide_fact hide_type
    no_adhoc_overloading no_notation no_syntax no_translations no_type_notation nonterminal
    notation syntax syntax_consts syntax_types translations type_alias type_notation
    also apply apply_end assume back by case consider defer define done finally fix from
    have hence include including interpret let moreover next note obtain oops prefer
    presume proof qed show sorry subgoal supply then thus ultimately unfolding using with write
    export_code find_consts find_theorems nitpick prop quickcheck sledgehammer term thm
    thm_deps thm_oracles try try0 typ unused_thms value
    """.split()
)
OTHER_COMMANDS = frozenset(
    """
    ML ML_command ML_export ML_file ML_file_debug ML_file_no_debug ML_prf ML_val ROOTS_file
    SML_export SML_file SML_file_debug SML_file_no_debug SML_import attribute_setup
    bibtex_file class_deps code_datatype code_deps code_identifier code_monad code_pred
    code_printing code_reflect code_reserved code_thms compile_generated_files
    datatype_compat declaration export_generated_files external_file extract extract_type
    find_unused_assms full_prf functor generate_file help judgment lifting_forget
    lifting_update local_setup locale_deps method_setup nitpick_params nunchaku
    nunchaku_params old_rep_datatype oracle parse_ast_translation parse_translation prf
    print_ML_antiquotations print_abbrevs print_antiquotations print_ast_translation
    print_attributes print_bnfs print_bundles print_case_translations print_cases
    print_claset print_classes print_codeproc print_codesetup print_coercions
    print_commands print_context print_context_tracing print_definitions print_defn_rules
    print_facts print_induct_rules print_inductives print_interps print_locale
    print_locales print_methods print_options print_orders print_quot_maps
    print_quotconsts print_quotients print_quotientsQ3 print_quotmapsQ3 print_record
    print_rules print_simpset print_state print_statement print_syntax print_term_bindings
    print_theorems print_theory print_trans_rules print_translation quickcheck_generator
    quickcheck_params realizability realizers scala_build_generated_files setup
    simproc_setup sledgehammer_params smt_status solve_direct syntax_declaration thy_deps
    typed_print_translation values welcome
    """.split()
)
ML_METHODS = frozenset({"tactic", "raw_tactic"})
# Formatting, and antiquotations that print a term, type or fact.
ALLOWED_ANTIQUOTATIONS = frozenset(
    "bold cancel const descr emph enum footnote item prop term text theory_text thm typ verbatim".split()
)

# Isabelle needs no space before a command, so 5ML and simp-ML are both read as ML.
_NAME_RE = re.compile(r"[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z][A-Za-z0-9_']*)*")
_QUOTED_METHOD_RE = re.compile(r'(?:["`]|\\<open>)\s*(?:[\w\']+\.)*(?:raw_)?tactic\s*(?:["`]|\\<close>)')
_ANTIQUOTATION_RE = re.compile(
    r'@\{\s*([A-Za-z][\w.\']*(?=[\s\[\}"`]|\\<open>|$))?|\\<\^(\w+)>\s*(?:\[[^\]]*\]\s*)?\\<open>'
)
_VERBATIM_RE = re.compile(r"\{\*")
_ESCAPE_RE = re.compile(r"\\\d{3}")
_NON_ASCII_RE = re.compile(r"[^\x00-\x7f]")

_FACTS = r"@\{thms(?:\s+[A-Za-z][A-Za-z0-9_']*)+\s*\}"
_FACTS_RE = re.compile(_FACTS)
_ML_BLOCK_RE = re.compile(r'^ML ("[^"]*")', re.MULTILINE)
# The two fixed blocks of Agentic_Checks.thy, with the names inside @{thms ...} left
# out. A new value here means that a person must review the new ML.
REVIEWED_ML = {
    "36b5c1fcce3517d389c1cd3f05820229d8673d67026b436658f7ed905de3b04d": "the oracle check",
    "3f7f4e4aa4bb27911440eae73073a25e55d2c560c0c48ccb2ee98dfa34e6a3b0": "check_statement",
}
# The last block may only call check_statement on named facts.
_CALLS_RE = re.compile(rf'\s*(?:check_statement\s+"[A-Z]+-\d+"(?:\s+(?:{_FACTS}|\[\])){{3}};?\s*)+')


def ml_digest(body: str) -> str:
    return hashlib.sha256(_FACTS_RE.sub("@{thms}", body).encode()).hexdigest()


def _without_reviewed_ml(clean: str, mask: str) -> tuple[str, str]:
    """Blank the ML blocks whose text has been reviewed."""
    for m in _ML_BLOCK_RE.finditer(mask):
        start, end = m.span(1)
        body = clean[start:end]
        if not (body.startswith("\\<open>") and body.endswith("\\<close>")):
            continue
        body = body[len("\\<open>") : -len("\\<close>")]
        if ml_digest(body) in REVIEWED_ML or _CALLS_RE.fullmatch(body):
            blank = re.sub(r"[^\n]", " ", clean[m.start() : end])
            clean = clean[: m.start()] + blank + clean[end:]
            mask = mask[: m.start()] + blank + mask[end:]
    return clean, mask


def ml_errors(theory: str, raw: str) -> list[tuple[int, str]]:
    """The line and description of everything in a theory that could run ML."""
    clean, mask = mask_source(raw)
    found: list[tuple[int, str]] = []
    # Checked first and everywhere: Isabelle reads the character for \<open> as ordinary
    # text, so using it could make this script take a command for part of a comment.
    for m in _NON_ASCII_RE.finditer(clean):
        found.append((m.start(), f"write symbols as \\<name>, not as the character {m.group()!r}"))
    if theory == CHECK_THEORY:
        clean, mask = _without_reviewed_ml(clean, mask)
    for m in _NAME_RE.finditer(mask):
        name = m.group()
        if name in OTHER_COMMANDS:
            why = "is not on the list of commands known not to run ML"
            if name == "ML" and theory == CHECK_THEORY:
                why = "does not match the reviewed ML in proofs/ml_guard.py"
            found.append((m.start(), f"{name!r} {why}"))
        elif name.rpartition(".")[2] in ML_METHODS:
            found.append((m.start(), f"the proof method {name!r} runs ML"))
    for m in _QUOTED_METHOD_RE.finditer(clean):
        found.append((m.start(), f"the proof method {m.group()} runs ML"))
    for m in _ANTIQUOTATION_RE.finditer(clean):
        if (m.group(1) or m.group(2)) not in ALLOWED_ANTIQUOTATIONS:
            found.append((m.start(), f"the antiquotation {m.group().strip()!r} is not on the list of those known not to run ML"))
    for m in _VERBATIM_RE.finditer(mask):
        found.append((m.start(), "verbatim '{* ... *}' delimiters are not allowed; use \\<open>...\\<close>"))
    for m in _ESCAPE_RE.finditer(clean):
        found.append((m.start(), f"the character code {m.group()!r} could hide a name from the audit"))
    return [(clean.count("\n", 0, pos) + 1, message) for pos, message in sorted(found)]
