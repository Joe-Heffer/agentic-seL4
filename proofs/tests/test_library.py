"""Tests for fact extraction and the l4v/AFP premise library, without the sources."""

from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from prover import cli, library  # noqa: E402
from prover.extraction import extract_premises, mask_source  # noqa: E402
from prover.retrieval import PremiseIndex, TermCounts  # noqa: E402

L4V_SYNTAX = r'''
theory Sample_AC
imports "Lib.Base"
begin

(* lemma commented_out: "True" (* nested *) *)
text \<open> lemma in_text: "True" \<close>
ML \<open>
fun helper x = x
\<close>

lemma set_thing_inv[wp]:
  "\<lbrace>\<lambda>s. P (cur s) \<and> valid s\<rbrace>
   set_thing p v
   \<lbrace>\<lambda>_ s. P (cur s)\<rbrace>"
  apply (wpsimp simp: set_thing_def)
  done

lemma one_line[simp, elim!]: "f x = x" by simp

lemma "unnamed = unnamed" by simp

lemma [simp]: "also = unnamed" by simp

lemma pair:
  assumes a: "A" and b: "B"
  shows left: "A" and right[simp]: "B"
  using a b by auto

lemmas thing_wps[wp] = set_thing_inv one_line[where x="a and b"]
  and more_wps = pair

crunch set_thing, "Other.get_thing"
  for valid[wp]: "\<lambda>s. valid s"
  and pas_refined[Arch_assms, wp]: pas_refined
  and (no_fail) no_fail[wp]
  and (empty_fail) empty_fail[wp]
  (wp: crunch_wps ignore: do_machine_op)

crunch (in Outer) handle for cur[wp]: "P"

definition (in Outer) scoped where "scoped \<equiv> True"

definition [simp]: "bare x \<equiv> x"

fun (sequential) count :: "nat \<Rightarrow> nat" where
  "count 0 = 0"
| "count n = n"

datatype ('a, 'b) either = L 'a | R 'b

locale Outer = Base_Locale +
  fixes aag :: "'a PAS"
  assumes handle_ok[wp]: "ok handle" and other: "ok other"
begin

lemma inside: "ok (handle >> other)"
  by wp

context begin

private lemma hidden: "True" ..

qualified lemma nested: "True" ..

end

end

context Arch begin arch_global_naming

lemma in_arch: "True" by simp

end

lemma after: "True" by simp

end
'''


class ExtractionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.premises = extract_premises("Sample_AC", L4V_SYNTAX, "Sample_AC.thy", "Access")
        cls.facts = {p.name: p for p in cls.premises}

    def test_names_every_fact_and_nothing_else(self):
        self.assertEqual(
            sorted(p.name for p in self.premises),
            sorted(
                ["set_thing_inv", "one_line", "pair", "left", "right", "thing_wps", "more_wps",
                 "set_thing_valid", "get_thing_valid", "set_thing_pas_refined", "get_thing_pas_refined",
                 "no_fail_set_thing", "no_fail_get_thing", "set_thing_empty_fail", "get_thing_empty_fail",
                 "handle_cur", "scoped", "bare", "count", "either", "Outer", "handle_ok", "other",
                 "inside", "nested", "in_arch", "after"]
            ),
        )  # fmt: skip

    def test_hoare_triple_statement_stops_before_the_proof(self):
        fact = self.facts["set_thing_inv"]
        self.assertIn(r"\<lambda>_ s. P (cur s)\<rbrace>", fact.statement)
        self.assertNotIn("wpsimp", fact.statement)
        self.assertEqual(L4V_SYNTAX.splitlines()[fact.line - 1], "lemma set_thing_inv[wp]:")

    def test_crunch_facts_are_shown_as_hoare_triples(self):
        self.assertEqual(
            self.facts["get_thing_pas_refined"].statement,
            r"\<lbrace>pas_refined\<rbrace> Other.get_thing \<lbrace>\<lambda>_. pas_refined\<rbrace>",
        )
        self.assertEqual(self.facts["no_fail_set_thing"].statement, "no_fail set_thing")

    def test_locales(self):
        inside = ["inside", "nested", "handle_ok", "other", "scoped", "handle_cur"]
        self.assertEqual({self.facts[n].locale for n in inside}, {"Outer"})
        self.assertEqual(self.facts["in_arch"].locale, "Arch")
        self.assertEqual(self.facts["after"].locale, "")
        self.assertNotIn("handle", self.facts["other"].statement)


    def test_strings_end_at_the_first_unescaped_delimiter(self):
        for text, mask in [
            (r'"a\"b" x', '"    " x'),
            (r'"a\\" x', '"   " x'),
            (r'"\<open>`" x', '"        " x'),
            (r'`a"b` x', '"   " x'),
            ('"a\nb" x', '" \n " x'),
            ('"open', '"   "'),
        ]:
            with self.subTest(text=text):
                self.assertEqual(mask_source(text), (text, mask))


class SearchTests(unittest.TestCase):
    PREMISES = extract_premises(
        "T",
        r'''
lemma plain: "f xs = g xs ys"
lemma joined: "f (xs @ ys) = f xs @ f ys"
lemma triple: "\<lbrace>P\<rbrace> f \<lbrace>Q\<rbrace>"
''',
        "T.thy",
    )

    def test_operators_and_symbols_are_searchable(self):
        index = PremiseIndex(self.PREMISES)
        self.assertEqual([p.name for p in index.search("a @ b")], ["joined"])
        self.assertEqual([p.name for p in index.search(r"\<lbrace>A\<rbrace>")], ["triple"])

    def test_saved_counts_rank_like_fresh_ones(self):
        fresh = PremiseIndex(self.PREMISES)
        for n in range(len(self.PREMISES) + 1):
            mixed = PremiseIndex(self.PREMISES, saved=TermCounts.of(self.PREMISES[n:]))
            for query in ("f xs ys", "joined", r"\<lbrace> f @"):
                with self.subTest(n=n, query=query):
                    self.assertEqual(mixed.search(query), fresh.search(query))


class LibraryTests(unittest.TestCase):
    """A miniature l4v checkout with sessions Lib, AInvs, Access and Unused."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.write("pins", "ARG L4V_COMMIT=abc\nARG AFP_VERSION=1\n")
        self.write("holdout.toml", "")
        self.write("config.toml", 'arch = "ARM"\n[[source]]\nid = "l4v"\nsessions = ["Lib", "Access"]\n')
        self.write("project/ROOT", "session Proj = HOL +\n  theories\n    Mine\n")
        self.write("project/Mine.thy", 'theory Mine imports Main begin\nlemma own: "mine" by simp\nend\n')
        self.write("src/l4v-abc/ROOTS", "# comment\nlib\nproof\n")
        self.write(
            "src/l4v-abc/lib/ROOT",
            'chapter Lib\nsession Lib (lib) = HOL +\n  sessions "HOL-Library"\n  theories\n    Base\n',
        )
        self.write(
            "src/l4v-abc/proof/ROOT",
            "(* session Ghost = HOL + *)\n"
            'session AInvs in "inv" = Lib +\n  theories [condition = "X", quick_and_dirty]\n    "Inv"\n'
            'session Access in "access" = AInvs +\n  description \\<open>theories Fake\\<close>\n'
            '  directories "$L4V_ARCH"\n  theories\n    "Top"\n'
            "session Unused in other = HOL +\n  theories\n    Elsewhere\n",
        )
        self.theory("lib/Base", "Main", 'lemma base: "base_const x" by simp')
        self.theory("proof/inv/Inv", "Lib.Base", 'lemma inv: "inv_const x" by simp')
        self.theory("proof/access/Mid", "ArchMid", 'lemma mid: "mid_const x" by simp\nlemmas alias = mid')
        self.theory("proof/access/Top", "Mid", 'locale L = assumes copy: "mid_const x"\nlemma top: "top_const x" by simp')
        self.theory("proof/access/Orphan", "Mid", 'lemma orphan: "orphan_const" by simp')
        self.theory("proof/access/ARM/ArchMid", "AInvs.Inv", 'lemma arch: "arm_const" by simp')
        self.theory("proof/access/X64/ArchMid", "AInvs.Inv", 'lemma arch: "x64_const" by simp')
        self.theory("proof/other/Elsewhere", "Main", 'lemma elsewhere: "elsewhere" by simp')

    def write(self, name: str, text: str) -> None:
        path = self.tmp / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def theory(self, name: str, imports: str, body: str) -> None:
        stem = name.rsplit("/", 1)[-1]
        self.write(f"src/l4v-abc/{name}.thy", f'theory {stem}\nimports "{imports}"\nbegin\n{body}\nend\n')

    def options(self) -> dict:
        return {
            "sources_dir": self.tmp / "src",
            "config": self.tmp / "config.toml",
            "dockerfile": self.tmp / "pins",
            "holdout": self.tmp / "holdout.toml",
            "project_dir": self.tmp / "project",
        }

    def load(self) -> library.Library:
        return library.load_library(**self.options())

    def names(self) -> set[str]:
        return {p.name for p in self.load().index.premises}

    def test_indexes_the_theories_the_chosen_sessions_load(self):
        self.assertEqual(self.names(), {"own", "base", "mid", "alias", "L", "copy", "top", "arch"})
        (arch,) = self.load().index.search("arm_const")
        self.assertEqual((arch.qualified_theory, arch.line), ("Access.ArchMid", 4))
        self.assertEqual(arch.file, "l4v-abc/proof/access/ARM/ArchMid.thy")

    def test_availability_depends_on_session_and_imports(self):
        lib = self.load()
        facts = {p.name: p for p in lib.index.premises}

        def status(name, session, *imports):
            return lib.availability(session, imports)(facts[name]).describe()

        self.assertEqual(status("own", "Proj", "Mine"), "available")
        self.assertEqual(status("mid", "Proj", "Mine"), "needs import Access.Mid and session Access")
        self.assertEqual(status("mid", "Access", "Top"), "available")
        self.assertEqual(status("base", "Access", "Top"), "available")
        self.assertEqual(status("top", "Access", "Mid"), "needs import Access.Top")
        self.assertEqual(status("base", "AInvs", "Main"), "needs import Lib.Base")
        with self.assertRaises(library.LibraryError):
            lib.availability("Nope", ())
        with self.assertRaises(library.LibraryError):
            lib.availability("Access", ("Typo",))

    def test_saved_index_is_reused_until_an_input_changes(self):
        first = self.load()
        with mock.patch.object(library, "_build", side_effect=AssertionError("rebuilt")):
            again = self.load()
            self.assertEqual(again.index.premises, first.index.premises)
            top = next(p for p in again.index.premises if p.name == "top")
            self.assertEqual(again.availability("Access", ("Top",))(top).status, "imported")

        (self.tmp / "src/l4v-abc").rename(self.tmp / "src/l4v-def")
        self.write("pins", "ARG L4V_COMMIT=def\nARG AFP_VERSION=1\n")
        self.assertIn("l4v-def/", next(p.file for p in self.load().index.premises if p.name == "top"))

        self.write("src/premise-index.json.gz", "damaged")
        self.assertIn("top", self.names())

    def test_project_theories_are_read_every_time(self):
        self.load()
        self.write("project/Mine.thy", 'theory Mine imports Main begin\nlemma changed: "mine" by simp\nend\n')
        self.assertIn("changed", self.names())

    def test_held_out_facts_copies_and_aliases_are_removed(self):
        self.load()  # a saved index without the holdout must not be reused
        self.write("holdout.toml", '[[holdout]]\nsession = "Access"\ntheory = "Mid"\nname = "mid"\n')
        self.assertEqual(self.names(), {"own", "base", "top", "arch"})

    def test_misspelt_holdout_entry_is_an_error(self):
        for entry in ('session = "Access"\ntheory = "Mid"\nname = "mdi"', 'theory = "Mid"', 'session = "Lib"\nname = "base"'):
            self.write("holdout.toml", f"[[holdout]]\n{entry}\n")
            with self.subTest(entry=entry), self.assertRaises(library.LibraryError):
                self.load()

    def test_works_without_the_sources(self):
        self.write("pins", "ARG L4V_COMMIT=missing\nARG AFP_VERSION=1\n")
        lib = self.load()
        self.assertEqual(([p.name for p in lib.index.premises], lib.missing), (["own"], ("l4v",)))

    def test_only_the_chosen_afp_entries_are_read(self):
        config = '[[source]]\nid = "afp"\nentries = [{}]\nsessions = ["E"]\n'
        self.write("config.toml", (self.tmp / "config.toml").read_text(encoding="utf-8") + config.format('"E"'))
        for entry, session in (("E", "E"), ("Other", "Lib")):  # the AFP reuses some of l4v's session names
            self.write(f"src/afp-1/thys/{entry}/ROOT", f"session {session} = HOL +\n  theories\n    Only{entry}\n")
            self.write(f"src/afp-1/thys/{entry}/Only{entry}.thy", f'theory Only{entry} imports Main begin\nlemma in{entry}: "x" by simp\nend\n')
        names = self.names()
        self.assertLessEqual({"inE", "base"}, names)
        self.assertNotIn("inOther", names)

        text = (self.tmp / "config.toml").read_text(encoding="utf-8")
        self.write("config.toml", text.replace('entries = ["E"]', 'entries = ["E", "Absent"]'))
        self.assertEqual(self.load().missing, ("afp",))

    def test_known_item_scoring(self):
        query = '[[query]]\nid = "{}"\nsource = "{}"\ntext = "{}"\nsession = "Access"\ntheory = "Mid"\nname = "{}"\n'
        self.write(
            "queries.toml",
            query.format("hit", "l4v", "mid_const", "mid") + query.format("miss", "l4v", "zzz", "mid"),
        )
        result = library.evaluate_queries(self.load(), self.tmp / "queries.toml")
        self.assertEqual((result["asked"], result["hits"], result["skipped"]), (2, 1, 0))
        self.write("queries.toml", query.format("typo", "l4v", "mid_const", "mdi"))
        with self.assertRaises(library.LibraryError):
            library.evaluate_queries(self.load(), self.tmp / "queries.toml")

    def test_search_command(self):
        def run(*args):
            out = io.StringIO()
            loader = lambda rebuild=False: library.load_library(**self.options(), rebuild=rebuild)  # noqa: E731
            with mock.patch.object(cli, "load_library", loader), contextlib.redirect_stdout(out):
                with contextlib.redirect_stderr(io.StringIO()):
                    code = cli.main(["search", "--session", "Access", "--imports", "Mid", *args])
            return code, out.getvalue()

        code, out = run("top_const")
        self.assertEqual(code, 0)
        self.assertIn("top  (lemma)  l4v-abc/proof/access/Top.thy:5", out)
        self.assertIn("needs import Access.Top", out)
        self.assertEqual(run("top_const", "--available")[0], 1)
        self.assertEqual(run("top_const", "--session", "Nope")[0], 2)


class RepositoryDataTests(unittest.TestCase):
    def test_configuration_and_queries_load_without_the_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            lib = library.load_library(sources_dir=Path(tmp))
            self.assertEqual(lib.missing, ("l4v", "afp"))
            result = library.evaluate_queries(lib, ROOT / "benchmarks" / "retrieval" / "known_items.toml")
        self.assertGreater(result["skipped"], 0)
        self.assertEqual(result["asked"], 0)


if __name__ == "__main__":
    unittest.main()
