"""Tests for scripts/citations.py. They do not use the network."""

import unittest
from unittest import mock

import citations

ENTRY = "A. Author. A study of things. *Venue*, 2001. [doi:10.1/x](https://doi.org/10.1/x)"


def document(table: str, *entries: str) -> str:
    listed = "\n".join(f"{n}. {e}" for n, e in enumerate(entries, 1))
    return f"| {table} |\n\n## References\n\n{listed}\n\n## Adding an entry\n"


class ListTests(unittest.TestCase):
    def test_well_formed_list(self):
        self.assertEqual(citations.check_list(document("Author [1]", ENTRY)), [])

    def test_missing_and_unused_references(self):
        problems = citations.check_list(document("Author [2]", ENTRY))
        self.assertEqual(problems, ["[2] is cited but not listed", "[1] is listed but never cited"])

    def test_entry_without_a_link(self):
        problems = citations.check_list(document("[1]", "A. Author. A study. 2001."))
        self.assertEqual(problems, ["[1] has no DOI or other link"])

    def test_two_entries_with_one_link(self):
        problems = citations.check_list(document("[1] [2]", ENTRY, ENTRY))
        self.assertEqual(problems, ["[2] has the same link as [1]"])


BIB = """@article{author2001study,
  author = {Author, A. and Writer, B.},
  title = {{A study of things}},
  journal = {Venue},
  year = {2001},
  doi = {10.1/x},
}
"""


class GenerateTests(unittest.TestCase):
    def test_list_is_built_between_the_markers(self):
        text = f"a\n{citations.START}\nold\n{citations.END}\nb\n"
        line = "1. A. Author and B. Writer. A study of things. *Venue*, 2001. [doi:10.1/x](https://doi.org/10.1/x)"
        self.assertEqual(
            citations.generate(text, BIB),
            f"a\n{citations.START}\n\n{line}\n\n{citations.END}\nb\n",
        )

    def test_month_goes_before_the_year(self):
        fields = citations.read_bib(BIB.replace("  year", "  month = {April},\n  year"))[0]
        self.assertIn("*Venue*, April 2001.", citations.format_entry(fields))

    def test_others_become_et_al(self):
        self.assertEqual(citations.format_authors("Author, A. and others"), "A. Author et al")

    def test_unreadable_input_is_rejected(self):
        for bad in (
            BIB + "stray text\n",
            BIB + BIB,
            BIB.replace("{Venue}", '"Venue"'),
            BIB.replace("  year = {2001},\n", ""),
        ):
            with self.assertRaises(ValueError):
                citations.read_bib(bad)


class CompareTests(unittest.TestCase):
    def test_matching_record(self):
        self.assertEqual(citations.compare(ENTRY, "A Study of Things", "Author", {2001}), [])

    def test_wrong_title_author_and_year(self):
        self.assertEqual(len(citations.compare(ENTRY, "Another paper", "Writer", {1999})), 3)

    def test_year_in_the_link_does_not_count(self):
        entry = "A. Author. A study. [x](https://example.org/2001)"
        self.assertEqual(len(citations.compare(entry, "A study", "Author", {2001})), 1)

    @mock.patch("citations.time.sleep")
    def test_failed_lookup_is_a_problem(self, _sleep):
        with mock.patch("citations.fetch", side_effect=OSError("404")):
            problems, unchecked = citations.check_online(document("[1]", ENTRY))
        self.assertEqual((len(problems), unchecked), (1, []))


if __name__ == "__main__":
    unittest.main()
