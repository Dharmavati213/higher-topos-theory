import unittest
from unittest.mock import patch

from tools import ledger_handoffs as h


def row(notes, state="planned", decl="A"):
    return dict(ref="5.5.0.1", _line=2, notes=notes, status=state, lean_declarations=decl, kind="Definition")


class HandoffTests(unittest.TestCase):
    @patch("tools.ledger_handoffs.lookup", return_value="merged to main")
    def test_same_sentence_only(self, lookup):
        r = row("Book #123. Definition 5.4.2.1 is not on main (Hub #3041, Book #1515).")
        self.assertEqual(len(list(h.handoffs([r], True))), 1)
        lookup.assert_called_once_with("1515")
        self.assertEqual(list(h.handoffs([row("The main disadvantage. Hub #123.")], True)), [])

    @patch("tools.ledger_handoffs.lookup")
    def test_snapshot_and_merged_comparison_do_not_promote(self, lookup):
        rows = [row("In higher-topos-theory#1669 and not on main yet.")]
        text = "\n".join(h.report("base", rows, other=("stage", [row("New", "proved")])))
        self.assertIn("0/1 (0.0%)", text)
        self.assertIn("wording absent in comparison (proved)", text)
        self.assertIn("unchecked", text)
        lookup.assert_not_called()

    def test_names_are_an_independent_dimension_only_for_planned(self):
        self.assertEqual(h.bucket(row("", decl=" ")), "planned without names")
        self.assertEqual(h.bucket(row("Statement only.")), "planned with names")
        self.assertEqual(h.bucket(row("Counterexample", "refuted")), "refuted")

    def test_multiline_csv_links(self):
        src = 'ref,kind,subsection,pdf_page,printed_page,status,lean_declarations,notes\n'
        src += '1.1.1.1,Example,1.1.1,20,2,planned,X,"Line\ncontinued"\n'
        src += '1.1.1.2,Example,1.1.1,20,2,planned,Y,Partial\n'
        with patch("tools.ledger_handoffs.subprocess.check_output", side_effect=["sha", src]):
            self.assertEqual(h.snapshot("ref")[1][1]["_line"], 4)
