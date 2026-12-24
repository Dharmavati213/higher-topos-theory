import unittest
from unittest.mock import patch

from tools import batch_preflight as batch


class BatchTests(unittest.TestCase):
    def test_ancestry_not_pr_number(self):
        rows = [dict(number=n, headRefOid=sha) for n, sha in
                [(9, "parent"), (1, "child"), (12, "child"), (13, "missing")]]
        self.assertEqual(batch.stack_order(["parent", "mid", "child"], rows), [9, 1, 12])

    def test_annotations_and_private_names(self):
        diff = """+++ b/A.lean
+@[expose] def PresentableHasPullbacks : Prop :=
+private def prR := 0
+abbrev prR := 1
+noncomputable def X.catInfinityEdgeFunctor (e : E) :=
+-- def hidden := 1
+private theorem internal : True := trivial
"""
        self.assertEqual(batch.names(diff), {
            k: {"A.lean"} for k in ("PresentableHasPullbacks", "prR", "catInfinityEdgeFunctor")})

    @patch("tools.batch_preflight.diff")
    def test_ignore_shared_stack_and_header_edits(self, diff):
        diff.return_value = """--- a/A.lean
+++ b/A.lean
-def a := 1
+def a := 2
+def b := 3
"""
        new = batch.additions("base", "head")
        self.assertEqual(new, {"b": {"A.lean"}})
        self.assertEqual(list(batch.compare(new, new)), [])
        self.assertEqual(list(batch.compare(new, {"b": {"B.lean"}})), [("b", "A.lean", "B.lean")])

    def test_only_new_paths_on_both_sides(self):
        self.assertEqual(list(batch.compare({"t": {"Old", "A"}}, {"t": {"Old", "B"}})),
                         [("t", "A", "B")])
