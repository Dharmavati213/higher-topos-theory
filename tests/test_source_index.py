import io
import unittest

from tools.check_source_index import check_dispositions, read_ledger


HEADER = "ref,kind,subsection,pdf_page,printed_page,status,lean_declarations,notes\n"
ROW = "1.1.1.1,Example,1.1.1,20,2,planned,"


class LedgerTest(unittest.TestCase):
    def test_scope_disposition_requires_a_matching_decision(self):
        for status in ("excluded", "deferred", "external"):
            with self.subTest(status=status):
                row = dict(ref="1.1.1.1", status=status, notes="Partial result.")
                decision = dict(ref=row["ref"], edition="April 2017", aspect="Comparison",
                                decision=status, decision_issue="https://github.com/org/repo/issues/1")
                check_dispositions([row], [decision])
                for change in (dict(ref="1.1.1.2"), dict(edition="Other"), dict(aspect=""),
                               dict(decision_issue=""), dict(decision="other")):
                    with self.assertRaises(SystemExit):
                        check_dispositions([row], [dict(decision, **change)])
                with self.assertRaises(SystemExit):
                    check_dispositions([dict(row, notes=" ")], [decision])

    def test_blocked_requires_notes_but_no_scope_decision(self):
        row = dict(ref="1.1.1.1", status="blocked", notes="Missing comparison.")
        check_dispositions([row], [])
        with self.assertRaises(SystemExit):
            check_dispositions([dict(row, notes="")], [])

    def test_refuted_requires_evidence_but_allows_informal_counterexamples(self):
        row = ROW.replace("planned", "refuted")
        for decl in ("", "Example.corrected"):
            data = HEADER + row + decl + ",Counterexample in Hub #3120\n"
            self.assertEqual(read_ledger(io.StringIO(data))[0]["status"], "refuted")
        with self.assertRaisesRegex(SystemExit, "counterexample notes"):
            read_ledger(io.StringIO(HEADER + row + "Example.corrected,  \n"))
        with self.assertRaisesRegex(SystemExit, "unknown status"):
            read_ledger(io.StringIO(HEADER + ROW.replace("planned", "typo") + ",\n"))

    def test_wrong_field_count(self):
        for row, count in [(ROW + ",unquoted,comma", 9), (ROW, 7)]:
            with self.subTest(row=row):
                ledger = io.StringIO(HEADER + ROW + ",\n" + row + "\n")
                with self.assertRaisesRegex(
                    SystemExit, rf"row 3 \(1\.1\.1\.1\): expected 8 fields, got {count}"
                ):
                    read_ledger(ledger)

    def test_quoted_comma_and_empty_notes(self):
        ledger = io.StringIO(HEADER + ROW + ',"quoted, comma"\n' + ROW + ",\n")
        self.assertEqual([row["notes"] for row in read_ledger(ledger)], ["quoted, comma", ""])
