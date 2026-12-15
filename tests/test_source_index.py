import io
import unittest

from tools.check_source_index import read_ledger


HEADER = "ref,kind,subsection,pdf_page,printed_page,status,lean_declarations,notes\n"
ROW = "1.1.1.1,Example,1.1.1,20,2,planned,"


class LedgerTest(unittest.TestCase):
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
