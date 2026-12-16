# Higher Topos Theory in Lean

This project will formalize the mathematical results in Chapters 1–7 and the
supporting Appendix A of Jacob Lurie's *Higher Topos Theory*, in source order.
The canonical source is the [April 9, 2017 PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf)
identified as the latest edition on the [author's IAS homepage](https://www.math.ias.edu/~lurie/).

The [source ledger](docs/ledger.csv) lists 1,730 numbered items in order, with
the subsection, PDF page, and printed page. PDF pages are one-based. The
initial entries are all marked `planned`. As the work progresses, `reused`
and `proved` record full items checked in Lean against the book. `blocked`
records a specific unresolved prerequisite. Record the Lean declaration and
any difference in assumptions, and add unnumbered mathematical results when
reviewing their subsections. The repository uses original notes and Lean
code with references by number and page. Keep copies of the book, its prose,
and screenshots out of the repository.

## Build

The project fixes Lean 4.36.0 and Mathlib's
[`v4.36.0` revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
(Apache-2.0) in the Lake configuration and manifest. This pair supplies the
simplicial-set import in the root module and can reuse the existing cloud
cache. With the fixed toolchain available, run:

```sh
lake --wfail build
```

This builds the library and the test library `HigherToposTheoryTests`. The test
library holds every file in `tests/` as a module `tests.<Name>`. Lake caches
both, so a rebuild rechecks only the tests that a change can affect.
`tests/AxiomAudit.lean` fails the build if any Book declaration depends on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`, or if the root
module does not import some module under `HigherToposTheory/`. Lake does not
rerun the audit when a new source file appears that no module imports, so after
adding a module also run `lake env lean tests/AxiomAudit.lean`. Tests therefore
need no `#print axioms`. A single test can still be checked with `lake env lean
-DwarningAsError=true tests/<Name>.lean`.

Lake builds modules in parallel, and most tests load the whole Book. On a
machine with little memory, limit Lean's worker pool, for example
`LEAN_NUM_THREADS=4 lake --wfail build`. Out-of-memory failures show up as
`failed to read file ... .olean` or `std::bad_alloc`.

Run the Python checks only when their inputs change. Run the source ledger check
below when `docs/ledger.csv` changes, and `python3 -m unittest
tests.test_source_index` when `tools/` changes.

On a fresh checkout, `lake exe cache get` can populate Mathlib's compiled cache
before building. To reproduce the source ledger check, use Python 3 and
Poppler's `pdftotext`. The check validates the source checksum and reads its PDF
from standard input.

```sh
set -o pipefail
curl -fsSL https://www.math.ias.edu/~lurie/papers/HTT.pdf | python3 tools/check_source_index.py -
```
