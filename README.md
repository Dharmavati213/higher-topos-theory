# Higher Topos Theory in Lean

This project will formalize the mathematical results in Chapters 1–7 and the
supporting Appendix A of Jacob Lurie's *Higher Topos Theory*, in source order.
The canonical source is the [April 9, 2017 PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf)
identified as the latest edition on the [author's IAS homepage](https://www.math.ias.edu/~lurie/).

The [source ledger](docs/ledger.csv) lists 1,730 numbered items in order, with
the subsection, PDF page, and printed page. PDF pages are one-based. `planned`
includes partial work. `blocked` records a specific unresolved prerequisite.
Only `reused` and `proved` count toward Lean coverage of the full printed item.
`refuted` records a counterexample to at least one printed assertion. Identify
the failed clause and give the example or a reference in `notes`. Distinguish
informal evidence from checked Lean declarations and retain corrected results.
A typo, a proof gap or a suspected error alone does not qualify.

Record the Lean declaration and
any difference in assumptions, and add unnumbered mathematical results when
reviewing their subsections. The repository uses original notes and Lean
code with references by number and page. Keep copies of the book, its prose,
and screenshots out of the repository.

## Review and integration

For a stacked PR, list its parents and the exact Book base. Record the
[adversarial review](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/adversarial-review.md)
on the Hub work unit with the full head SHA, reviewer session, local correctness
and applicability to the source. A new push needs a recheck. If sessions share
a GitHub login, identify the author and reviewer sessions separately.
The [proposed shared-account clarification](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/pull/4102)
awaits maintainer confirmation. Follow the current protocol and all applicable
approval rules. Recording session IDs alone cannot establish independence or
replace a required GitHub approval.

Check the [Lane E handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2737) before restacking.
The [serial integration procedure](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/parallel-workflow.md#4-integrator-lifecycle-lane-e--serial)
covers the handoff, verification and Hub update.

<details>
<summary>Tooling proposals and pilot status</summary>

Follow the linked PRs for availability and review decisions.

- [Queue and timing report](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/pull/4103) and [batch notice with a name scan](https://github.com/higher-category-formalization/higher-topos-theory/pull/1902)
- [Partial results and time-sensitive ledger notes](https://github.com/higher-category-formalization/higher-topos-theory/pull/1903) and [maintenance report](https://github.com/higher-category-formalization/higher-topos-theory/pull/1906)
- [Verifiable Book cache pilot](https://github.com/higher-category-formalization/higher-topos-theory/pull/1904) — verify the exact commit and workflow before using an archive. Keep the full checks below.

</details>

## Generated Book root

For module changes use Python 3.10+ in a clean worktree. Run these commands
before committing, then stage only the worker files. The first command
overwrites `HigherToposTheory.lean`. Save any manual edits elsewhere first.

```sh
python3 tools/generate_root.py --write
lake --wfail build
lake env lean tests/AxiomAudit.lean
```

Leave the generated root out of worker commits. Every new Lean file below
`HigherToposTheory/` becomes a public import in path order. Keep private
helpers in the owning module. Use identifier components such as `Chapter5/Foo`.
`tools/root_legacy.txt` freezes the direct imports in their original order
above the separator and the indirect modules below it at 93779082. Leave
this snapshot unchanged. Reusing a legacy path retains its original policy.
When moving an indirect module or changing its imports, check visibility
and the audit explicitly.

**Serial integration.** Combine worker changes on `agent/integrator/...`,
run the three commands above on the combined tree, and commit the generated
root with the batch. Run `python3 tools/generate_root.py --check` on the
committed candidate before merging. Never merge a worker head with a stale
root directly into main. For older PRs that appended imports, keep the base
root during conflict resolution and regenerate after applying the sources.
Review any custom root directives separately before regenerating.

The Book root workflow generates in a disposable PR checkout. It requires
an up-to-date committed root on integration PRs, merge groups and main.
These Python checks leave the Lean build and explicit audit to the worker
and integrator.

## Build

The project fixes Lean 4.36.0 and Mathlib's
[`v4.36.0` revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
(Apache-2.0) in the Lake configuration and manifest. This pair supplies the
simplicial-set import in the root module and can reuse the existing cloud
cache. With the fixed toolchain available, run:

```sh
lake --wfail build
```

The default build checks the Book, `HigherToposTheoryExamples` and
`HigherToposTheoryTests`. The witnesses and counterexamples in `Examples/`
import individual modules so unrelated changes to the Book root do not
invalidate their Lake cache. Run `lake --wfail build Examples.ArrowBifibrations`
to check one example. The Book never imports examples or tests.

Add root export checks to `tests/PublicAPI/<Chapter>/<Module>.lean`, mirroring
the source path below `HigherToposTheory/`. Import only `HigherToposTheory`
so a missing export fails the test. Leave `tests/ExamplePublicAPI.lean` for
legacy checks. The existing `tests.+` glob includes nested files. For example,
run `lake --wfail build tests.PublicAPI.Chapter5.DiagramSliceAdjunction`.

Use
`tests/Chapter<N>Imports.lean` for names exported by a group of chapter modules.
A grouped check only verifies availability across the combined imports. Keep
a separate narrow test when a particular import must suffice for elaboration,
instance search or definitional equality. This also keeps unrelated changes
out of the dependencies of those tests and the mathematical examples.

`tests/AxiomAudit.lean` fails the build if any Book declaration depends on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`, or if the root
module does not import some module under `HigherToposTheory/`. Lake does not
rerun the audit when a new source file appears that no module imports, so after
adding a module also run `lake env lean tests/AxiomAudit.lean`. Tests therefore
need no `#print axioms`. A single test can still be checked with `lake env lean
-DwarningAsError=true tests/<Name>.lean`.

Lake builds modules in parallel, and some tests load the whole Book. On a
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
