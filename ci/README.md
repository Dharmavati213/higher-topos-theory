# Replaying the public join upgrade

[Book #100](https://github.com/higher-category-formalization/higher-topos-theory/pull/100)
changed the shared implementation at fixed Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The workflow has one clean
Ubuntu job per published Book revision. Each job prints the Book and
dependency commit URLs. It rejects the other shared pin before invoking
Lake, checks the resolved checkouts before and after the build, and runs
the public-root `tests/SimplicialJoin.lean` from that revision.

| Endpoint | Book | lean-formalizations |
| --- | --- | --- |
| Before | [30469fb](https://github.com/higher-category-formalization/higher-topos-theory/commit/30469fb831bfb8f3c86cef67acfb0a5b70465509) | [b668436](https://github.com/higher-category-formalization/lean-formalizations/commit/b668436f52f9046edac72c8a1fc0d683043ac957) |
| After | [dda0d2c](https://github.com/higher-category-formalization/higher-topos-theory/commit/dda0d2c93b927335cff6886ef9c6289bec81b6e6) | [c41355f](https://github.com/higher-category-formalization/lean-formalizations/commit/c41355ff417f00e66e5de44f0f9481c575bf66ba) |

The common regression checks the two inclusions, naturality, standard
simplex blocks and undercategory restriction through `import HigherToposTheory`.
Only the upgraded job also runs its own `tests/SimplicialJoinStructure.lean`
for the scoped tensor, unitors, mixed empty blocks and Joyal closure
under the two quasicategory hypotheses (HTT 1.2.8.1 and 1.2.8.3).

Run from this repository with Python 3.11+, Git and Elan. Use a fresh
directory per run. No local shared checkout is needed.

```sh
set -eu
tmp=$(mktemp -d)
for side in before after; do
  ref=$(python3 -B -c 'import sys; from ci.join_upgrade import ENDPOINTS; print(ENDPOINTS[sys.argv[1]][0])' "$side")
  git init "$tmp/$side"
  git -C "$tmp/$side" fetch --depth=1 https://github.com/higher-category-formalization/higher-topos-theory.git "$ref"
  git -C "$tmp/$side" switch --detach FETCH_HEAD
  python3 ci/join_upgrade.py "$side" "$tmp/$side"
done
```

For the next shared upgrade, select two published Book revisions, inspect
their own manifests and public fixtures, and update `ENDPOINTS` and the
workflow matrix together. Check the common toolchain and Mathlib revision.
Keep the shared public checks on both sides and select additional tests
only where that revision provides them. A push touching the workflow or
runner starts both jobs. Link the run for the reviewed SHA in the handoff.
