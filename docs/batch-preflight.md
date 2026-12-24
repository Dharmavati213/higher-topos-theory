# Before a Book batch lands

The serial integrator can publish a short notice on the existing Hub handoff
before the final build. Use the exact Book base, the frozen candidate and the
list of included PRs from this read-only helper. Mention any held descendants.
Update the same notice if either revision changes. Only the integrator should
announce a batch. This tool sends nothing.

```sh
git fetch origin main
git fetch --no-tags origin '+refs/pull/*/head:refs/hcf-preflight/*'
python3 tools/batch_preflight.py <candidate-commit> > /tmp/htt-batch.md
```

Use a full clone of the official Book with the candidate already fetched,
GitHub CLI access and a current origin/main. If an object is missing, verify
the PR head in GitHub and fetch it explicitly. The scan reads Git objects
without checking out, building or executing contributor code.

1. Review the proposed order. Exact open heads reachable from the candidate
   but absent on main appear in ancestry order. Compare with the handoffs.
   Check rebases, cherry-picks, closed parents and semantic dependencies by
   hand. Hold an included draft and its dependents until resolved.
2. Inspect newly added names from different files in the candidate and in
   outside non-draft PRs. Check actual namespaces and signatures, then agree
   on reuse or a rename with the owners. Re-run the combined build. Short
   names produce false positives. Same-file edits need a merge rehearsal.
3. Recheck main and every intended head before posting or landing. Keep the
   serial lease, independent reviews, generated root, full build, axiom
   audit and Hub checks. A queue entry alone never authorizes a merge.

Suggested notice

> Preparing Book batch on MAIN_SHA with candidate CANDIDATE_SHA.
> Parents first — PR_LIST. Held — HOLDS. Please use these revisions for
> compatibility checks. I will update this handoff if they change.
