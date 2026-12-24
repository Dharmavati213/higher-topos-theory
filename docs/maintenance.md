# Book maintenance between batches

At a batch handoff, compare the new Book revision with the last mounted one.
Run this from a full Book checkout, substituting the two exact commit IDs.

~~~sh
python3 tools/maintenance.py --before OLD_SHA --ref NEW_SHA
~~~

1. Start with a repeated import or one section of a long module. Check open
   Issues, PR heads, the staged tree and any reservations. Leave overlapping
   work to its owner. Keep maintenance separate from the integration diff.
2. For repeated imports, preserve the first occurrence and its modifiers.
   Check that the remaining ordered imports and declaration bodies match.
   For a possible split, inspect private helpers, local instances, section
   variables and import cycles. Preserve the public module and names.
3. Rebuild the affected modules and direct importers. Apply the normal root,
   full build, axiom and review checks on the exact head. Compare the report
   again and record the actual build environment and measured time if known.
4. Hand the reviewed change back to the integrator. Defer a split if it
   increases dependency churn without an identifiable reuse benefit.

The reading paths link existing section boundaries. Try those before
splitting a large file. This is a manual maintenance pass with no scheduled
edits, issue creation, quality score or merge gate.
