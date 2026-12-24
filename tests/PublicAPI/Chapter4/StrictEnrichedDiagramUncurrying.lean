module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedDiagramUncurrying
example : List Lean.Name :=
  [``uncurryEnriched_curryEnriched,
    ``curryEnriched_uncurryEnriched]
