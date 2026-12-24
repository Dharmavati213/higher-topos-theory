module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedDiagramCurrying
example : List Lean.Name :=
  [``evaluate_curryEnrichedIn,
    ``curryEnrichedDiagrams_weakEquivalences_iff]
