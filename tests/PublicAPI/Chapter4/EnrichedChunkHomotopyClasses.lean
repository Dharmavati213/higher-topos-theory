module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- EnrichedChunkHomotopyClasses
example : List Lean.Name :=
  [``localized_eq_iff_projective_diagrams_iso,
    ``chunkDiagramClassesEquivLocalizedHom,
    ``chunkDiagramClassesEquivLocalizedHom_apply]
