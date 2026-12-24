module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- BergnerProjectiveRestriction
example : List Lean.Name :=
  [``bergnerCofibrantReplacementLiteralRestriction,
    ``bergnerCofibrantReplacement_diagramIso_iff,
    ``exists_projectiveDiagram_of_bergnerCofibrantReplacement]
