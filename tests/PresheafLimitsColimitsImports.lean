module

public import HigherToposTheory

/-! Root access to small limits and colimits of presheaves. -/

example : List Lean.Name :=
  [``HigherToposTheory.functorSimplicialSetOpIso,
    ``HigherToposTheory.functorSimplicialSetOpIso_hom_evalAtVertex,
    ``HigherToposTheory.exists_limitDiagram_functorSimplicialSet,
    ``HigherToposTheory.exists_limitAndColimitDiagrams_presheavesWithSmallSpaces,
    ``HigherToposTheory.exists_limitAndColimitDiagrams_presheaves]
