module

import HigherToposTheory.Chapter5.ContinuousFunctorLimits

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

-- Small limits taken inside the continuous functors are computed at each object of the source.
example {C L : SSet.{1}} [FunctorToTypes.Small.{0} L] {κ : Cardinal.{2}}
    (hC : HasSmallKappaFilteredColimits.{1, 2, 0} C κ) (hL : HasCardinalLT L.N κ)
    (c : simplicialLeftCone L ⟶ (kappaContinuousSpaceFunctors.{0, 2, 0} C κ : SSet)) :
    IsLimitDiagram c ↔ ∀ x : C _⦋0⦌,
      IsLimitDiagram ((c ≫ (kappaContinuousSpaceFunctors.{0, 2, 0} C κ).ι) ≫
        evalAtVertex x spaces.{0}) :=
  (isLimitDiagram_kappaContinuousSpaceFunctors_iff hC hL c).trans
    (isLimitDiagram_functorSpaces_iff _)

example : List Lean.Name :=
  [``IsKappaFiltered.isColimitDiagram_vertex_of_isLimitDiagram,
    ``IsSmallKappaContinuous.of_isLimitDiagram,
    ``mem_kappaContinuousSpaceFunctors_vertex,
    ``exists_limitDiagram_kappaContinuousSpaceFunctors]

end HigherToposTheory
