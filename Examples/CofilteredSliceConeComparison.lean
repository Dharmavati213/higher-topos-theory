module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceConeComparison

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.CofilteredSliceConeComparison

noncomputable section

private def finiteInclusion : Edge (spaces.ofKan (discreteKan (Fin 1))) (spaces.ofKan (discreteKan (Fin 2))) :=
  spacesEdgeOfHom (discreteKanFunctor.{0}.map (TypeCat.ofHom fun _ ↦ (0 : Fin 2)))

/-- The actual point-to-two-point edge has native cofiltered presentations
whose lifted cones retain both original endpoints. -/
theorem lifted_cones_at_finite_inclusion_endpoints :
    let edge := finiteInclusion.map spacesToProSpaces.{0}
    let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm edge.edge)
    let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm edge.edge)
    ∃ (P : CofilteredProSpacePresentation x) (Q : CofilteredProSpacePresentation y),
      IsLimitDiagram P.liftedCone ∧ IsLimitDiagram Q.liftedCone ∧
        SSet.yonedaEquiv (simplicialLeftConePoint.app P.sliceIndex.liftedIndex ≫ P.liftedCone) = ULift.up x ∧
        SSet.yonedaEquiv (simplicialLeftConePoint.app Q.sliceIndex.liftedIndex ≫ Q.liftedCone) = ULift.up y := by
  intro edge x y
  obtain ⟨P⟩ := exists_cofilteredProSpacePresentation x
  obtain ⟨Q⟩ := exists_cofilteredProSpacePresentation y
  exact ⟨P, Q, P.isLimit_liftedCone, Q.isLimit_liftedCone, P.liftedCone_apex, Q.liftedCone_apex⟩

end

end Examples.CofilteredSliceConeComparison
