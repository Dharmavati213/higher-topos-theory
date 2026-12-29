module

import HigherToposTheory.Chapter2.SkeletalDiagramRepresentability
import HigherToposTheory.Chapter2.NCategoryNoninvariance
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-! The triangle boundary is not a standard simplex. The bijection for that
shape recovers a diagram class and commutes with restriction to its edges. -/

open CategoryTheory HigherToposTheory MonoidalClosed SSet
open scoped Simplicial

noncomputable section

local instance : coherentIso.{0}.Quasicategory :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

private abbrev triangleBoundary := (∂Δ[2] : SSet.{0})

private def boundaryDiagram : triangleBoundary ⟶ coherentIso.{0} :=
  (boundary 2).ι ≫ stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge

-- The recovered class is the class of the specified walking-isomorphism diagram.
example :
    (skeletalDiagramClassesEquiv (n := 1) (by decide)).symm (skeletalDiagramUnit boundaryDiagram) =
      (extendibleSkeletalDiagramOfMap 1 boundaryDiagram).classOf := by
  apply (skeletalDiagramClassesEquiv (n := 1) (by decide)).injective
  rw [Equiv.apply_symm_apply, skeletalDiagramClassesEquiv_apply]
  exact skeletalDiagramUnit_eq _

-- For an arbitrary boundary diagram in the representing simplicial set, the
-- recovered global class restricts to the recovered class on a specified edge.
example (F : triangleBoundary ⟶ skeletalHomotopyCategory 1 coherentIso.{0}) :
    (skeletalDiagramClassesEquiv (n := 1) (by decide)).symm ((boundary.ι (0 : Fin 3)) ≫ F) =
      restrictSkeletalDiagramClasses (boundary.ι (0 : Fin 3))
        ((skeletalDiagramClassesEquiv (n := 1) (by decide)).symm F) :=
  skeletalDiagramClassesEquiv_symm_naturality (by decide) _ _

-- An input can fail the 1-category condition while its reflecting object
-- satisfies it. Precomposition still gives an isomorphism of functor simplicial
-- sets into the nerve of the walking isomorphism.
example : ∃ (C : SSet.{0}) (_ : C.Quasicategory), ¬ IsNCategory 1 C ∧
    IsNCategory 1 (skeletalHomotopyCategory 1 C) ∧
    IsIso ((pre (skeletalHomotopyUnit 1 C)).app coherentIso.{0}) := by
  obtain ⟨C, _, hC, _, _, hnot⟩ := exists_categoricalEquivalence_point_not_isNCategory.{0} 1
  let : C.Quasicategory := hC
  exact ⟨C, hC, hnot, isNCategory_skeletalHomotopyCategory (by decide) C,
    isIso_pre_skeletalHomotopyUnit (by decide) (isNCategory_one_nerve WalkingIso)⟩

-- For the walking isomorphism itself, the canonical map is an isomorphism.
example : IsIso (skeletalHomotopyUnit 1 coherentIso.{0}) :=
  isIso_skeletalHomotopyUnit (by decide) (isNCategory_one_nerve WalkingIso)
