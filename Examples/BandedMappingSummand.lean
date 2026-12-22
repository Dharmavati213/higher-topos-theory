module

import HigherToposTheory.Chapter7.BandedMappingSummand
import HigherToposTheory.Chapter2.InfinityColimits
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.JoinExtensions

/-! Precomposition with the identity arrow of a vertex `c`, restricted to the summand of all
components, is a trivial Kan fibration onto `Map(c, y)` for every target `y` of every
quasicategory: the summand hypothesis holds because the identity is initial in `C_{c/}`. -/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (componentSubcomplex IsInitial
  isInitial_pointUndercategoryIdentity leftMappingSpace_terminal_rlp_of_isInitial)
open HigherToposTheory
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial

namespace HigherToposTheoryExamples.BandedMappingSummand

universe u

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-- The vertex of `C_{c/}` given by the constant arrow at `c` is initial. -/
private theorem isInitial_vertexEquiv_symm_const (c : C _⦋0⦌) (p : (Δ[0] : SSet.{u}) ⟶ C)
    (hp : p = SSet.const c) (g : ArrowShape.{u} ⟶ C) (hg : g = SSet.const c)
    (h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ g = p) :
    IsInitial _ ((simplicialUndercategoryVertexEquiv p).symm ⟨g, h⟩) := by
  subst hp hg
  have hv : (simplicialUndercategoryVertexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).symm
      ⟨SSet.const c, h⟩ = LeanFormalizations.Quasicategories.pointUndercategoryIdentity c := by
    apply Under.UnderMorphism.ext
    rw [simplicialUndercategoryVertexEquiv_symm_apply,
      ← simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
    rfl
  rw [hv]
  exact isInitial_pointUndercategoryIdentity c

private theorem componentSubcomplex_true {X : SSet.{u}} :
    componentSubcomplex (fun _ : π₀ X ↦ True) = ⊤ := by
  ext d x
  simp [componentSubcomplex]

/-- The summand of all components, for precomposition with the identity of `c`: the
hypothesis of `rlp_monomorphisms_summandPrecompositionMap` holds, so the restriction of `θ` is a
trivial Kan fibration. -/
theorem rlp_monomorphisms_summandPrecompositionMap_const (c : C _⦋0⦌)
    (y : (Δ[0] : SSet.{u}) ⟶ C) :
    (monomorphisms SSet.{u}).rlp
      (summandPrecompositionMap (SSet.const c : ArrowShape.{u} ⟶ C) y (fun _ ↦ True)) := by
  refine rlp_monomorphisms_summandPrecompositionMap _ _ _ (fun g h hy ↦ ?_)
  rw [undercategorySummand, componentSubcomplex_true]
  refine rlp_monomorphisms_terminal_from_of_iso (Subcomplex.topIso _).symm ?_
  exact leftMappingSpace_terminal_rlp_of_isInitial _ _
    (isInitial_vertexEquiv_symm_const c _ (SSet.comp_const _ _) _ rfl _)

/-- The same statement, as a simplicial homotopy equivalence, for an arbitrary target. -/
theorem hasSimplicialHomotopyInverse_summandPrecompositionMap_const (c : C _⦋0⦌)
    (y : (Δ[0] : SSet.{u}) ⟶ C) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (summandPrecompositionMap (SSet.const c : ArrowShape.{u} ⟶ C) y (fun _ ↦ True)) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_summandPrecompositionMap_const c y)

end

end HigherToposTheoryExamples.BandedMappingSummand
