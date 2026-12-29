import HigherToposTheory.Chapter2.CoherentNerveEdge
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# The marked interval edge and its image across the middle face

The forward path of the thickened interval is a nonidentity arrow between
its two distinct objects. The middle face of the thickened triangle maps
it to the path from zero to two that skips the middle object.
-/

open CategoryTheory EnrichedCategory HigherToposTheory Opposite
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial MonoidalCategory

noncomputable section

private abbrev interval := cosimplicialThickening.{0}.obj ⦋1⦌
private abbrev triangle := cosimplicialThickening.{0}.obj ⦋2⦌

private def intervalEdge : CoherentNerveEdge (C := interval)
    coherentIntervalSource coherentIntervalTarget := by
  refine ⟨SSet.yonedaEquiv.symm (𝟙 interval), ?_⟩
  rw [coherentNerveEdge_source, coherentNerveEdge_target]
  exact ⟨rfl, rfl⟩

private def intervalArrow :
    (coherentIntervalSource ⟶[SSet.{0}] coherentIntervalTarget) _⦋0⦌ :=
  ComposableArrows.mk₀ (SimplicialThickening.Path.Icc (by decide))

private theorem intervalEdge_toArrow : coherentNerveEdgeEquiv _ _ intervalEdge = intervalArrow := by
  rw [coherentNerveEdgeEquiv_apply, coherentIntervalPathIso_hom]
  have identityMap (G : interval ⟶ interval) (h₀ : G.obj coherentIntervalSource = coherentIntervalSource)
      (h₁ : G.obj coherentIntervalTarget = coherentIntervalTarget) (h : G = 𝟙 interval) :
      homMap G h₀ h₁ = 𝟙 _ := by
    subst G
    rfl
  have h : SSet.yonedaEquiv intervalEdge.val = 𝟙 interval := Equiv.apply_symm_apply _ _
  rw [identityMap _ _ _ h]
  exact (congrArg (SSet.unitHomEquiv _) (Category.comp_id _)).trans
    ((SSet.unitHomEquiv _).apply_symm_apply _)

example : (coherentNerveEdgeEquiv _ _).symm intervalArrow = intervalEdge :=
  (Equiv.symm_apply_eq _).2 intervalEdge_toArrow.symm

private abbrev middleFace : interval ⟶ triangle :=
  cosimplicialThickening.map (SimplexCategory.δ 1)

example : coherentNerveEdgeEquiv _ _ (intervalEdge.map middleFace) =
    CategoryTheory.nerveEquiv.symm
      (thickeningEndpointPath ((middleFace.obj coherentIntervalSource).as)
        ((middleFace.obj coherentIntervalTarget).as) (by decide)) := by
  rw [coherentNerveEdgeEquiv_naturality, intervalEdge_toArrow]
  have h : intervalArrow = CategoryTheory.nerveEquiv.symm
      (thickeningEndpointPath coherentIntervalSource.as coherentIntervalTarget.as (by decide)) := by
    let uniquePath := SimplicialThickening.Path.subsingleton_of_forall_not_lt
      (i := coherentIntervalSource.{0}.as) (j := coherentIntervalTarget.{0}.as)
      (show ∀ i : ULift (Fin 2), ULift.up 0 < i → ¬ i < ULift.up 1 from fun ⟨i⟩ ↦
        (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i)
    exact congrArg ComposableArrows.mk₀ (uniquePath.elim _ _)
  rw [h]
  exact thickeningFunctor_endpointVertex
    (SimplexCategory.δ (n := 1) 1).toOrderHom.uliftMap _ _ (by decide)

example : middleFace.obj coherentIntervalSource ≠ middleFace.obj coherentIntervalTarget := by
  intro h
  have he := congrArg (fun i : triangle ↦ i.as.down) h
  change (0 : Fin 3) = 2 at he
  exact (by decide : (0 : Fin 3) ≠ 2) he

end
