module

import HigherToposTheory.Chapter7.PointedZeroObject
import HigherToposTheory.Chapter2.InitialFinalObjects

open CategoryTheory CartesianMonoidalCategory Limits MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PointedZeroObject

private abbrev Walk : SSet.{0} := nerve WalkingIso

private theorem allFinal (x : Walk _⦋0⦌) : IsFinal Walk x := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact (isFinal_nerve_iff_nonempty_isTerminal a).2
    ⟨IsTerminal.ofUniqueHom (fun _ ↦ default) fun _ _ ↦ Subsingleton.elim _ _⟩

private theorem zeroInitial : IsInitial Walk (nerveEquiv.symm WalkingIso.zero) :=
  (isInitial_nerve_iff_nonempty_isInitial WalkingIso.zero).2
    ⟨IsInitial.ofUniqueHom (fun _ ↦ default) fun _ _ ↦ Subsingleton.elim _ _⟩

private noncomputable abbrev diagonalArrow : Walk ⟶ (ihom (Δ[1] : SSet.{0})).obj Walk :=
  curry (snd (Δ[1] : SSet.{0}) Walk)

private theorem diagonalRange : Subcomplex.range diagonalArrow ≤ finalSourceArrows Walk := by
  have hsource : diagonalArrow ≫ arrowEndpoint Walk 0 = 𝟙 Walk := by
    rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
  rintro d _ ⟨x, rfl⟩
  change (diagonalArrow ≫ arrowEndpoint Walk 0).app d x ∈
    (fullSubcategory Walk (stronglyFinal Walk)).obj d
  rw [hsource, mem_fullSubcategory_obj]
  exact fun _ ↦ (stronglyFinal_iff_isFinal _).2 (allFinal _)

/-- The family assigning the identity arrow of every vertex, including its moving simplices. -/
private noncomputable def diagonal : Walk ⟶ (finalSourceArrows Walk : SSet.{0}) :=
  Subcomplex.lift diagonalArrow diagonalRange

private theorem diagonalTarget : diagonal ≫ finalSourceArrowsTarget Walk = 𝟙 Walk := by
  rw [finalSourceArrowsTarget, ← Category.assoc, diagonal, Subcomplex.lift_ι, curry_arrowEndpoint,
    leftCylinderEndpoint, lift_snd]

/-- On the edge between the two distinct objects, target evaluation recovers the same
moving edge. The lemma also applies to the identity of the zero vertex in this family. -/
theorem movingPointedIdentities :
    ∃ a : (Δ[1] : SSet.{0}) ⟶ (finalSourceArrows Walk : SSet.{0}),
      ((a ≫ finalSourceArrowsTarget Walk).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≠
        ((a ≫ finalSourceArrowsTarget Walk).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∧
      IsInitial _ (finalSourceIdentity (allFinal (nerveEquiv.symm WalkingIso.zero))) ∧
      IsFinal _ (finalSourceIdentity (allFinal (nerveEquiv.symm WalkingIso.zero))) ∧
      SimplicialMap.IsCategoricalEquivalence (finalSourceArrowsTarget Walk) := by
  let edge : (Δ[1] : SSet.{0}) ⟶ Walk :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (default : WalkingIso.zero ⟶ WalkingIso.one))
  refine ⟨edge ≫ diagonal, ?_, (finalSourceIdentity_isZero (allFinal _)).1,
    (finalSourceIdentity_isZero (allFinal _)).2,
    isCategoricalEquivalence_finalSourceArrowsTarget (allFinal _) zeroInitial⟩
  rw [Category.assoc, diagonalTarget, Category.comp_id]
  intro he
  have hEnds := congrArg (fun v : Walk _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) he
  have h₀ := stdSimplex.yonedaEquiv_δ_comp edge (1 : Fin 2)
  have h₁ := stdSimplex.yonedaEquiv_δ_comp edge (0 : Fin 2)
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h₀
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h₁
  rw [h₀, h₁] at hEnds
  exact Bool.false_ne_true hEnds

end HigherToposTheory.Examples.PointedZeroObject
