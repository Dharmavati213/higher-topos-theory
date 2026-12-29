module

import HigherToposTheory.Chapter2.BifibrationStrictFibers
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped Simplicial

private abbrev base : SSet.{0} := (Δ[1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})

private abbrev x : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev y : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private noncomputable abbrev projection : (base ⊗ coherentIso.{0}) ⟶ base :=
  fst _ _

private noncomputable abbrev pair : (Δ[0] : SSet.{0}) ⟶ base :=
  lift (SSet.const x : (Δ[0] : SSet.{0}) ⟶ Δ[1]) (SSet.const y)

private noncomputable def point (z : coherentIso.{0} _⦋0⦌) :
    (Δ[0] : SSet.{0}) ⟶ pullback (projection ≫ 𝟙 base) pair :=
  pullback.lift (lift pair (SSet.const z)) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp, CartesianMonoidalCategory.lift_fst])

-- Forgetting the walking isomorphism identifies two distinct vertices of the iterated fiber.
example :
    ∃ a b : (Δ[0] : SSet.{0}) ⟶
        pullback (bifibrationFiberProj (projection ≫ 𝟙 base) y) (SSet.const x : (Δ[0] : SSet.{0}) ⟶ Δ[1]),
      a ≠ b ∧
      a ≫ baseChangeMap (bifibrationFiberMap_proj projection (𝟙 base) y) (SSet.const x : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
        b ≫ baseChangeMap (bifibrationFiberMap_proj projection (𝟙 base) y) (SSet.const x : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  let e := (isPullback_bifibrationIteratedFiber (projection ≫ 𝟙 base) x y).isoPullback
  let e' := (isPullback_bifibrationIteratedFiber (𝟙 base) x y).isoPullback
  let f := baseChangeMap (bifibrationFiberMap_proj projection (𝟙 base) y) (SSet.const x : (Δ[0] : SSet.{0}) ⟶ Δ[1])
  let g := baseChangeMap (r := projection) (q := 𝟙 base) (p := projection ≫ 𝟙 base) rfl pair
  let target : (Δ[0] : SSet.{0}) ⟶ pullback (𝟙 base) pair :=
    pullback.lift pair (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  have hNat : f ≫ e'.hom = e.hom ≫ g :=
    bifibrationIteratedFiberIso_naturality projection (𝟙 base) x y
  have hMap (z : coherentIso.{0} _⦋0⦌) : (point z ≫ e.inv ≫ f) ≫ e'.hom = target := by
    simp only [Category.assoc, hNat, Iso.inv_hom_id_assoc]
    apply pullback.hom_ext
    · change point z ≫ g ≫ pullback.fst (𝟙 base) pair = target ≫ pullback.fst (𝟙 base) pair
      rw [show g ≫ pullback.fst (𝟙 base) pair = pullback.fst (projection ≫ 𝟙 base) pair ≫ projection
        from baseChangeMap_fst _ _, ← Category.assoc]
      simp only [point, target, pullback.lift_fst, CartesianMonoidalCategory.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨point coherentIso.x₀ ≫ e.inv, point coherentIso.x₁ ≫ e.inv, ?_, ?_⟩
  · intro h
    have he := (cancel_mono e.inv).1 h
    have hEndpoints := congrArg (· ≫ pullback.fst (projection ≫ 𝟙 base) pair ≫ snd base coherentIso.{0}) he
    simp only [point, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd] at hEndpoints
    have hz := congrArg (fun k ↦ SSet.yonedaEquiv k) hEndpoints
    simp only [SSet.yonedaEquiv_const] at hz
    exact Bool.false_ne_true (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (z.obj 0)) hz)
  · exact (cancel_mono e'.hom).1 (by
      simpa only [Category.assoc] using (hMap coherentIso.x₀).trans (hMap coherentIso.x₁).symm)
