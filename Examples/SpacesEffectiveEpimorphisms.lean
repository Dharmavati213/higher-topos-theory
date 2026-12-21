module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples for HTT Corollary 7.2.1.15 (Effective epimorphisms in spaces)

Concrete positive and negative witnesses instantiating
`isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀`:

1. **Non-split positive witness (`basepoint : Δ[0] ⟶ B(ℤ/2)`)**: the classifying simplicial set
   `B2 := nerve (SingleObj (Equiv.Perm Bool))` is a connected Kan complex with nontrivial
   fundamental group `ℤ/2`. The basepoint inclusion `Δ[0] ⟶ B2` is surjective on `π₀`, so HTT
   Corollary 7.2.1.15 shows it is an effective epimorphism in `spaces.{0}`, while an explicit
   prism obstruction on the nontrivial loop proves it is not an equivalence in `spaces.{0}`.
2. **Negative control (`inlBool : Δ[0] ⟶ discreteBool`)**: the inclusion of `false` into the
   two-point discrete Kan complex misses the component of `true`, so it is not surjective on `π₀`
   and therefore not an effective epimorphism in `spaces.{0}`.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SpacesEffectiveEpimorphisms

noncomputable section

/-- The classifying Kan complex `B(ℤ/2) = nerve (SingleObj (Equiv.Perm Bool))`. -/
abbrev B2 : SSet.{0} := nerve (SingleObj (Equiv.Perm Bool))

/-- The unique object of `SingleObj (Equiv.Perm Bool)`. -/
abbrev star2 : SingleObj (Equiv.Perm Bool) := SingleObj.star (Equiv.Perm Bool)

/-- `B2` is a Kan complex because `SingleObj (Equiv.Perm Bool)` is a groupoid. -/
instance B2_kanComplex : B2.KanComplex := by
  rw [kanComplex_iff_quasicategory_and_homotopyGroupoid]
  refine ⟨inferInstance, ?_⟩
  constructor
  intro x y f
  induction f using SSet.HomotopyCategory.hom_rec with
  | @homMk x₀ y₀ e =>
    let g : Equiv.Perm Bool := ComposableArrows.hom e.edge
    let gInv : Equiv.Perm Bool := g⁻¹
    let gHom : star2 ⟶ star2 := g
    let gInvHom : star2 ⟶ star2 := gInv
    let eInv : B2.Edge y₀ x₀ :=
      SSet.Edge.mk (ComposableArrows.mk₁ gInvHom)
        (by
          apply ComposableArrows.ext₀
          exact Subsingleton.elim _ _)
        (by
          apply ComposableArrows.ext₀
          exact Subsingleton.elim _ _)
    have hCompL : SSet.Edge.CompStruct e eInv (SSet.Edge.id x₀) := by
      let σ : B2 _⦋2⦌ := ComposableArrows.mk₂ gHom gInvHom
      refine ⟨σ, ?_, ?_, ?_⟩
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change (gHom ≫ gInvHom : Equiv.Perm Bool) = x₀.map (𝟙 0)
        rw [x₀.map_id]
        exact inv_mul_cancel g
    have hCompR : SSet.Edge.CompStruct eInv e (SSet.Edge.id y₀) := by
      let σ : B2 _⦋2⦌ := ComposableArrows.mk₂ gInvHom gHom
      refine ⟨σ, ?_, ?_, ?_⟩
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change (gInvHom ≫ gHom : Equiv.Perm Bool) = y₀.map (𝟙 0)
        rw [y₀.map_id]
        exact mul_inv_cancel g
    exact ⟨⟨SSet.HomotopyCategory.homMk eInv,
      (SSet.HomotopyCategory.homMk_comp_homMk hCompL).trans (SSet.HomotopyCategory.homMk_id x₀),
      (SSet.HomotopyCategory.homMk_comp_homMk hCompR).trans (SSet.HomotopyCategory.homMk_id y₀)⟩⟩
  | comp f g hf hg =>
    exact IsIso.comp_isIso

/-- The one-point discrete Kan complex. -/
abbrev pt : SSet.{0} := (discreteKan PUnit.{1}).obj

/-- The unique 0-simplex of `B2`. -/
def baseVertex : B2 _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star (Equiv.Perm Bool))

/-- The basepoint inclusion `pt ⟶ B(ℤ/2)`. -/
def basepoint : pt ⟶ B2 :=
  SSet.const baseVertex

/-- `basepoint : pt ⟶ B(ℤ/2)` is surjective on `π₀`. -/
theorem surjective_mapπ₀_basepoint : Function.Surjective (SSet.mapπ₀ basepoint) := by
  intro c
  induction c with
  | mk v =>
    refine ⟨SSet.π₀.mk PUnit.unit, ?_⟩
    have hv : v = baseVertex := by
      apply ComposableArrows.ext₀
      exact Subsingleton.elim _ _
    subst hv
    rfl

/-- By HTT Corollary 7.2.1.15, the basepoint map `Δ[0] ⟶ B(ℤ/2)` is an effective epimorphism in
`spaces.{0}`. -/
theorem isEffectiveEpimorphism_basepoint :
    IsEffectiveEpimorphism (spacesEdge basepoint) :=
  (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ basepoint).2 surjective_mapπ₀_basepoint

/-- The basepoint map `Δ[0] ⟶ B(ℤ/2)` is not an equivalence in `spaces.{0}`, witnessing a
non-split effective epimorphism. -/
theorem not_isIso_basepoint :
    ¬ IsIso (SSet.HomotopyCategory.homMk (spacesEdge basepoint)) := by
  intro hIso
  have hNeg2 : IsTruncatedKanMap (-2) basepoint :=
    (isTruncatedMorphism_spacesEdge_iff (-2) basepoint).1
      ((isTruncatedMorphism_neg_two_iff_isIso (spacesEdge basepoint)).2 hIso)
  obtain ⟨t, _, ⟨H⟩⟩ := (isTruncatedKanMap_neg_two_iff basepoint).1 hNeg2
  let swap : Equiv.Perm Bool := Equiv.swap false true
  let swapHom : star2 ⟶ star2 := swap
  let idHom : star2 ⟶ star2 := 𝟙 star2
  let swapEdge : B2 _⦋1⦌ := ComposableArrows.mk₁ swapHom
  let idEdge : B2 _⦋1⦌ := ComposableArrows.mk₁ idHom
  let e00 : (Δ[1] : SSet.{0}) _⦋1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  let e11 : (Δ[1] : SSet.{0}) _⦋1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
  let e01 : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let s001 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))
  let s011 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))
  let τ₁ : (B2 ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ :=
    (ComposableArrows.mk₂ swapHom idHom, s001)
  let τ₂ : (B2 ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ :=
    (ComposableArrows.mk₂ idHom swapHom, s011)
  let α : Equiv.Perm Bool := ComposableArrows.hom (H.h.app (op ⦋1⦌) (idEdge, e01))
  let β : Equiv.Perm Bool := ComposableArrows.hom (H.h.app (op ⦋1⦌) (swapEdge, e01))
  have hLeft : (H.h.app (op ⦋1⦌) (swapEdge, e00)) = idEdge := by
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋1⦌)) swapEdge
    have hConst : (t ≫ basepoint).app (op ⦋1⦌) swapEdge = idEdge := by
      apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have h0' : H.h.app (op ⦋1⦌) (swapEdge, e00) = (t ≫ basepoint).app (op ⦋1⦌) swapEdge := h0
    exact h0'.trans hConst
  have hRight : (H.h.app (op ⦋1⦌) (swapEdge, e11)) = swapEdge := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋1⦌)) swapEdge
    exact h1
  have hEq1 : α * 1 = β := by
    have hNat (k : Fin 3) := ConcreteCategory.congr_hom (H.h.naturality (SimplexCategory.δ k).op) τ₁
    have hComp := (H.h.app (op ⦋2⦌) τ₁).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    have hd2 : (B2 ⊗ (Δ[1] : SSet.{0})).δ 2 τ₁ = (swapEdge, e00) := by
      apply Prod.ext
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hd0 : (B2 ⊗ (Δ[1] : SSet.{0})).δ 0 τ₁ = (idEdge, e01) := by
      apply Prod.ext
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hd1 : (B2 ⊗ (Δ[1] : SSet.{0})).δ 1 τ₁ = (swapEdge, e01) := by
      apply Prod.ext
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change (1 : Equiv.Perm Bool) * swap = swap
        exact one_mul swap
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have h01 : ComposableArrows.hom (B2.δ 2 (H.h.app (op ⦋2⦌) τ₁)) = (1 : Equiv.Perm Bool) := by
      have h := (hNat 2).symm
      change B2.δ 2 (H.h.app (op ⦋2⦌) τ₁) = H.h.app (op ⦋1⦌) ((B2 ⊗ Δ[1]).δ 2 τ₁) at h
      rw [h, hd2, hLeft]; rfl
    have h12 : ComposableArrows.hom (B2.δ 0 (H.h.app (op ⦋2⦌) τ₁)) = α := by
      have h := (hNat 0).symm
      change B2.δ 0 (H.h.app (op ⦋2⦌) τ₁) = H.h.app (op ⦋1⦌) ((B2 ⊗ Δ[1]).δ 0 τ₁) at h
      rw [h, hd0]
    have h02 : ComposableArrows.hom (B2.δ 1 (H.h.app (op ⦋2⦌) τ₁)) = β := by
      have h := (hNat 1).symm
      change B2.δ 1 (H.h.app (op ⦋2⦌) τ₁) = H.h.app (op ⦋1⦌) ((B2 ⊗ Δ[1]).δ 1 τ₁) at h
      rw [h, hd1]
    let f0 : Equiv.Perm Bool := ComposableArrows.hom (B2.δ 0 (H.h.app (op ⦋2⦌) τ₁))
    let f2 : Equiv.Perm Bool := ComposableArrows.hom (B2.δ 2 (H.h.app (op ⦋2⦌) τ₁))
    let f1 : Equiv.Perm Bool := ComposableArrows.hom (B2.δ 1 (H.h.app (op ⦋2⦌) τ₁))
    have hMul1 : f0 * f2 = f1 := hComp.symm
    change f2 = 1 at h01
    change f0 = α at h12
    change f1 = β at h02
    rwa [h01, h12, h02] at hMul1
  have hEq2 : swap * α = β := by
    have hNat (k : Fin 3) := ConcreteCategory.congr_hom (H.h.naturality (SimplexCategory.δ k).op) τ₂
    have hComp := (H.h.app (op ⦋2⦌) τ₂).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    have hd2 : (B2 ⊗ (Δ[1] : SSet.{0})).δ 2 τ₂ = (idEdge, e01) := by
      apply Prod.ext
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hd0 : (B2 ⊗ (Δ[1] : SSet.{0})).δ 0 τ₂ = (swapEdge, e11) := by
      apply Prod.ext
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hd1 : (B2 ⊗ (Δ[1] : SSet.{0})).δ 1 τ₂ = (swapEdge, e01) := by
      apply Prod.ext
      · apply ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change swap * (1 : Equiv.Perm Bool) = swap
        exact mul_one swap
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have h01 : ComposableArrows.hom (B2.δ 2 (H.h.app (op ⦋2⦌) τ₂)) = α := by
      have h := (hNat 2).symm
      change B2.δ 2 (H.h.app (op ⦋2⦌) τ₂) = H.h.app (op ⦋1⦌) ((B2 ⊗ Δ[1]).δ 2 τ₂) at h
      rw [h, hd2]
    have h12 : ComposableArrows.hom (B2.δ 0 (H.h.app (op ⦋2⦌) τ₂)) = swap := by
      have h := (hNat 0).symm
      change B2.δ 0 (H.h.app (op ⦋2⦌) τ₂) = H.h.app (op ⦋1⦌) ((B2 ⊗ Δ[1]).δ 0 τ₂) at h
      rw [h, hd0, hRight]; rfl
    have h02 : ComposableArrows.hom (B2.δ 1 (H.h.app (op ⦋2⦌) τ₂)) = β := by
      have h := (hNat 1).symm
      change B2.δ 1 (H.h.app (op ⦋2⦌) τ₂) = H.h.app (op ⦋1⦌) ((B2 ⊗ Δ[1]).δ 1 τ₂) at h
      rw [h, hd1]
    let f0 : Equiv.Perm Bool := ComposableArrows.hom (B2.δ 0 (H.h.app (op ⦋2⦌) τ₂))
    let f2 : Equiv.Perm Bool := ComposableArrows.hom (B2.δ 2 (H.h.app (op ⦋2⦌) τ₂))
    let f1 : Equiv.Perm Bool := ComposableArrows.hom (B2.δ 1 (H.h.app (op ⦋2⦌) τ₂))
    have hMul2 : f0 * f2 = f1 := hComp.symm
    change f2 = α at h01
    change f0 = swap at h12
    change f1 = β at h02
    rwa [h01, h12, h02] at hMul2
  have hSwapEq : swap = 1 := by
    have hMul : swap * α = 1 * α := hEq2.trans (hEq1.symm.trans (by rw [mul_one, one_mul]))
    exact mul_right_cancel hMul
  have hFalse : swap false = (1 : Equiv.Perm Bool) false := congrArg (fun e ↦ e false) hSwapEq
  simp [swap] at hFalse

/-- The two-point discrete Kan complex `Bool`. -/
abbrev discBool : SSet.{0} := (discreteKan Bool).obj

/-- Inclusion of `false` into the two-point discrete Kan complex. -/
def inlBool : pt ⟶ discBool :=
  SSet.const false

/-- `inlBool` is not surjective on `π₀`. -/
theorem not_surjective_mapπ₀_inlBool : ¬ Function.Surjective (SSet.mapπ₀ inlBool) := by
  intro hSurj
  obtain ⟨c, hc⟩ := hSurj (SSet.π₀.mk true)
  induction c with
  | mk v =>
    have hLift : SSet.π₀.lift (X := discBool) (fun b : Bool ↦ b) (fun a b e ↦ by
        exact e.src_eq.symm.trans e.tgt_eq) (SSet.π₀.mk false) =
      SSet.π₀.lift (X := discBool) (fun b : Bool ↦ b) (fun a b e ↦ by
        exact e.src_eq.symm.trans e.tgt_eq) (SSet.π₀.mk true) :=
      congrArg _ hc
    exact Bool.false_ne_true hLift

/-- Negative control: `inlBool : Δ[0] ⟶ discBool` is not an effective epimorphism in `spaces.{0}`. -/
theorem not_isEffectiveEpimorphism_inlBool :
    ¬ IsEffectiveEpimorphism (spacesEdge inlBool) := by
  rw [isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀]
  exact not_surjective_mapπ₀_inlBool

end
end HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
