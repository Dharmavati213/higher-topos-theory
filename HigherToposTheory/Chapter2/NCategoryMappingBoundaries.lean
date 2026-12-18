/-
The positive-dimensional boundary construction adapts the Book's
`rlp_monomorphisms_sharedRightMappingSpaceMap` in
`Chapter2/CategoricalEquivalenceComparison.lean`. That proof in turn adapts
`rightFibrations_rightMappingSpaceMap` in
`LeanFormalizations/Quasicategories/RightMappingSpaceFibrations.lean`,
revision 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# Right mapping spaces of n-categories

In the forward direction of HTT Proposition 2.3.4.18, Lurie uses that an
`m`-simplex of the right mapping space is determined by its boundary for
`m ≥ n` (April 2017 edition, printed pp. 112–113). The extra simplex vertex
is the target, and the opposite face is constant at the source. We also
show that any such boundary extends when `m > n`.
-/

public section

open CategoryTheory CategoryTheory.Limits LeanFormalizations SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

private theorem rightMappingSpace_zero_faces {C : SSet.{u}} {x y : C _⦋0⦌}
    (f : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) :
    stdSimplex.δ (1 : Fin 2) ≫ (rightMappingSpaceStdSimplexEquiv x y 0 f).val = SSet.const x ∧
    stdSimplex.δ (0 : Fin 2) ≫ (rightMappingSpaceStdSimplexEquiv x y 0 f).val = SSet.const y := by
  have h₁ : stdSimplex.δ (1 : Fin 2) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    congr 1
    ext j
    fin_cases j
    rfl
  have h₀ : stdSimplex.δ (0 : Fin 2) =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
    congr 1
    ext j
    fin_cases j
    rfl
  rw [h₁, h₀]
  exact (rightMappingSpaceStdSimplexEquiv x y 0 f).property

/-- At and above dimension `n`, the boundary determines a simplex of the right mapping space. -/
theorem IsNCategory.rightMappingSpace_boundary_injective {n : ℤ} {C : SSet.{u}}
    (h : IsNCategory n C) (x y : C _⦋0⦌) (m : ℕ) (hm : n ≤ m) :
    Function.Injective (fun f : (Δ[m] : SSet.{u}) ⟶ rightMappingSpace x y ↦
      (boundary m).ι ≫ f) := by
  intro f g hfg
  cases m with
  | zero =>
    apply (rightMappingSpaceStdSimplexEquiv x y 0).injective
    apply Subtype.ext
    apply h.eq_of_boundary_eq 1 (by omega)
    apply boundary.hom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl
    · simpa only [boundary.ι_ι_assoc] using
        (rightMappingSpace_zero_faces f).2.trans (rightMappingSpace_zero_faces g).2.symm
    · simpa only [boundary.ι_ι_assoc] using
        (rightMappingSpace_zero_faces f).1.trans (rightMappingSpace_zero_faces g).1.symm
  | succ j =>
    let e := Quasicategories.simplicialJoinStdIso.{u} (j + 1) 0
    let fJ := rightMappingSpaceHomEquiv (Δ[j + 1]) x y f
    let gJ := rightMappingSpaceHomEquiv (Δ[j + 1]) x y g
    let fJoin : Quasicategories.simplicialJoin Δ[j + 1] Δ[0] ⟶ C := fJ.val
    let gJoin : Quasicategories.simplicialJoin Δ[j + 1] Δ[0] ⟶ C := gJ.val
    let a := Quasicategories.suffixPointJoinBoundaryToBoundary.{u} j
    let b := Quasicategories.suffixPointJoinBaseToBoundary.{u} j
    let k := (boundary (j + 2)).ι
    let J := Quasicategories.simplicialJoinBifunctor.map
      ((boundary (j + 1)).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have hjoin := congrArg
      (fun a ↦ (rightMappingSpaceHomEquiv (∂Δ[j + 1]) x y a).val) hfg
    rw [rightMappingSpaceHomEquiv_naturality, rightMappingSpaceHomEquiv_naturality] at hjoin
    have ha : a ≫ k = J ≫ e.hom := Quasicategories.suffixPointJoinBoundaryToBoundary_ι j
    have hb : b ≫ k = Quasicategories.simplicialJoinInl Δ[j + 1] Δ[0] ≫ e.hom :=
      (Quasicategories.suffixPointJoinBaseToBoundary_ι.{u} j).trans
      (Quasicategories.suffixPointJoinStdIso_base (j + 1)).symm
    have hAmbient : e.inv ≫ fJoin = e.inv ≫ gJoin := by
      apply h.eq_of_boundary_eq (j + 2) (by omega)
      apply (Quasicategories.suffixPointJoinBoundary_isPushout j).hom_ext
      · rw [← Category.assoc a, ← Category.assoc a, ha]
        simp only [Category.assoc]
        rw [e.hom_inv_id_assoc, e.hom_inv_id_assoc]
        exact hjoin
      · rw [← Category.assoc b, ← Category.assoc b, hb]
        simp only [Category.assoc]
        rw [e.hom_inv_id_assoc, e.hom_inv_id_assoc]
        exact fJ.property.1.trans gJ.property.1.symm
    exact (rightMappingSpaceHomEquiv _ x y).injective
      (Subtype.ext ((cancel_epi e.inv).1 hAmbient))

/-- Above dimension `n`, every boundary in the right mapping space extends. -/
theorem IsNCategory.rightMappingSpace_boundary_surjective {n : ℤ} {C : SSet.{u}}
    (h : IsNCategory n C) (x y : C _⦋0⦌) (m : ℕ) (hm : n < m) :
    Function.Surjective (fun f : (Δ[m] : SSet.{u}) ⟶ rightMappingSpace x y ↦
      (boundary m).ι ≫ f) := by
  intro f
  cases m with
  | zero =>
    have := h.subsingleton_obj (by omega) 0
    obtain rfl : x = y := Subsingleton.elim x y
    let a : { a : (Δ[1] : SSet.{u}) ⟶ C //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ a = SSet.const x ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ a = SSet.const x } :=
      ⟨SSet.const x, SSet.comp_const _ _, SSet.comp_const _ _⟩
    exact ⟨(rightMappingSpaceStdSimplexEquiv x x 0).symm a, boundary.hom_ext₀⟩
  | succ j =>
    let B := (∂Δ[j + 1] : SSet.{u})
    let D := (Δ[j + 1] : SSet.{u})
    let P := (Δ[0] : SSet.{u})
    let ι := (boundary (j + 1)).ι
    let J := Quasicategories.simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
    let e := Quasicategories.simplicialJoinStdIso.{u} (j + 1) 0
    let po := Quasicategories.suffixPointJoinBoundary_isPushout.{u} j
    let fJ := rightMappingSpaceHomEquiv B x y f
    have agree : Quasicategories.simplicialJoinInl B P ≫ fJ.val = ι ≫ (SSet.const x : D ⟶ C) :=
      fJ.property.1.trans (SSet.comp_const ι x).symm
    let b := po.desc fJ.val (SSet.const x) agree
    obtain ⟨l, hl⟩ := (h.bijective_boundary_ι_comp (m := j + 2) (by omega)).2 b
    change (boundary (j + 2)).ι ≫ l = b at hl
    let a := e.hom ≫ l
    have hbase : Quasicategories.simplicialJoinInl D P ≫ a = SSet.const x := by
      have eq := (Quasicategories.suffixPointJoinBaseToBoundary_ι.{u} j).trans
        (Quasicategories.suffixPointJoinStdIso_base (j + 1)).symm
      rw [← Category.assoc, ← eq, Category.assoc, hl]
      exact po.inr_desc _ _ _
    have hjoin : J ≫ a = fJ.val := by
      rw [← Category.assoc, ← Quasicategories.suffixPointJoinBoundaryToBoundary_ι,
        Category.assoc, hl]
      exact po.inl_desc _ _ _
    have htarget : Quasicategories.simplicialJoinInr D P ≫ a = SSet.const y := by
      have eq := Quasicategories.simplicialJoinInr_naturality ι (𝟙 P)
      rw [Category.id_comp] at eq
      rw [← eq, Category.assoc, hjoin]
      exact fJ.property.2
    refine ⟨(rightMappingSpaceHomEquiv D x y).symm ⟨a, hbase, htarget⟩, ?_⟩
    apply (rightMappingSpaceHomEquiv B x y).injective
    apply Subtype.ext
    rw [rightMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hjoin

end HigherToposTheory
