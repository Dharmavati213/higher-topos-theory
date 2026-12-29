module

import HigherToposTheory.Chapter6.RelativeHomotopyGroups
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Relative homotopy groups of arrows out of the bottom of a three-element chain

The source is the bottom vertex. The target ranges over the whole chain,
including two distinct nonidentity arrows.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeHomotopyGroupExample

private abbrev Chain := Fin 3

private def fromBottom (b : Chain) :
    (nerve Chain).Edge (nerveEquiv.symm (0 : Chain)) (nerveEquiv.symm b) :=
  CategoryTheory.nerve.edgeMk (homOfLE (Fin.zero_le b))

set_option backward.isDefEq.respectTransparency false in
private theorem fromBottom_selfLimit (b : Chain) :
    IsInfinityLimit (cospanDiag (fromBottom b)) (selfPullbackVertex (fromBottom b)) := by
  let f := fromBottom b
  rw [isInfinityLimit_iff_isLimitDiagram]
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv (cospanDiag f))
    ((simplicialOvercategoryVertexEquiv (cospanDiag f)).symm
      ⟨selfPullbackCone f, simplicialJoinInr_selfPullbackCone f⟩)).val
  rw [Equiv.apply_symm_apply]
  change IsLimitDiagram (selfPullbackCone f)
  rw [isLimitDiagram_nerve_iff (selfPullbackCone f)]
  erw [simplicialJoinInr_selfPullbackCone]
  have hapex : leftConeApex (selfPullbackCone f) = 0 := by
    have h := simplicialOvercategoryProjection_homEquiv (cospanDiag f)
      (SSet.yonedaEquiv.symm (selfPullbackVertex f))
    rw [← simplicialOvercategoryVertexEquiv_apply_val] at h
    change SSet.yonedaEquiv.symm (selfPullbackVertex f) ≫
      simplicialOvercategoryProjection (cospanDiag f) =
      HigherToposTheory.simplicialJoinInl _ _ ≫
        ((simplicialOvercategoryVertexEquiv _) ((simplicialOvercategoryVertexEquiv _).symm _)).val at h
    rw [Equiv.apply_symm_apply] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, selfPullbackVertex_projection] at h'
    change nerveEquiv ((HigherToposTheory.simplicialJoinInl _ _ ≫ selfPullbackCone f).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = 0
    have hpoint : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet) _⦋0⦌) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet)) := by
      apply stdSimplex.obj₀Equiv.injective
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hpoint]
    erw [← SSet.yonedaEquiv_comp, Category.id_comp, ← h']
    exact nerveEquiv.apply_symm_apply _
  rw [hapex]
  refine ⟨fun w _ ↦ Fin.zero_le w, fun w hw ↦ ?_⟩
  let i : (Δ[0] : SSet) ⟶ Λ[2, 2] := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂
  have hi : i ≫ cospanDiag f = SSet.const (nerveEquiv.symm (0 : Chain)) := by
    rw [Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, f.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  let v := SSet.yonedaEquiv i
  have hv : posetNerveEval (cospanDiag f) v = 0 := by
    unfold posetNerveEval v
    rw [← SSet.yonedaEquiv_comp, hi, SSet.yonedaEquiv_const, nerveEquiv.apply_symm_apply]
  exact hv ▸ hw ⟨v, rfl⟩

private noncomputable def bottomDiagonal (b : Chain) : RelativeDiagonal (fromBottom b) :=
  ⟨selfPullbackVertex _, fromBottom_selfLimit b, SSet.Edge.id _⟩

/-- The top-degree and higher-degree assertions apply to a family of original arrows.
The chosen pullback is the diagonal cone and its projection lands over the actual source. -/
example (b : Chain) : IsFinal _ (bottomDiagonal b).piZero ∧
    IsTruncatedMorphism (-1) (fromBottom b) := by
  let D := bottomDiagonal b
  have he : IsTruncatedMorphism (-2) D.edge := by
    apply (isTruncatedMorphism_neg_two_iff_isIso _).2
    change IsIso (SSet.HomotopyCategory.homMk ((SSet.Edge.id _).map _))
    simp
    infer_instance
  have hf := (isTruncatedMorphism_iff_diagonal (show (-1 : ℤ) ≤ -1 from le_rfl)
    (fromBottom b) D.isLimit D.comparison).2 he
  let P : RelativeHomotopyGroup 0 (fromBottom b) := D
  have hπ := (relativeHomotopyGroups_of_isTruncatedMorphism hf).1 0 (by decide) P
  exact ⟨hπ, (relativeHomotopyGroups_of_isTruncatedMorphism (hf.mono (by decide : (-1 : ℤ) ≤ 0))).2
    0 rfl P hπ⟩

/-- Two distinct nonconstant edges in the family. -/
example : (fromBottom (1 : Chain)).edge ≠ (fromBottom (2 : Chain)).edge := by
  intro h
  have ht := congrArg (fun s ↦ (nerve Chain).δ (0 : Fin 2) s) h
  rw [(fromBottom (1 : Chain)).tgt_eq, (fromBottom (2 : Chain)).tgt_eq] at ht
  exact (by decide : (1 : Chain) ≠ (2 : Chain)) (nerveEquiv.symm.injective ht)

end RelativeHomotopyGroupExample
