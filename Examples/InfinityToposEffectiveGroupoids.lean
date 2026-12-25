module

import HigherToposTheory.Chapter6.InfinityToposEffectiveGroupoids
import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.CechShiftedSquares
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all Examples.TruncatedMorphisms

/-!
# Moving Examples for HTT Remark 6.4.3.8

1. **Nonconstant groupoid object in the ∞-topos `spaces.{0}`**: the Čech nerve of the two-point
   collapse `Bool ⟶ Δ[0]` gives a nonconstant groupoid object `U : SimplicialObjectIn spaces.{0}`
   which is effective by `IsInfinityTopos.isEffectiveGroupoid`.
2. **Contrast with ordinary topoi (no `1`-efficiency condition)**: in `spaces.{0}` every groupoid
   object is effective (`IsInfinityTopos.isEffectiveGroupoid`), yet `spaces.{0}` is not a
   `1`-category (`B(ℤ/2)` is not `0`-truncated), so there exists an effective groupoid object in
   `spaces.{0}` that is **not** `1`-efficient (`¬ IsNEfficientGroupoid 1 U`). By HTT Proposition
   6.4.3.4 (`categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient`), no such
   effective groupoid can exist in any `1`-category (in particular, in any ordinary topos).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.SpacesVsSetSheaves LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.InfinityToposEffectiveGroupoids

noncomputable section

private instance : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint

private def collapse : (discreteKan (ULift.{0} Bool)).obj ⟶ (Δ[0] : SSet.{0}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private abbrev collapseEdge := spacesEdge collapse

set_option backward.isDefEq.respectTransparency false in
private theorem collapseCech_nonconstant {V : AugmentedSimplicialObjectIn spaces.{0}}
    (hV : IsCechNerveOf V collapseEdge) (x : spaces.{0} _⦋0⦌) : V.forget ≠ SSet.const x := by
  intro hx
  let a := augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)))
  let E := a ≫ V.decalageTransformation
  have ha : a = augmentationEdgeMap := rfl
  have he : augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm collapseEdge.edge := by
    rw [augmentationEdgeMap_comp, hV.2]
  have ht : E ≫ arrowEndpoint spaces.{0} 1 = SSet.yonedaEquiv.symm collapseEdge.edge := by
    dsimp only [E]
    rw [Category.assoc, V.decalageTransformation_comp_arrowEndpoint_one, ha, he]
  have htgt : arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) =
      SSet.yonedaEquiv.symm collapseEdge.edge := by
    dsimp only [E]
    rw [← Category.assoc]
    change arrowVertexEquiv spaces.{0}
      (SSet.yonedaEquiv (simplicialObjectAugmentationPoint ≫ V.decalageTransformation)) = _
    rw [V.arrowVertexEquiv_decalageTransformation_augmentation, he]
  let v : (Δ[0] : SSet.{1}) ⟶ (simplexCategoryNerve.{1}).op :=
    SSet.const (CechTruncation.degreeVertex 0)
  have hv : stdSimplex.δ (1 : Fin 2) ≫ a = v ≫ simplicialObjectAugmentationInclusion := by
    let W : AugmentedSimplicialObjectIn augmentedSimplicialObjectIndex.{1} := 𝟙 _
    have hb : v ≫ simplicialObjectAugmentationInclusion = SSet.const (augmentedSimplexVertex 0) :=
      calc
        _ = v ≫ W.forget := by rw [W.forget_eq, show W = 𝟙 _ from rfl, Category.comp_id]
        _ = W.forget.degree 0 := CechTruncation.const_degreeVertex_zero_comp_forget W
        _ = _ := by
          rw [W.forget_degree, show W = 𝟙 _ from rfl]
          exact Category.comp_id (SSet.const (augmentedSimplexVertex.{1} 0))
    rw [hb, ha]
    apply SSet.yonedaEquiv.injective
    rw [augmentationEdgeMap, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      augmentationEdge_δ_one, SSet.yonedaEquiv_const]
  have hsrc : IsEquivalenceEdge
      (arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))) := by
    dsimp only [E]
    rw [← Category.assoc, hv, Category.assoc, V.decalageTransformation_restrict, hx,
      SimplicialObjectIn.terminalShiftTransformation]
    have h' : (v ≫ TerminalShift.indexIso.inv) ≫
        curry (TerminalShift.arrow ≫ TerminalShift.indexIso.hom ≫ SSet.const x) =
          curry (SSet.const x) := by
      rw [← curry_natural_left]
      simp only [SSet.comp_const]
    rw [← Category.assoc, h', arrowVertexEquiv_yonedaEquiv_curry, SSet.comp_const]
    exact isEquivalenceEdge_const x
  have hm := isMonomorphism_of_isCartesianEdge collapseEdge
    (CechShiftedSquares.isCartesianEdge_shiftedSquare_zero hV.1) ht htgt hsrc
  exact TruncatedMorphismsExamples.not_isTruncatedMorphism_neg_one_bool_to_point.2 hm

/-- Moving (nonconstant) groupoid object in the ∞-topos `spaces.{0}`, shown effective and
`∞`-efficient via `IsInfinityTopos.isEffectiveGroupoid` (HTT Remark 6.4.3.8). -/
example : ∃ U : SimplicialObjectIn spaces.{0},
    IsGroupoidObject U ∧ (∀ x : spaces.{0} _⦋0⦌, U ≠ SSet.const x) ∧
      IsEffectiveGroupoid U ∧ IsEfficientGroupoid ⊤ U := by
  obtain ⟨V, hV⟩ := isInfinityTopos_spaces.{0}.exists_isCechNerveOf collapseEdge
  have hU : IsGroupoidObject V.forget := ((isCechNerve_iff V).1 hV.1).1
  have hEff : IsEffectiveGroupoid V.forget := isInfinityTopos_spaces.{0}.isEffectiveGroupoid _ hU
  exact ⟨V.forget, hU, collapseCech_nonconstant hV, hEff,
    (isInfinityTopos_spaces.{0}.isEffectiveGroupoid_iff_isEfficientGroupoid_top _).1 hEff⟩

/-- `spaces.{0}` is not `1`-efficient on effective groupoids because `B(ℤ/2)` is not `0`-truncated:
hence there exists an effective groupoid object in `spaces.{0}` that fails `1`-efficiency,
witnessing HTT Remark 6.4.3.8's contrast with ordinary topoi. -/
example : ∃ U : SimplicialObjectIn spaces.{0},
    IsGroupoidObject U ∧ IsEffectiveGroupoid U ∧ ¬ IsNEfficientGroupoid 1 U := by
  have hnot : ¬ EffectiveGroupoidsAreNEfficient spaces.{0} 1 := by
    intro h1
    have hcat : ∃ (D : SSet.{1}) (f : D ⟶ spaces.{0}),
        IsNCategory (1 : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f :=
      (categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient 1).2 h1
    have hmap : ∀ x y : spaces.{0} _⦋0⦌,
        IsHomotopyTruncated ((1 : ℤ) - 1) (rightMappingSpace x y) :=
      ((tfae_categoricalEquivalence_isNCategory (C := spaces.{0}) (by omega : -1 ≤ (1 : ℤ))).out
        2 3).1 hcat
    have h0 : IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{0}) := by
      intro x
      exact hmap x (spaces.ofKan classifyingSpaceZMod2.{0})
    let : classifyingSpaceZMod2.{0}.obj.KanComplex := classifyingSpaceZMod2.{0}.property
    exact not_isHomotopyTruncated_zero_classifyingSpaceZMod2.{0}
      ((isTruncatedObject_spaces_iff 0 classifyingSpaceZMod2.{0}.obj).1 h0)
  rw [effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid] at hnot
  push Not at hnot
  obtain ⟨U, hEff, hNot1⟩ := hnot
  exact ⟨U, (isInfinityTopos_spaces.{0}.isEffectiveGroupoid_iff_isGroupoidObject U).1 hEff,
    hEff, hNot1⟩

end

end HigherToposTheory.Examples.InfinityToposEffectiveGroupoids
