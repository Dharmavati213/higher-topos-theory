module

public import HigherToposTheory.Chapter7.CellLikeArbitraryBaseConverse
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.CoherentSpaceProperGlobalSections
public import HigherToposTheory.Chapter7.HypercompleteCompactObjects
public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
public import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
public import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens

import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafColimitAdjunction

/-!
# Witness for the arbitrary-base cell-like converse (HTT Remark 7.3.6.7)

We exhibit a genuinely moving proper geometric morphism
`p : Shv(S × P) ⟶ Shv(P)` over a **non-hypercomplete** sheaf ∞-topos `Shv(P)` **without enough
points**, where:

* `P = ULift.{1} (ULift.{0} PseudoSphere)` is the infinite pseudosphere of
  `Chapter7/NonHypercompleteNoetherianSpace.lean`, so `Shv(P)` is neither hypercomplete nor has
  enough points (none of the earlier enough-points / hypercomplete converses apply to `p`).
* `S = ULift.{1} Sierpinski` is the two-point Sierpiński space, which has trivial sheaf shape, is
  finite coherent and locally compact, and is non-trivial (`Shv(S × P) ⟶ Shv(P)` is NOT a
  categorical equivalence).
* `p = sheafGeometricMorphism ContinuousMap.snd : Shv(S × P) ⟶ Shv(P)` is proper, its pushforward
  preserves small filtered colimits, and every slice `Shv(S × P)_{/p^* U} ⟶ Shv(P)_{/U}` is a shape
  equivalence.
* Applying `CellLikeArbitraryBaseConverse.isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace`
  concludes `IsToposCellLike IsProperGeometricMorphism p`.
* We also directly instantiate `CellLikeArbitraryBaseConverse.isIso_unit_of_isTruncatedObject_neg_one`
  (unconditional, with no filtered-colimit hypothesis) on a nontrivial open subterminal of `Shv(P)`.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeShapeEquivalence
open HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.CellLikeSliceShapeEquivalence
open HigherToposTheory.CellLikeArbitraryBaseConverse
open HigherToposTheory.SliceClassification
open scoped Simplicial

namespace HigherToposTheory.Examples.CellLikeArbitraryBaseConverse

/-! ### The two-point Sierpiński space `S` and the non-hypercomplete base `P` -/

/-- The two-point Sierpiński space: `closedPt` (`isOpenPt = false`) is a closed point and `openPt`
(`isOpenPt = true`) is an open dense point. -/
@[ext] structure Sierpinski : Type where
  /-- Whether the point is the open dense point. -/
  isOpenPt : Bool
  deriving DecidableEq

noncomputable section

namespace Sierpinski

/-- The closed point of `Sierpinski`. -/
def closedPt : Sierpinski := ⟨false⟩

/-- The open dense point of `Sierpinski`. -/
def openPt : Sierpinski := ⟨true⟩

instance : Finite Sierpinski :=
  Finite.of_equiv Bool
    { toFun := Sierpinski.mk
      invFun := Sierpinski.isOpenPt
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Partial order with `closedPt < openPt`; the upper sets are `∅`, `{openPt}`, and `univ`. -/
instance : PartialOrder Sierpinski where
  le a b := a.isOpenPt ≤ b.isOpenPt
  le_refl a := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b hab hba := Sierpinski.ext (le_antisymm hab hba)

instance : TopologicalSpace Sierpinski := Topology.upperSet Sierpinski

instance : Topology.IsUpperSet Sierpinski := ⟨rfl⟩

theorem isOpen_iff_isUpperSet {U : Set Sierpinski} : IsOpen U ↔ IsUpperSet U := Iff.rfl

theorem isOpen_singleton_openPt : IsOpen ({Sierpinski.openPt} : Set Sierpinski) := by
  rw [isOpen_iff_isUpperSet]
  intro a b hab ha
  rcases ha with rfl
  exact Sierpinski.ext (Bool.eq_true_of_true_le hab)

theorem specializes_openPt (y : Sierpinski) : Sierpinski.openPt ⤳ y := by
  rw [specializes_iff_forall_open]
  intro U hU hy
  exact (isOpen_iff_isUpperSet.1 hU) (Bool.le_true y.isOpenPt) hy

end Sierpinski

/-- Lifted two-point Sierpiński space in `Type 1`. -/
abbrev SierpinskiSpace : Type 1 := ULift.{1} Sierpinski

/-- Lifted infinite pseudosphere in `Type 1` (`Shv(BaseSpace)` is not hypercomplete and does not
have enough points). -/
abbrev BaseSpace : Type 1 := ULift.{1} (ULift.{0} PseudoSphere)

instance : Finite SierpinskiSpace := Finite.of_equiv Sierpinski Equiv.ulift.symm

instance : NoetherianSpace SierpinskiSpace :=
  ((noetherianSpace_tfae _).out 1 3).2 fun s ↦ (Set.toFinite s).isCompact

instance : NoetherianSpace BaseSpace :=
  ((Homeomorph.ulift.trans Homeomorph.ulift).isInducing.noetherianSpace)

instance : NoetherianSpace (SierpinskiSpace × BaseSpace) := by
  refine ((noetherianSpace_tfae _).out 1 3).2 fun s ↦ ?_
  have hs : s = ⋃ a : SierpinskiSpace, (Prod.mk a) '' (Prod.mk a ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [hs]
  refine isCompact_iUnion fun a ↦ ?_
  exact (NoetherianSpace.isCompact (Prod.mk a ⁻¹' s)).image (continuous_const.prodMk continuous_id)

theorem isLocallyCompactHTT_sierpinskiSpace : IsLocallyCompactHTT SierpinskiSpace := by
  intro U hU x hx
  exact ⟨U, (Set.toFinite U).isCompact, Set.Subset.rfl, U, hU, hx, Set.Subset.rfl⟩

/-- `Shv(BaseSpace)` is not hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_baseSpace_ne_top :
    hypercompletion (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) ≠ ⊤ :=
  hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0}

/-- `Shv(BaseSpace)` does not have enough points. -/
theorem not_hasEnoughPoints_sheavesOfSpace_baseSpace :
    ¬ HasEnoughPoints (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) :=
  not_hasEnoughPoints_sheavesOfSpace_pseudoSphere.{0}

/-! ### `SierpinskiSpace` has trivial sheaf shape -/

theorem hasTrivialSheafShape_sierpinskiSpace : HasTrivialSheafShape SierpinskiSpace := by
  let pt : Type 1 := ULift.{1} PUnit.{1}
  let j : C(pt, SierpinskiSpace) := ContinuousMap.const pt (ULift.up Sierpinski.openPt)
  let q : C(SierpinskiSpace, pt) := ContinuousMap.const SierpinskiSpace (ULift.up PUnit.unit)
  have hqj : ∀ x : pt, q (j x) = x := fun x ↦ Subsingleton.elim _ _
  have hjq : ∀ y : SierpinskiSpace, j (q y) ⤳ y := fun y ↦ by
    rw [specializes_iff_forall_open]
    intro U hU hy
    exact (Sierpinski.specializes_openPt y.down).mem_open (hU.preimage continuous_uliftUp) hy
  let : ((ihom (nerve (Opens pt)ᵒᵖ)).obj spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens SierpinskiSpace)ᵒᵖ)).obj spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hPre := isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_ge
    (D := spaces.{0}) (preimageOpens q) (preimageOpens j)
    (fun U y hy ↦ (hjq y).mem_open U.isOpen hy)
    (fun W ↦ Opens.ext (Set.ext fun x ↦ by
      change q (j x) ∈ W ↔ x ∈ W
      rw [hqj]))
  have hs {Z W : Type 1} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W)) :
      AreHomotopic ((sheavesOfSpace Z spaces.{0}).ι ≫
        (pre (nerveMap (preimageOpens f).monotone.functor.op)).app spaces.{0})
        (sheafDirectImage f spaces.{0} ≫ (sheavesOfSpace W spaces.{0}).ι) :=
    sheafDirectImage_ι f spaces.{0} ▸ AreHomotopic.refl _
  have hAdj : IsQuasicategoryLeftAdjoint (sheafDirectImage j spaces.{0})
      (sheafDirectImage q spaces.{0}) :=
    isQuasicategoryLeftAdjoint_of_fullyFaithful
      (isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
      hPre (hs j) (hs q)
  have hComp : sheafDirectImage j spaces.{0} ≫ sheafDirectImage q spaces.{0} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hEq : q.comp j = ContinuousMap.id pt := ContinuousMap.ext hqj
    rw [hEq, sheafDirectImage_id]
  have hff_j : SimplicialMap.IsFullyFaithful (sheafDirectImage j spaces.{0}) :=
    hAdj.isFullyFaithful_iff_areHomotopic_id.2 (hComp ▸ AreHomotopic.refl _)
  have hff_q : SimplicialMap.IsFullyFaithful (sheafPullback q) :=
    isFullyFaithful_of_common_rightAdjoint hAdj (sheafPullback_isLeftAdjoint q) hff_j
  exact (hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback q).2 hff_q

/-! ### The moving proper geometric morphism `p : Shv(S × P) ⟶ Shv(P)` -/

/-- The projection `SierpinskiSpace × BaseSpace ⟶ BaseSpace`. -/
def projMap : C(SierpinskiSpace × BaseSpace, BaseSpace) := ContinuousMap.snd

/-- The geometric morphism `p : Shv(S × P) ⟶ Shv(P)` induced by projection onto the
non-hypercomplete base `P`. -/
def projGeometricMorphism :
    GeometricMorphism.{0, 1}
      (sheavesOfSpace (SierpinskiSpace × BaseSpace) spaces.{0} : SSet.{1})
      (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) :=
  sheafGeometricMorphism projMap

/-- `p : Shv(S × P) ⟶ Shv(P)` is proper, as the base change in `RTop` of the proper global
sections morphism `Γ_S : Shv(S) ⟶ 𝒮`. -/
theorem isProperGeometricMorphism_proj :
    IsProperGeometricMorphism projGeometricMorphism := by
  obtain ⟨σ, _, hLeft, hRight, _, hpb⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := SierpinskiSpace) (Y := BaseSpace) isLocallyCompactHTT_sierpinskiSpace
  have hΓS : IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) :=
    CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
      SierpinskiSpace (sheafGlobalSectionsGeometricMorphism SierpinskiSpace)
  exact isProperGeometricMorphism_of_isPullbackSquare σ hpb hLeft hRight hΓS

/-- The pushforward `p_* : Shv(S × P) ⟶ Shv(P)` preserves small filtered colimits. -/
theorem isKappaContinuousOfSize_proj_pushforward :
    IsKappaContinuousOfSize projGeometricMorphism.pushforward Cardinal.aleph0.{0} := by
  have : Small.{0} (CompactOpen (SierpinskiSpace × BaseSpace)) :=
    small_of_injective
      (f := fun U : CompactOpen (SierpinskiSpace × BaseSpace) ↦
        (U.1 : Set (SierpinskiSpace × BaseSpace)))
      fun _ _ h ↦ Subtype.ext (Opens.ext h)
  have : Small.{0} (CompactOpen BaseSpace) :=
    small_of_injective (f := fun U : CompactOpen BaseSpace ↦ (U.1 : Set BaseSpace))
      fun _ _ h ↦ Subtype.ext (Opens.ext h)
  refine
    { sourceQuasicategory := projGeometricMorphism.sourceTopos.quasicategory
      targetQuasicategory := projGeometricMorphism.targetTopos.quasicategory
      isRegular := Cardinal.isRegular_aleph0
      exists_colimit := fun {K} _ hK d ↦ by
        obtain ⟨c, hc, hcolim, _⟩ :=
          IsKappaFiltered.exists_colimitDiagram_sheavesOfSpace
            (X := SierpinskiSpace × BaseSpace) hK d
        exact ⟨c, hc, hcolim⟩
      preserves_colimit := fun {K} _ hK q hq ↦ ?_ }
  refine (IsKappaFiltered.isColimitDiagram_sheavesOfSpace_iff
    (X := BaseSpace) hK (q ≫ projGeometricMorphism.pushforward)).2 fun U _ ↦ ?_
  have hcomp : (q ≫ projGeometricMorphism.pushforward) ≫ sheafEvaluation spaces.{0} U =
      q ≫ sheafEvaluation spaces.{0} (preimageOpens projMap U) := by
    calc
      (q ≫ projGeometricMorphism.pushforward) ≫ sheafEvaluation spaces.{0} U
        = q ≫ (sheafDirectImage projMap spaces.{0} ≫ sheafEvaluation spaces.{0} U) :=
          Category.assoc _ _ _
      _ = q ≫ sheafEvaluation spaces.{0} (preimageOpens projMap U) := by
          rw [sheafDirectImage_sheafEvaluation]
  exact hcomp.symm ▸ ((IsKappaFiltered.isColimitDiagram_sheavesOfSpace_iff
    (X := SierpinskiSpace × BaseSpace) hK q).1 hq)
      (preimageOpens projMap U) (NoetherianSpace.isCompact _)

/-- Every slice morphism `Shv(S × P)_{/p^* U} ⟶ Shv(P)_{/U}` is a shape equivalence. -/
theorem forall_isShapeEquivalence_slice_proj :
    ∀ (U : (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) _⦋0⦌)
      (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism projGeometricMorphism U) q_U := by
  obtain ⟨σ, hTop, hLeft, hRight, hBot, hpb⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := SierpinskiSpace) (Y := BaseSpace) isLocallyCompactHTT_sierpinskiSpace
  have hΓS : IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) :=
    CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
      SierpinskiSpace (sheafGlobalSectionsGeometricMorphism SierpinskiSpace)
  have hff : SimplicialMap.IsFullyFaithful
      (sheafGlobalSectionsGeometricMorphism SierpinskiSpace).inverseImage :=
    (hasTrivialSheafShape_iff_isFullyFaithful SierpinskiSpace).1
      hasTrivialSheafShape_sierpinskiSpace
  have hSlices : ∀ (U : spaces.{0} _⦋0⦌)
      (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ToposShape.IsShapeEquivalence
        (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) U) q_U :=
    fun U q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful
      (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) hff U q_U
  exact forall_isShapeEquivalence_slice_of_isToposFiberProduct hΓS hSlices
    ⟨σ, hpb, hTop, hBot, hLeft, hRight⟩

/-- **Main witness (HTT Remark 7.3.6.7 converse on a non-hypercomplete base without enough
points).** Applying `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace`
deduces that `p : Shv(S × P) ⟶ Shv(P)` is cell-like. -/
theorem isToposCellLike_proj :
    IsToposCellLike IsProperGeometricMorphism projGeometricMorphism :=
  (isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace
    isProperGeometricMorphism_proj isKappaContinuousOfSize_proj_pushforward
    (generatesUnderSmallColimits_univ _)).2 fun U _ q_U ↦
      forall_isShapeEquivalence_slice_proj U q_U

/-- **Genuinely moving witness:** `p : Shv(S × P) ⟶ Shv(P)` is NOT a categorical equivalence.
The open subterminal `W = {openPt} × P` is non-initial in `Shv(S × P)`, whereas `p_*(W)` has empty
support and is therefore isomorphic to `p_*(∅)` in `Shv(P)`. -/
theorem not_categoricalEquivalences_proj_pushforward :
    ¬ SSet.categoricalEquivalences projGeometricMorphism.pushforward := by
  intro heq
  let : (sheavesOfSpace (SierpinskiSpace × BaseSpace) spaces.{0} : SSet.{1}).Quasicategory :=
    projGeometricMorphism.sourceTopos.quasicategory
  let : (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}).Quasicategory :=
    projGeometricMorphism.targetTopos.quasicategory
  let W : Opens (SierpinskiSpace × BaseSpace) :=
    ⟨{z | z.1.down = Sierpinski.openPt},
      Sierpinski.isOpen_singleton_openPt.preimage (continuous_uliftDown.comp continuous_fst)⟩
  have hW_ne : W ≠ ⊥ := by
    intro h
    have hmem : (ULift.up Sierpinski.openPt, ULift.up (ULift.up (⟨0, true⟩ : PseudoSphere))) ∈ W :=
      rfl
    rw [h] at hmem
    exact hmem
  let F := projGeometricMorphism.pushforward.app (op ⦋0⦌) (openSubterminal W)
  let G := projGeometricMorphism.pushforward.app (op ⦋0⦌)
    (openSubterminal (⊥ : Opens (SierpinskiSpace × BaseSpace)))
  have hF_trunc : IsTruncatedObject (-1) F :=
    SpaceSheafSubterminalOpens.isTruncatedObject_directImage projMap
      (isTruncatedObject_openSubterminal W)
  have hG_trunc : IsTruncatedObject (-1) G :=
    SpaceSheafSubterminalOpens.isTruncatedObject_directImage projMap
      (isTruncatedObject_openSubterminal ⊥)
  have hF_supp : SpaceSheafSubterminalOpens.sectionSupport F = ⊥ := by
    refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_)
    have hV := (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hF_trunc
      (SpaceSheafSubterminalOpens.sectionSupport F)).2 le_rfl
    change Nonempty ((sheafSections ((sheafDirectImage projMap spaces.{0}).app (op ⦋0⦌)
      (openSubterminal W)) (SpaceSheafSubterminalOpens.sectionSupport F)) _⦋0⦌) at hV
    rw [sheafSections, sheafValue_sheafDirectImage] at hV
    have hle : preimageOpens projMap (SpaceSheafSubterminalOpens.sectionSupport F) ≤ W :=
      nonempty_sheafSections_openSubterminal_iff.1 hV
    have hbad : (ULift.up Sierpinski.closedPt, y) ∈ W := hle hy
    exact Bool.false_ne_true (congrArg Sierpinski.isOpenPt hbad)
  have hG_supp : SpaceSheafSubterminalOpens.sectionSupport G = ⊥ := by
    refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_)
    have hV := (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hG_trunc
      (SpaceSheafSubterminalOpens.sectionSupport G)).2 le_rfl
    change Nonempty ((sheafSections ((sheafDirectImage projMap spaces.{0}).app (op ⦋0⦌)
      (openSubterminal ⊥)) (SpaceSheafSubterminalOpens.sectionSupport G)) _⦋0⦌) at hV
    rw [sheafSections, sheafValue_sheafDirectImage] at hV
    have hle : preimageOpens projMap (SpaceSheafSubterminalOpens.sectionSupport G) ≤ ⊥ :=
      nonempty_sheafSections_openSubterminal_iff.1 hV
    exact hle (show (ULift.up Sierpinski.closedPt, y) ∈
      preimageOpens projMap (SpaceSheafSubterminalOpens.sectionSupport G) from hy)
  obtain ⟨isoF⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal hF_trunc
  obtain ⟨isoG⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal hG_trunc
  rw [hF_supp] at isoF
  rw [hG_supp] at isoG
  have isoFG : (mapHomotopyCategory projGeometricMorphism.pushforward).obj
      (HomotopyCategory.mk (openSubterminal W)) ≅
      (mapHomotopyCategory projGeometricMorphism.pushforward).obj
      (HomotopyCategory.mk (openSubterminal (⊥ : Opens (SierpinskiSpace × BaseSpace)))) :=
    isoF.symm ≪≫ isoG
  have hEquiv : (mapHomotopyCategory projGeometricMorphism.pushforward).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      heq).isEquivalence_mapHomotopyCategory
  let E := (mapHomotopyCategory projGeometricMorphism.pushforward).asEquivalence
  have isoWbot : HomotopyCategory.mk (openSubterminal W) ≅
      HomotopyCategory.mk (openSubterminal (⊥ : Opens (SierpinskiSpace × BaseSpace))) :=
    E.unitIso.app _ ≪≫ E.inverse.mapIso isoFG ≪≫ (E.unitIso.app _).symm
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom isoWbot.hom
  have hWle : W ≤ ⊥ :=
    nonempty_sheafSections_openSubterminal_iff.1
      (nonempty_sheafSections_of_edge e W (nonempty_sheafSections_openSubterminal_iff.2 le_rfl))
  exact hW_ne (le_bot_iff.1 hWle)

/-! ### Unconditional unit-invertibility witness on a nontrivial open subterminal -/

/-- A proper nonempty open subset of `BaseSpace`: the smallest neighbourhood of `⟨0, true⟩`. -/
def baseOpenU0 : Opens BaseSpace :=
  ⟨{x | x.down.down ≤ (⟨0, true⟩ : PseudoSphere)},
    (PseudoSphere.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic _)).preimage
      (continuous_uliftDown.comp continuous_uliftDown)⟩

/-- Direct unconditional instantiation of `isIso_unit_of_isTruncatedObject_neg_one` (requiring no
filtered-colimit hypothesis) on the proper nonempty open subterminal `openSubterminal baseOpenU0` of
`Shv(BaseSpace)`. -/
theorem isIso_unit_nontrivial_openSubterminal_baseSpace
    (adj_p : mapHomotopyCategory projGeometricMorphism.inverseImage ⊣
      mapHomotopyCategory projGeometricMorphism.pushforward) :
    baseOpenU0 ≠ ⊥ ∧ baseOpenU0 ≠ ⊤ ∧
      IsIso (adj_p.unit.app (HomotopyCategory.mk (openSubterminal baseOpenU0))) := by
  refine ⟨?_, ?_, isIso_unit_of_isTruncatedObject_neg_one isProperGeometricMorphism_proj
    forall_isShapeEquivalence_slice_proj adj_p (isTruncatedObject_openSubterminal baseOpenU0)⟩
  · intro h
    have hmem : (ULift.up (ULift.up (⟨0, true⟩ : PseudoSphere))) ∈ baseOpenU0 :=
      show (⟨0, true⟩ : PseudoSphere) ≤ ⟨0, true⟩ from le_rfl
    rw [h] at hmem
    exact hmem
  · intro h
    have hmem : (ULift.up (ULift.up (⟨0, false⟩ : PseudoSphere))) ∈ baseOpenU0 := by
      rw [h]
      trivial
    rcases hmem with h1 | h2
    · cases h1
    · exact Nat.not_lt_zero 0 h2

end

end HigherToposTheory.Examples.CellLikeArbitraryBaseConverse
