module

import HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-! A coequalizer with a moving augmentation and a supplied self-pullback in the
walking coherent isomorphism. Postcomposition exchanges its vertices. -/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.CoequalizerSelfPullback

open AugmentedParallelPair GroupoidResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev C := SSet.coherentIso.{0}
private abbrev A := (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ
private abbrev P := (AsSmall.{0} AugmentedParallelPair)ᵒᵖ

private def labels : A ⥤ WalkingIso.{0} where
  obj a := match AsSmall.down.obj a.unop with
    | .star => WalkingIso.zero
    | .of j => if j.len = 0 then WalkingIso.one else WalkingIso.zero
  map _ := default
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def V : AugmentedSimplicialObjectIn C := nerveMap labels
private def U : index.{0} ⟶ C := indexInclusion ≫ V
private def square := augmentationPullbackSquare V

private theorem colimit {K : SSet.{0}} (q : simplicialRightCone K ⟶ C) :
    IsColimitDiagram q :=
  (isRelativeColimitDiagram_terminal_iff q).1
    (isRelativeColimitDiagram_of_trivialKanFibrations
      (show trivialKanFibrations (terminal.from C) by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact coherentIso.rlp_terminal_from) q)

private theorem limit {K : SSet.{0}} (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram q := by
  let p := SSet.opFunctor.map (terminal.from C)
  have hp : trivialKanFibrations p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (rlp_monomorphisms_op_iff (terminal.from C)).2 coherentIso.rlp_terminal_from
  let hT : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{0})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ SSet.opEquivalence.counitIso.inv.app X ≫ SSet.opFunctor.map
        (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X _ ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        exact (terminalIsTerminal.ofIso (SSet.opEquivalence.unitIso.app (⊤_ SSet.{0}))).hom_ext _ _)
  apply (isLimitDiagram_iff_isColimitDiagram_opposite q).2
  exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hT p _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations hp _)

private theorem extend {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (a : A ⟶ C) :
    ∃ b : B ⟶ C, i ≫ b = a := by
  let h : CommSq a i (terminal.from C) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from i inferInstance).sq_hasLift h).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem realizations : HasSimplicialRealizations C := by
  intro W
  let i := simplicialObjectAugmentationInclusion.{0}
  let : Mono i := by
    change Mono simplicialObjectAugmentationInclusion.{0}
    rw [← simplicialObjectAugmentationIso_inl]
    let : Mono (simplicialJoinInl (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0})) := mono_inl _ _
    exact mono_comp _ _
  obtain ⟨W', h⟩ := extend i W
  exact ⟨W', (AugmentedSimplicialObjectIn.forget_eq W').trans h, colimit _⟩

private theorem effective (W : SimplicialObjectIn C) (_ : IsGroupoidObject W) :
    IsEffectiveGroupoid W := by
  obtain ⟨W', h⟩ := realizations W
  exact ⟨W', h, fun _ ↦ limit _⟩

private def faceMap (v : Fin 2) : (Δ[1] : SSet.{0}) ⟶ index.{0} :=
  let d : (op (AsSmall.up.obj .degreeOne) : P) ⟶ op (AsSmall.up.obj .degreeZero) :=
    (AsSmall.up.map ((augmentationHomEquiv 0 .degreeOne).symm
      (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)))).op
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ d)

private theorem face_image (i : Fin 2) :
    faceMap i ≫ U = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  apply SSet.yonedaEquiv.injective
  rw [U, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  dsimp only [faceMap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (nerveMap labels).app (op ⦋1⦌)
      ((nerveMap _).app (op ⦋1⦌) (ComposableArrows.mk₁ _)) =
    ComposableArrows.mk₁ WalkingIso.iso.hom
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
  congr 1

private theorem augmentation_image :
    augmentationIndex ≫ U = SSet.yonedaEquiv.symm coherentIso.inv.edge := by
  rw [U, augmentationIndex_inclusion_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, show augmentedSimplicialObjectAugmentation.{0} =
    augmentationEdgeMap.{0} from rfl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (nerveMap labels).app (op ⦋1⦌) (ComposableArrows.mk₁ _) =
    ComposableArrows.mk₁ WalkingIso.iso.inv
  rw [nerveMap_app_mk₁]
  congr 1

private def coneLeg (k : WalkingPair) :
    (Δ[1] : SSet.{0}) ⟶ simplicialJoin (Δ[0] : SSet.{0})
      (nerve SimplicialObjectRestriction.FaceCospan.{0}) :=
  (simplicialJoinStdIso.{0} 0 0).inv ≫
    simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const (ComposableArrows.mk₀
        (AsSmall.up.obj (some k) : SimplicialObjectRestriction.FaceCospan.{0})))

private def cospanLeg (k : WalkingPair) :
    (Δ[1] : SSet.{0}) ⟶ nerve SimplicialObjectRestriction.FaceCospan.{0} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (AsSmall.up.map (WidePullbackShape.Hom.term k)))

private theorem faceMap_inclusion (i : Fin 2) :
    faceMap i ≫ indexInclusion = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).op :
        augmentedSimplicialObjectIndex.{0} _⦋1⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [faceMap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (nerveMap _).app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
  rw [nerveMap_app_mk₁]
  rfl

private theorem coneLeg_square (k : WalkingPair) :
    coneLeg k ≫ square = faceMap (WalkingPair.casesOn k 0 1) ≫ U := by
  have h : coneLeg k ≫ augmentationPullbackSquareIndex.{0} =
      faceMap (WalkingPair.casesOn k 0 1) ≫ indexInclusion := by
    cases k
    · exact augmentationPullbackSquareIndex_edge_left.trans (faceMap_inclusion 0).symm
    · exact augmentationPullbackSquareIndex_edge_right.trans (faceMap_inclusion 1).symm
  rw [square, augmentationPullbackSquare, ← Category.assoc, h, U, Category.assoc]

private theorem cospanLeg_square (k : WalkingPair) :
    cospanLeg k ≫ simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ square =
      augmentationIndex ≫ U := by
  have h : cospanLeg k ≫ nerveMap augmentationCospanFunctor.{0} =
      augmentedSimplicialObjectAugmentation := by
    apply SSet.yonedaEquiv.injective
    have hAug : SSet.yonedaEquiv augmentedSimplicialObjectAugmentation.{0} =
        augmentationEdge.{0} := Equiv.apply_symm_apply _ _
    rw [cospanLeg, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, nerveMap_app_mk₁]
    refine Eq.trans ?_ hAug.symm
    cases k <;> rfl
  rw [square, augmentationPullbackSquare, ← Category.assoc (simplicialJoinInr _ _),
    augmentationPullbackSquareIndex_inr, ← Category.assoc, h, U, augmentationIndex_inclusion_assoc]

/-- Both supplied faces run from the first vertex to the second, the coequalizer augmentation
runs back, and the supplied self-pullback is preserved by the endpoint swap. -/
example :
    (∀ i, faceMap i ≫ U = SSet.yonedaEquiv.symm coherentIso.hom.edge) ∧
      augmentationIndex ≫ U = SSet.yonedaEquiv.symm coherentIso.inv.edge ∧
      (∀ k, coneLeg k ≫ square = faceMap (WalkingPair.casesOn k 0 1) ≫ U) ∧
      (∀ k, cospanLeg k ≫ simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ square =
        augmentationIndex ≫ U) ∧
      IsLimitDiagram (square ≫ coherentEndpointSwap.hom) := by
  refine ⟨face_image, augmentation_image, coneLeg_square, cospanLeg_square, ?_⟩
  apply isLimitDiagram_coequalizer_selfPullback coherentEndpointSwap.hom
    (U := U) (q := square)
  · intro K _ D
    let i := simplicialJoinInl K (Δ[0] : SSet.{0})
    let : Mono i := mono_inl _ _
    obtain ⟨c, hc⟩ := extend i D
    exact ⟨c, hc, colimit c⟩
  · intro x D
    let i := simplicialJoinInr (Δ[0] : SSet.{0})
      (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty 0) x)
    let : Mono i := mono_inr _ _
    obtain ⟨c, hc⟩ := extend i D
    exact ⟨c, hc, limit c⟩
  · exact fun {_} [_] _ _ ↦ colimit _
  · exact effective
  · exact effective
  · exact colimit (coequalizerConeIndex ≫ U)
  · exact fun _ _ _ ↦ limit _
  · exact limit _
  · rw [square, augmentationPullbackSquare_base, U, augmentationIndex_inclusion_assoc]

end
end HigherToposTheory.Examples.CoequalizerSelfPullback
