module

import HigherToposTheory.Chapter7.CalibratedSpaceChartCounit
import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.CalibratedValuationSheafCounit
import HigherToposTheory.Chapter7.PointChartPullbackReadback
import all HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms
import all Examples.CalibratedValuativeQuotient
import all Examples.RationalFractionSpectrum

/-!
# Compact-open inverse image on the two-point 2-adic product spectrum

The first and second projections give distinct actual calibrated valuations.
The rational domain with denominator (1,0) separates the two spectrum points
and witnesses the compact-open comparison for the calibrated map.
-/

open CategoryTheory Filter Opposite SSet Set TopCat Topology TopologicalSpace
open HigherToposTheory HigherToposTheory.BoundedSpectrum
open HigherToposTheory.CalibratedValuativeQuotient
open HigherToposTheory.CalibratedValuationSpectrumExamples
open HigherToposTheory.SpectralQuotientSheafDescent
open scoped Simplicial NNReal

namespace HigherToposTheory.CalibratedProductInverseImage.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev K := ℚ_[2]
private abbrev A := K × K
private abbrev laws := HigherToposTheory.RationalFractionSpectrum.Examples.padicLaws
private abbrev integral := HigherToposTheory.CalibratedValuativeQuotient.Examples.integral
private abbrev norm_comparisons :=
  HigherToposTheory.CalibratedValuativeQuotient.Examples.norm_comparisons

private def projection (b : Bool) : A →+* K :=
  b.rec (RingHom.fst K K) (RingHom.snd K K)

private abbrev v (b : Bool) : AddValuation A (WithTop ℤ) := rawValuation.comap (projection b)

private def data : CalibrationData v (diagonal K) nnNormHom (productControl laws) where
  π := twoUnit
  small := two_small
  u _ := 1
  parameter_value b := by cases b <;> exact rawValuation_two
  balls_open b g := by
    cases b
    · exact (raw_balls_open g).preimage continuous_fst
    · exact (raw_balls_open g).preimage continuous_snd
  parameter_nilpotent := product_tendsto
  Aplus := integral.prod integral
  base_integral a ha := by
    change (0 : WithTop ℤ) ≤ rawValuation a ∧ (0 : WithTop ℤ) ≤ rawValuation a
    have h := (norm_comparisons 1 a).2 (by simpa only [norm_one] using
      (show ‖a‖ ≤ 1 from NNReal.coe_le_coe.mpr ha))
    rw [rawValuation.map_one] at h
    exact ⟨h, h⟩
  integral_bound b a ha := by
    change (0 : WithTop ℤ) ≤ rawValuation a.1 ∧ (0 : WithTop ℤ) ≤ rawValuation a.2 at ha
    cases b
    · exact ha.1
    · exact ha.2
  metric_control := dist_eq_norm
  control_one := by change ‖(1 : A)‖ ≤ 1; exact norm_one.le
  inverse_bound := by
    change max ‖(↑twoUnit⁻¹ : K)‖ ‖(↑twoUnit⁻¹ : K)‖ ≤ ‖(↑twoUnit⁻¹ : K)‖
    rw [max_self]
  parameter_bound := by
    change max ‖(↑twoUnit : K)‖ ‖(↑twoUnit : K)‖ ≤ ‖(↑twoUnit⁻¹ : K)‖⁻¹
    rw [max_self]
    exact padic_unit_bound

private abbrev Y := ProductPoints laws

private theorem calibratedMap_left : data.point false = leftPoint laws :=
  data.point_eq_of_realized false _ (fun _ _ h ↦ raw_order h)

private theorem calibratedMap_right : data.point true = rightPoint laws :=
  data.point_eq_of_realized true _ (fun _ _ h ↦ raw_order h)

private theorem calibratedMap_eq_product_homeo (b : Bool) : data.point b = product_homeo laws b := by
  cases b
  · exact calibratedMap_left
  · exact calibratedMap_right

private instance : DiscreteTopology Y := (product_homeo laws).symm.isEmbedding.discreteTopology

private def calibratedMap : C(Bool, Y) :=
  ⟨data.point, continuous_of_discreteTopology⟩

private abbrev p := SpectralValuativeQuotient.nativeMap (uliftContinuousMap.{0, 1} calibratedMap)

private def leftOpen : Opens (ULift.{1} Y) :=
  ⟨{ULift.up (leftPoint laws)}, isOpen_discrete _⟩

/-- The sheafification unit on the preimage Kan extension is invertible on
compact opens of the genuine two-point calibrated product. The coefficient
sheaf detects the two distinct calibrated points. -/
private theorem calibratedProduct_sheafification_unit_moving :
    data.point false ≠ data.point true ∧
      ULift.up (data.point false) ∈ leftOpen ∧ ULift.up (data.point true) ∉ leftOpen ∧
      IsIso ((mapHomotopyCategory ((MonoidalClosed.pre (compactOpensInclusion (ULift.{1} Bool))).app
        spaces.{0})).map ((preimageSheafificationAdjunction (X := TopCat.of (ULift.{1} Bool))).unit.app
          (HomotopyCategory.mk ((presheafInverseImage p).app (op ⦋0⦌) (openSubterminal leftOpen).val)))) := by
  rw [calibratedMap_left, calibratedMap_right]
  refine ⟨left_ne_right laws, Set.mem_singleton _, ?_, ?_⟩
  · exact fun h ↦ (left_ne_right laws) (congrArg ULift.down (Set.mem_singleton_iff.1 h)).symm
  · let e : ULift.{1} Bool ≃ₜ ULift.{1} Y :=
      Homeomorph.ulift.trans ((product_homeo laws).trans Homeomorph.ulift.symm)
    have hp (x : ULift.{1} Bool) : p x = e x :=
      congrArg ULift.up (calibratedMap_eq_product_homeo x.down)
    have hg (x : ULift.{1} Bool) : e.symm (p x) ⤳ x := by
      rw [hp, e.symm_apply_apply]
    exact isIso_preimageSheafification_unit p e.symm hg
      (fun y ↦ (hp (e.symm y)).trans (e.apply_symm_apply y)) (openSubterminal leftOpen)

private abbrev productMap := SpectralValuativeQuotient.nativeMap calibratedMap

private def productChart : Opens Bool :=
  ⟨{false}, isOpen_discrete _⟩

/-- The chosen domain is the literal rational inequality with denominator
(1,0) and numerator 1. -/
private theorem productChart_eq_rational :
    (productChart : Set Bool) =
      RationalValuationTopology.domain v (1, 0) [1] := by
  ext b
  cases b
  · have hden : v false (1, 0) = 0 := rawValuation.map_one
    simp [productChart, RationalValuationTopology.domain, hden]
  · have hden : v true (1, 0) = ⊤ := rawValuation.map_zero
    simp [productChart, RationalValuationTopology.domain, hden]

private def productAdjunction :
    mapHomotopyCategory (spaceReadbackInverseImage productMap) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage productMap) :=
  (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} calibratedMap)).nonempty_adjunction.some

/-- On the actual two-point calibrated spectrum, the rational subterminal
moves between the two raw valuations. Its counit is invertible and the
canonical readback cone at that rational domain is colimiting. -/
private theorem calibratedProduct_counit_readback_moving :
    let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
    IsCompact (productChart : Set Bool) ∧ false ∈ productChart ∧ true ∉ productChart ∧
      IsIso (productAdjunction.counit.app (HomotopyCategory.mk F)) ∧
      IsColimitDiagram (spaceDirectImageReadback productMap productChart F) := by
  dsimp only
  let U := Homeomorph.ulift.{1, 0}.opensCongr.symm productChart
  let F := openSubterminal U
  have hinj : Function.Injective calibratedMap := fun x y h ↦
    (product_homeo laws).injective ((calibratedMap_eq_product_homeo x).symm.trans
      (h.trans (calibratedMap_eq_product_homeo y)))
  have hc : IsClosedMap productMap := fun _ _ ↦ isClosed_discrete _
  have hc' : IsClosedMap (uliftContinuousMap.{0, 1} calibratedMap) := fun _ _ ↦ isClosed_discrete _
  have hε : IsIso (productAdjunction.counit.app (HomotopyCategory.mk F)) := by
    apply (isIso_counit_openSubterminal_iff (uliftContinuousMap.{0, 1} calibratedMap)
      hc' productAdjunction U).2
    intro x y hp hx
    exact (ULift.ext (hinj (congrArg ULift.down hp))) ▸ hx
  have hSat : IsWideNeighborhood productMap productChart productChart := by
    rintro x ⟨y, hy, h⟩
    exact hinj h ▸ hy
  refine ⟨isCompact_singleton, Set.mem_singleton _, ?_, hε, ?_⟩
  · simp [productChart]
  · exact spaceDirectImageReadback_of_isIso_counit productMap productChart productAdjunction F
      ((isColimitDiagram_spaceDirectImageReadback_iff productMap productChart hc _).2
        (isColimitDiagram_spaceWideNeighborhoodReadback_saturated productMap productChart hSat _)) hε

/-- The prescribed unit at the left rational open is the actual mixed
restriction. Its preimage contains the first raw point and omits the second. -/
private theorem calibratedProduct_presheaf_unit_mixed :
    let B := (openSubterminal leftOpen).val
    let j := preimageOpens p.hom
    let G := (functionSpaceVertexEquiv _ spaces.{0}).symm
      ((preimageCollageExtension p).app (op ⦋0⦌) B)
    ULift.up false ∈ j leftOpen ∧ ULift.up true ∉ j leftOpen ∧
      (((prescribedPresheafInverseImageUnit p).component B).map
        (evalAtVertex (posetOpVertex leftOpen) spaces.{0})).edge =
      ((nerve.edgeMk ((homOfLE
        (MonotoneCollage.target_le_source.2 (le_refl (j leftOpen)))).op)).map G).edge := by
  dsimp only
  refine ⟨?_, ?_, prescribedPresheafInverseImageUnit_eval p _ leftOpen⟩
  · change ULift.up (data.point false) ∈ leftOpen
    exact calibratedProduct_sheafification_unit_moving.2.1
  · change ULift.up (data.point true) ∉ leftOpen
    exact calibratedProduct_sheafification_unit_moving.2.2.1

private theorem calibratedProduct_pullback_fullyFaithful :
    SimplicialMap.IsFullyFaithful (sheafPullback p.hom) := by
  let e : Bool ≃ₜ Y := product_homeo laws
  have he : uliftContinuousMap.{0, 1} (e : C(Bool, Y)) = p.hom :=
    ContinuousMap.ext fun x ↦ congrArg ULift.up (calibratedMap_eq_product_homeo x.down).symm
  rw [← he]
  exact ((CellLikeFiberVsToposComparison.isToposCellLikeMap_iff _).1
    (CellLikeFiberVsToposComparison.isToposCellLikeMap_of_homeomorph e)).2

/-- The composite adjunction unit is invertible on the subterminal of the
left-hand spectrum point. Its transport is the actual chosen unit. -/
private theorem calibratedProduct_composite_unit_moving :
    let B := HomotopyCategory.mk (openSubterminal leftOpen)
    let adj := (sheafPullback_isLeftAdjoint p.hom).nonempty_adjunction.some
    ULift.up (data.point true) ∉ leftOpen ∧
    IsIso ((compositeSheafInverseImageAdjunction p).unit.app B) ∧
    (hoSheafInclusion (TopCat.of (ULift.{1} Y))).map (adj.unit.app B) =
      (hoSheafInclusion (TopCat.of (ULift.{1} Y))).map
        ((compositeSheafInverseImageAdjunction p).unit.app B) ≫
      (hoSheafInclusion (TopCat.of (ULift.{1} Y))).map
        ((mapHomotopyCategory (sheafDirectImage p.hom spaces.{0})).map
          (((compositeSheafInverseImageAdjunction p).leftAdjointUniq adj).hom.app B)) := by
  dsimp only
  exact ⟨calibratedProduct_sheafification_unit_moving.2.2.1,
    isIso_compositeSheafInverseImageAdjunction_unit p calibratedProduct_pullback_fullyFaithful _,
    compositeSheafInverseImage_unit_transport p _ _⟩

/-- The left-hand open of the rank-one spectrum is a proper neighborhood of
the compact rational domain's image. Its stage is retained in the collage. -/
private theorem calibratedProduct_collage_readback_moving :
    ∃ V : RankOneImageNeighborhoods productMap productChart,
      data.point true ∉ V.val ∧
      (simplicialRightConeDiagram.app _ ≫ preimageCollageReadbackCone productMap productChart).app
        (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op V))) =
          posetOpVertex (MonotoneCollage.source
            (Homeomorph.ulift.{1, 0}.opensCongr.symm V.val)) ∧
      let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
      preimageCollageReadbackCone productMap productChart ≫
          MonotoneCollage.collapseNerve (liftedPreimageOpens productMap) ≫ sheafDiagram F =
        spaceDirectImageReadback productMap productChart F := by
  let V : Opens Y := ⟨{leftPoint laws}, isOpen_discrete _⟩
  have hV : productMap '' (productChart : Set Bool) ⊆ (V : Set Y) := by
    rintro _ ⟨b, hb, rfl⟩
    have h : b = false := Set.mem_singleton_iff.1 hb
    subst b
    exact Set.mem_singleton_iff.2 calibratedMap_left
  refine ⟨⟨V, hV⟩, ?_, preimageCollageReadbackCone_stage _ _ _,
    preimageCollageReadbackCone_collapse _ _ _⟩
  exact fun h ↦ left_ne_right laws ((Set.mem_singleton_iff.1 h).symm.trans calibratedMap_right)

/-- The general comparison supplies the readback of the chosen pullback on
the proper rational domain. The two canonical cones for its moving
subterminal detect the evaluation of the actual counit. -/
private theorem calibratedProduct_compact_counit_readback_moving :
    let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
    (productChart : Set Bool) = RationalValuationTopology.domain v (1, 0) [1] ∧
      false ∈ productChart ∧ true ∉ productChart ∧
      IsColimitDiagram (spaceDirectImageReadback productMap productChart F) ∧
      IsIso ((mapHomotopyCategory
        (sheafEvaluation spaces.{0} (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart))).map
        (productAdjunction.counit.app (HomotopyCategory.mk F))) := by
  dsimp only
  let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm productChart)
  let e : Bool ≃ₜ Y := product_homeo laws
  have hp (x : Bool) : productMap x = e x := calibratedMap_eq_product_homeo x
  have hg (x : Bool) : e.symm (productMap x) ⤳ x := by rw [hp, e.symm_apply_apply]
  have hs (y : Y) : productMap (e.symm y) = y := (hp (e.symm y)).trans (e.apply_symm_apply y)
  have h := calibratedProduct_counit_readback_moving
  have hSource := isColimitDiagram_spaceDirectImageReadback_pullback productMap productChart
    e.symm hg hs calibratedProduct_pullback_fullyFaithful h.1
    ((spaceReadbackDirectImage productMap).app (op ⦋0⦌) F)
  have hTarget := h.2.2.2.2
  exact ⟨productChart_eq_rational, h.2.1, h.2.2.1, hTarget,
    isIso_spaceReadbackCounit_sheafEvaluation_of_readback productMap productChart productAdjunction
      calibratedProduct_pullback_fullyFaithful F hSource hTarget⟩

/-- On the actual chart to its image, both calibrated valuations are present.
The literal rational domain keeps only the first valuation and the chart
counit gives colimit readback for its subterminal. -/
private theorem calibratedProduct_openChart_counit_moving :
    let U : Opens (TopCat.of Bool) := ⊤
    let q := openChartMap productMap U
    let V := (Opens.map U.inclusion').obj productChart
    let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm V)
    let adj := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} q.hom)).nonempty_adjunction.some
    q ⟨false, trivial⟩ ≠ q ⟨true, trivial⟩ ∧
      (⟨false, trivial⟩ : U) ∈ V ∧ (⟨true, trivial⟩ : U) ∉ V ∧
      IsIso (adj.counit.app (HomotopyCategory.mk F)) ∧
      IsColimitDiagram (spaceDirectImageReadback q V F) := by
  dsimp only
  let U : Opens (TopCat.of Bool) := ⊤
  let q := openChartMap productMap U
  let V := (Opens.map U.inclusion').obj productChart
  let F := openSubterminal (Homeomorph.ulift.{1, 0}.opensCongr.symm V)
  let adj := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} q.hom)).nonempty_adjunction.some
  let e : Bool ≃ₜ Y := product_homeo laws
  have hp (x : Bool) : productMap x = e x := calibratedMap_eq_product_homeo x
  have hg (x : Bool) : e.symm (productMap x) ⤳ x := by rw [hp, e.symm_apply_apply]
  have hs (y : Y) : productMap (e.symm y) = y := (hp (e.symm y)).trans (e.apply_symm_apply y)
  have hU : IsCompact (U : Set Bool) := isCompact_univ
  have hFF := isFullyFaithful_sheafPullback_openChartMap productMap U
    (hasCoveringDimLE_zero_of_discrete Y) e.symm hg hs hU
  have hi : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    have h' : productMap x.val = productMap y.val := congrArg Subtype.val h
    exact e.injective ((hp x.val).symm.trans (h'.trans (hp y.val)))
  have hc : IsClosedMap (uliftContinuousMap.{0, 1} q.hom) := fun _ _ ↦ isClosed_discrete _
  have hε : IsIso (adj.counit.app (HomotopyCategory.mk F)) := by
    apply (isIso_counit_openSubterminal_iff _ hc adj _).2
    intro x y h hx
    exact ULift.ext (hi (congrArg ULift.down h)) ▸ hx
  refine ⟨fun h ↦ Bool.noConfusion (congrArg Subtype.val (hi h)), Set.mem_singleton _,
    Bool.noConfusion ∘ Set.mem_singleton_iff.1, hε, ?_⟩
  have : CompactSpace (productMap '' (U : Set Bool)) :=
    isCompact_iff_compactSpace.mp (hU.image productMap.hom.continuous)
  have hV : IsCompact (V : Set ↑((Opens.toTopCat (TopCat.of Bool)).obj U)) :=
    U.isOpenEmbedding.isInducing.isCompact_preimage' isCompact_singleton (by
      rw [Opens.set_range_inclusion']
      exact Set.subset_univ _)
  have : QuasiSeparatedSpace ↑((Opens.toTopCat (TopCat.of Bool)).obj U) :=
    U.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace ↑((Opens.toTopCat (TopCat.of Bool)).obj U) :=
    U.isOpenEmbedding.prespectralSpace
  apply spaceDirectImageReadback_of_isIso_counit q V adj F _ hε
  exact isColimitDiagram_spaceDirectImageReadback_pullback q V
    (openChartGeneric productMap U e.symm hg)
    (openChartGeneric_specializes productMap U e.symm hg)
    (openChartMap_generic productMap U e.symm hg hs) hFF hV _

end

end HigherToposTheory.CalibratedProductInverseImage.Examples
