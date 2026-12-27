module

public import HigherToposTheory.Chapter7.RationalChartCounitGluing
import all HigherToposTheory.Chapter7.RationalChartCounitGluing
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Saturated hulls of calibrated charts

The inverse image of an open rank-one image is a saturated open, over the
same literal target. On a compact calibrated valuation family the actual
rational widenings attain this hull. The corresponding relative statement
uses traces on a compact chart.
-/

public section

open CategoryTheory Opposite SSet Set TopCat TopologicalSpace Topology
open scoped Simplicial NNReal

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (U : Opens X) (hW : IsOpen (p '' (U : Set X)))

/-- The inverse image of the original chart's rank-one image, as an open of the source. -/
@[expose] def saturatedOpenHull : Opens X :=
  ⟨p ⁻¹' (p '' (U : Set X)), hW.preimage p.hom.continuous⟩

theorem le_saturatedOpenHull : U ≤ saturatedOpenHull p U hW :=
  fun _ hx ↦ ⟨_, hx, rfl⟩

theorem image_saturatedOpenHull : p '' (saturatedOpenHull p U hW : Set X) = p '' (U : Set X) :=
  Set.image_preimage_eq_of_subset (Set.image_subset_range _ _)

theorem isWideNeighborhood_saturatedOpenHull :
    IsWideNeighborhood p (saturatedOpenHull p U hW) (saturatedOpenHull p U hW) := by
  intro x hx
  change p x ∈ p '' (saturatedOpenHull p U hW : Set X) at hx
  change p x ∈ p '' (U : Set X)
  rwa [image_saturatedOpenHull p U hW] at hx

/-- Properness makes the hull of a compact chart compact. -/
theorem isCompact_saturatedOpenHull (hp : IsProperMap p) (hU : IsCompact (U : Set X)) :
    IsCompact (saturatedOpenHull p U hW : Set X) :=
  hp.isCompact_preimage (hU.image p.hom.continuous)

include hW in
theorem isOpenEmbedding_openChartImageInclusion :
    IsOpenEmbedding (openChartImageInclusion p U) :=
  hW.isOpenEmbedding_subtypeVal

/-- The hull map takes values in the original chart image, with its subspace topology. -/
@[expose] def saturatedOpenHullMap :
    (Opens.toTopCat X).obj (saturatedOpenHull p U hW) ⟶ TopCat.of (p '' (U : Set X)) :=
  TopCat.ofHom (p.hom.restrictPreimage (p '' (U : Set X)))

/-- The literal chart image of the hull has the same relative topology as the
image of the starting chart. -/
def saturatedOpenHullImageHomeomorph :
    (p '' (saturatedOpenHull p U hW : Set X)) ≃ₜ (p '' (U : Set X)) :=
  Homeomorph.setCongr (image_saturatedOpenHull p U hW)

theorem openChartMap_saturatedOpenHull_comp :
    openChartMap p (saturatedOpenHull p U hW) ≫
      TopCat.ofHom ((saturatedOpenHullImageHomeomorph p U hW : C(_, _))) =
      saturatedOpenHullMap p U hW := by
  ext x
  rfl

end HigherToposTheory.SpectralQuotientSheafDescent

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum RationalValuationTopology SpectralQuotientSheafDescent
open SpectralValuativeQuotient (nativeMap)

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [CompactSpace X]
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ y : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative y))

/-- The natural calibrated map from a compact valuation family is
topologically proper. -/
theorem isProperMap_pointMap :
    IsProperMap (nativeMap (D.pointMap hTop)) :=
  (D.pointMap hTop).continuous.isProperMap

include realize in
set_option backward.isDefEq.respectTransparency false in
/-- A rational domain with open rank-one image has a saturated hull given by
one of its original rational widenings. -/
theorem exists_rationalWidening_eq_saturatedOpenHull {d : A} {bs : List A} (ha : Admits d bs)
    (hW : IsOpen ((nativeMap (D.pointMap hTop)) '' domain v d bs)) :
    ∃ n : ℕ, 0 < n ∧ D.rationalWidening hTop d bs ha n =
      saturatedOpenHull (nativeMap (D.pointMap hTop)) (rationalOpen (v := v) hTop d bs ha) hW := by
  let p := nativeMap (D.pointMap hTop)
  let R := rationalOpen (v := v) hTop d bs ha
  let V := saturatedOpenHull p R hW
  have hV : IsWideNeighborhood p R V := le_rfl
  obtain ⟨n, hn, hle⟩ := D.exists_rationalWidening_le hTop realize ha hV
  exact ⟨n, hn, le_antisymm hle (D.isWideNeighborhood_rationalWidening hTop ha n)⟩

include realize in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
/-- Relative to a compact chart, one actual rational widening has trace equal
to the hull over the open relative rank-one image. -/
theorem exists_rationalWidening_trace_eq_saturatedOpenHull
    (U : Opens (TopCat.of X)) (hU : IsCompact (U : Set X))
    {d : A} {bs : List A} (ha : Admits d bs) (hle : rationalOpen (v := v) hTop d bs ha ≤ U) :
    let p := nativeMap (D.pointMap hTop)
    let q := openChartMap p U
    let R := (Opens.map U.inclusion').obj (rationalOpen (v := v) hTop d bs ha)
    ∀ hW : IsOpen (q '' (R : Set ↑((Opens.toTopCat (TopCat.of X)).obj U))), ∃ n : ℕ, 0 < n ∧
      (Opens.map U.inclusion').obj (D.rationalWidening hTop d bs ha n) =
        saturatedOpenHull q R hW := by
  dsimp only
  intro hW
  let p := nativeMap (D.pointMap hTop)
  let q := openChartMap p U
  let K := rationalOpen (v := v) hTop d bs ha
  let R := (Opens.map U.inclusion').obj K
  let V := saturatedOpenHull q R hW
  let B : (WideNeighborhoods q R)ᵒᵖ := op ⟨V, le_rfl⟩
  let := wideNeighborhoodTrace_final p U K hU hle
  obtain ⟨a⟩ : Nonempty (StructuredArrow B (wideNeighborhoodTrace p U K)) := inferInstance
  have hTrace : (Opens.map U.inclusion').obj a.right.unop.val ≤ V := a.hom.unop.le
  obtain ⟨n, hn, hn'⟩ := D.exists_rationalWidening_le hTop realize ha a.right.unop.property
  refine ⟨n, hn, le_antisymm (((Opens.map U.inclusion').map (homOfLE hn')).le.trans hTrace) ?_⟩
  exact isWideNeighborhood_trace p U K (D.isWideNeighborhood_rationalWidening hTop ha n)

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
