module

public import HigherToposTheory.Chapter7.CompactOpenPullbackReadback
public import HigherToposTheory.Chapter7.CalibratedValuationCellLike
import HigherToposTheory.Chapter7.IrreducibleSheafShapeComparison
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient

/-!
# The actual counit on a compact calibrated chart

A compact open chart with a chosen generic in each point fiber has a fully
faithful inverse image when the Hausdorff rank-one target has finite covering
dimension. The space-valued rational trace cone is colimiting when the
actual counit of the smaller chart map is invertible.
-/

public section

open CategoryTheory Opposite Set SSet TopCat TopologicalSpace Topology
open scoped Simplicial NNReal

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y]
    (p : X ⟶ Y) (U : Opens X)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the actual compact open chart to its literal
image is fully faithful, using the original generic points of its fibers. -/
theorem isFullyFaithful_sheafPullback_openChartMap {n : ℕ} (hDim : HasCoveringDimLE Y n)
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hs : ∀ y, p (η y) = y)
    (hU : IsCompact (U : Set X)) :
    SimplicialMap.IsFullyFaithful (spaceReadbackInverseImage (openChartMap p U)) := by
  let q := openChartMap p U
  let S := ↑((Opens.toTopCat X).obj U)
  have hImage : IsCompact (p '' (U : Set X)) := hU.image p.hom.continuous
  have : CompactSpace (p '' (U : Set X)) := isCompact_iff_compactSpace.mp hImage
  have : CompactSpace S := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace S := U.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace S := U.isOpenEmbedding.prespectralSpace
  have : CompactSpace (ULift.{u + 1} S) := Homeomorph.ulift.symm.compactSpace
  have : QuasiSeparatedSpace (ULift.{u + 1} S) := Homeomorph.ulift.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace (ULift.{u + 1} S) := Homeomorph.ulift.isOpenEmbedding.prespectralSpace
  have : CompactSpace (ULift.{u + 1} (p '' (U : Set X))) := Homeomorph.ulift.symm.compactSpace
  have hp := isProperGeometricMorphism_coherent_to_locallyCompactHausdorff
    (uliftContinuousMap.{u, u + 1} q.hom)
  apply ((CellLikeProperMorphisms.isToposCellLike_iff_hasFiberwiseTrivialShape
    (p := q.hom) (hDim.of_isClosed hImage.isClosed) hp).2 ?_).2
  intro y
  let z : (q.hom ⁻¹' {y} : Set U) :=
    ⟨openChartGeneric p U η hg y, openChartMap_generic p U η hg hs y⟩
  have hz (x : (q.hom ⁻¹' {y} : Set U)) : z ⤳ x := by
    apply (subtype_specializes_iff _ _).2
    have hq : q x.val = y := x.property
    let t : U := x.val
    exact (congrArg (fun y ↦ openChartGeneric p U η hg y ⤳ t) hq).mp
      (openChartGeneric_specializes p U η hg t)
  have : IrreducibleSpace (q.hom ⁻¹' {y} : Set U) :=
    SpectralValuativeQuotient.irred_of_generic z hz
  have : IrreducibleSpace (ULift.{u + 1} (q.hom ⁻¹' {y} : Set U)) :=
    Homeomorph.ulift.irreducibleSpace_iff.2 inferInstance
  exact IrreducibleSpaceShape.hasTrivialSheafShape_of_irreducible

end HigherToposTheory.SpectralQuotientSheafDescent

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum RationalValuationTopology SpectralQuotientSheafDescent
open SpectralValuativeQuotient (nativeMap)

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (realize : ∀ y : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative y))

include realize in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The trace of the canonical rational widening cone is colimiting when the
actual smaller-chart counit on the restricted sheaf is invertible. -/
theorem spaceRationalTraceCounitComparison_of_coveringDim {n : ℕ}
    (hDim : HasCoveringDimLE (Points i (fun c ↦ (rk c : ℝ)) N) n)
    (U : Opens (TopCat.of X)) (d : A) (bs : List A) (ha : Admits d bs)
    (hU : IsCompact (U : Set X)) (hle : rationalOpen (v := v) hTop d bs ha ≤ U)
    (hc : IsCompact (domain v d bs))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let q := openChartMap (nativeMap (D.pointMap hTop)) U
    ∀ adj : mapHomotopyCategory (spaceReadbackInverseImage q) ⊣
      mapHomotopyCategory (spaceReadbackDirectImage q),
      IsIso (adj.counit.app (HomotopyCategory.mk (spaceChartRestriction U F))) →
      IsColimitDiagram (D.spaceRationalWideningTraceReadback hTop U d bs ha F) := by
  dsimp only
  intro adj hε
  apply (D.isColimitDiagram_spaceRationalWideningTraceReadback_iff_directImage
    hTop realize U d bs ha F hU hle).2
  apply spaceDirectImageReadback_of_isIso_counit _ _ adj _ _ hε
  let p := nativeMap (D.pointMap hTop)
  let q := openChartMap p U
  let η := D.rankOneSection realize
  have hg := D.rankOneSection_specializes hTop realize
  have hs := D.point_rankOneSection realize
  have hp := isFullyFaithful_sheafPullback_openChartMap p U hDim η hg hs hU
  have : QuasiSeparatedSpace ↑((Opens.toTopCat (TopCat.of X)).obj U) :=
    U.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace ↑((Opens.toTopCat (TopCat.of X)).obj U) :=
    U.isOpenEmbedding.prespectralSpace
  have : CompactSpace (p '' (U : Set X)) :=
    isCompact_iff_compactSpace.mp (hU.image p.hom.continuous)
  let W := rationalOpen (v := v) hTop d bs ha
  let V := (Opens.map U.inclusion').obj W
  have hc' : IsCompact (V : Set ↑((Opens.toTopCat (TopCat.of X)).obj U)) := by
    apply U.isOpenEmbedding.isInducing.isCompact_preimage' hc
    rw [Opens.set_range_inclusion' U]
    exact hle
  exact isColimitDiagram_spaceDirectImageReadback_pullback q V
    (openChartGeneric p U η hg) (openChartGeneric_specializes p U η hg)
    (openChartMap_generic p U η hg hs) hp hc' _

end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
