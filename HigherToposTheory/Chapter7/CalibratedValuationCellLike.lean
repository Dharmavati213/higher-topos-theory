module

public import HigherToposTheory.Chapter7.CellLikeProperMorphisms
public import HigherToposTheory.Chapter7.CoherentSpaceProperMaps

import HigherToposTheory.Chapter7.IrreducibleSheafShapeComparison
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient

/-!
# Trivial shape of the literal calibrated valuation fibers

For a spectral family of calibrated valuations with its rational-domain topology, realization
of every normalized rank-one seminorm gives a generic point in each literal fiber of the
calibration map. The comparison for HTT 7.3.6.11 gives trivial shape for the actual
`sheavesOfSpace` category of that fiber. Finite covering dimension of the pointwise spectrum
then gives full faithfulness of the chosen inverse image along the calibration map.

This applies the proof of
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
to the calibrated family. The hypotheses on the whole-affinoid realization and on
the covering dimension of its pointwise spectrum remain explicit.
-/

public section

open CategoryTheory TopologicalSpace Topology SSet NNReal
open HigherToposTheory.BoundedSpectrum HigherToposTheory.SpectralValuativeQuotient
open HigherToposTheory.CellLikeFiberVsToposComparison HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

noncomputable section

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
  [TopologicalSpace X] [SpectralSpace X] [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)]
  [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
  (L : GenerizationsChain X)
  (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ x : X,
    (v x).IsEquiv (D.rankOneRepresentative q))

include L realize

/-- Under rank-one realization, each literal point fiber of the calibrated map
has a unique generic point. -/
theorem pointMap_fiber_generic (q : Points i (fun c ↦ (rk c : ℝ)) N) :
    ∃! a : (D.pointMap hTop ⁻¹' {q} : Set X), ∀ b, a ⤳ b := by
  let H := genericExists_of_quasiSober (X := X)
  refine actualFiber_generic H L (D.pointMap hTop) (fun a b h ↦ ?_) q
    (D.point_surjective_of_realization realize q)
  change D.point a = D.point b at h
  apply (D.comparison H L hTop realize).injective
  simpa only [D.comparison_proj H L hTop realize] using h

/-- The actual constant sheaf and global sections adjunction on the literal fiber
has trivial shape. -/
theorem hasTrivialSheafShape_pointMap_fiber (q : Points i (fun c ↦ (rk c : ℝ)) N) :
    HasTrivialSheafShape (ULift.{u + 1} (D.pointMap hTop ⁻¹' {q} : Set X)) := by
  obtain ⟨a, ha, _⟩ := D.pointMap_fiber_generic hTop L realize q
  have : IrreducibleSpace (D.pointMap hTop ⁻¹' {q} : Set X) := irred_of_generic a ha
  have : IrreducibleSpace (ULift.{u + 1} (D.pointMap hTop ⁻¹' {q} : Set X)) :=
    Homeomorph.ulift.irreducibleSpace_iff.2 inferInstance
  exact IrreducibleSpaceShape.hasTrivialSheafShape_of_irreducible

/-- The calibrated valuation map of a spectral family with rank-one realization
and a finite-dimensional pointwise target induces a cell-like morphism. -/
theorem isToposCellLike_pointMap {n : ℕ}
    (hDim : HasCoveringDimLE (Points i (fun c ↦ (rk c : ℝ)) N) n) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (D.pointMap hTop))) :=
  (CellLikeProperMorphisms.isToposCellLike_iff_hasFiberwiseTrivialShape (p := D.pointMap hTop) hDim
    (D.isProperGeometricMorphism_pointMap hTop)).2 (D.hasTrivialSheafShape_pointMap_fiber hTop L realize)

/-- The chosen space-valued inverse image of the calibrated map is fully faithful. -/
theorem isFullyFaithful_sheafPullback_pointMap {n : ℕ}
    (hDim : HasCoveringDimLE (Points i (fun c ↦ (rk c : ℝ)) N) n) :
    SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{u, u + 1} (D.pointMap hTop))) :=
  (D.isToposCellLike_pointMap hTop L realize hDim).2

/-- In this case invertibility of the actual counit detects the essential image
of the calibrated inverse image on sheaves of spaces. -/
theorem isIso_pointMap_counit_iff_mem_essImage {n : ℕ}
    (hDim : HasCoveringDimLE (Points i (fun c ↦ (rk c : ℝ)) N) n)
    (adj : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (D.pointMap hTop))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (D.pointMap hTop)) spaces.{u}))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso (adj.counit.app F) ↔
      (mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (D.pointMap hTop)))).essImage F := by
  let ff := (D.isFullyFaithful_sheafPullback_pointMap hTop L realize hDim).ordinary.some
  let := ff.full
  let := ff.faithful
  exact adj.isIso_counit_app_iff_mem_essImage

end
end HigherToposTheory.CalibratedValuativeQuotient.CalibrationData
