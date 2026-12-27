module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.CalibratedValuationSheafCounit
import HigherToposTheory.Chapter7.GaussPolynomialCompletion
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import all HigherToposTheory.Chapter7.GaussInfinityValuationErratum

/-!
# A moving counit on the bounded Gauss fiber

On the bounded Gauss fiber of the 2-adic Tate disk, the rank-one Gauss point belongs
to the rational open `|T| ≥ 1`, while the bounded origin refinement is excluded.
Both carry the same calibrated seminorm. The space-valued counit for the calibrated
point map is therefore invertible on the whole-fiber subterminal and fails to be
invertible on the subterminal of this rational open.
-/

open CategoryTheory Set Topology TopologicalSpace SSet NNReal
open HigherToposTheory HigherToposTheory.BoundedSpectrum
open HigherToposTheory.CalibratedValuativeQuotient HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.GaussInfinityValuationErratum HigherToposTheory.GaussPolynomialCompletion
open HigherToposTheory.NormalizedRealCoarsening HigherToposTheory.RationalValuationTopology
open scoped Simplicial

namespace HigherToposTheory.CalibratedValuationSheafCounit.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Fiber := BoundedGaussFiber 2

private abbrev valuation (x : Fiber) := fiberValuation 2 x.val

private def calibration :
    CalibrationData valuation (scalar 2) nnNormHom (normControl 2) where
  π := pUnit 2
  small := p_nnNorm_lt_one 2
  u _ := lexUnit
  parameter_value x := fiberValuation_pUnit 2 x.val
  balls_open x := fiberValuation_balls_open 2 x.val
  parameter_nilpotent := scalar_p_nilpotent 2
  Aplus := powerBoundedSubring 2
  base_integral a ha := by
    rw [mem_powerBoundedSubring, norm_C]
    exact_mod_cast ha
  integral_bound x := x.property
  metric_control := dist_eq_norm
  control_one := (mem_powerBoundedSubring 2 1).mp (powerBoundedSubring 2).one_mem
  inverse_bound := by
    change ‖scalar 2 ((pUnit 2)⁻¹ : ℚ_[2])‖ ≤ ‖((pUnit 2)⁻¹ : ℚ_[2])‖
    rw [norm_C]
  parameter_bound := by
    change ‖scalar 2 (pUnit 2 : ℚ_[2])‖ ≤ (‖((pUnit 2)⁻¹ : ℚ_[2])‖ : ℝ)⁻¹
    rw [norm_C, norm_inv, inv_inv]

private theorem rationalTopology_fiber : (inferInstance : TopologicalSpace Fiber) =
    rationalTopology valuation := by
  change (TopologicalSpace.generateFrom (gens (fiberValuation 2))).induced
      (Subtype.val : Fiber → RawGaussFiber 2) = _
  rw [induced_generateFrom_eq]
  apply congrArg TopologicalSpace.generateFrom
  ext U
  constructor
  · rintro ⟨_, ⟨d, bs, had, rfl⟩, rfl⟩
    exact ⟨d, bs, had, rfl⟩
  · rintro ⟨d, bs, had, rfl⟩
    exact ⟨_, ⟨d, bs, had, rfl⟩, rfl⟩

private instance : CompactSpace Fiber := (boundedFiberHomeo 2).symm.compactSpace

private abbrev originPoint : RawGaussFiber 2 :=
  closedPoint 2 (Polynomial.irreducible_X (R := ZMod 2))

private def origin : Fiber :=
  ⟨originPoint, (fiberValuation_powerBounded_iff 2 originPoint).mpr (by
    intro h
    have hh := congrArg RawGaussFiber.toOption h
    change some _ = none at hh
    cases hh)⟩

private def chart : Opens (ULift.{1} Fiber) :=
  ⟨(fun x : ULift.{1} Fiber ↦ x.down.val) ⁻¹'
      domain (fiberValuation 2) (coord 2) [1, coord 2],
    (isOpen_domain (fiberValuation 2) (infChartAdmits 2)).preimage
      (continuous_subtype_val.comp continuous_uliftDown)⟩

private theorem eta_mem_chart : ULift.up (etaBounded 2) ∈ chart := by
  change etaPoint 2 ∈ domain (fiberValuation 2) (coord 2) [1, coord 2]
  rw [infChartDomain_eq_compl_origin]
  intro he
  have hh : (⊥ : Ideal (Polynomial (ZMod 2))) = Ideal.span {Polynomial.X} :=
    congrArg (fun x : RawGaussFiber 2 ↦ (x.toOption.map PrimeSpectrum.asIdeal).getD ⊥) he
  exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hh.symm)

private theorem origin_notMem_chart : ULift.up origin ∉ chart := by
  change originPoint ∉ domain (fiberValuation 2) (coord 2) [1, coord 2]
  rw [infChartDomain_eq_compl_origin]
  simp

private theorem point_eta_eq_origin : calibration.point (etaBounded 2) = calibration.point origin := by
  apply Subtype.ext
  funext f
  exact congrArg (fun t : ℝ≥0 ↦ (t : ℝ))
    ((fiberValuation_calibratedSeminorm 2 (etaPoint 2) f).trans
      (fiberValuation_calibratedSeminorm 2 originPoint f).symm)

private abbrev p := uliftContinuousMap.{0, 1} (calibration.pointMap rationalTopology_fiber)

private def adjunction :
    mapHomotopyCategory (sheafPullback p) ⊣ mapHomotopyCategory (sheafDirectImage p spaces.{0}) :=
  (sheafPullback_isLeftAdjoint p).nonempty_adjunction.some

private theorem gaussCounitMoving :
    IsIso (adjunction.counit.app (HomotopyCategory.mk
      (openSubterminal (⊤ : Opens (ULift.{1} Fiber))))) ∧
    ¬ IsIso (adjunction.counit.app (HomotopyCategory.mk (openSubterminal chart))) := by
  have h := calibration.isIso_pointMap_counit_openSubterminal_iff rationalTopology_fiber adjunction
  exact ⟨(h ⊤).2 (by simp), fun hc ↦ origin_notMem_chart ((h chart).1 hc
    point_eta_eq_origin eta_mem_chart)⟩

end
end HigherToposTheory.CalibratedValuationSheafCounit.Examples
