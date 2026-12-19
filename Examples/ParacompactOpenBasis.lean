module

import HigherToposTheory.Chapter7.ParacompactOpenBasis
import Mathlib.Topology.Order

/-! Concrete witnesses for the open Fσ basis of HTT Proposition 7.1.1.1. -/

open Filter HigherToposTheory Set TopologicalSpace
open scoped Topology

private noncomputable def positiveRayFunction : C(ℝ, Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _⟩

private theorem positiveRayFunction_locus :
    Ioi (0 : ℝ) = {x | 0 < (positiveRayFunction x : ℝ)} := by
  ext x
  change 0 < x ↔ 0 < max 0 (min x 1)
  simp [lt_max_iff, lt_min_iff, zero_lt_one]

-- This proper open in the non-discrete space ℝ is witnessed by an explicit function.
example : Ioi (0 : ℝ) ∈ paracompactOpenBasis ℝ :=
  mem_paracompactOpenBasis_iff_exists_pos.mpr ⟨positiveRayFunction, positiveRayFunction_locus⟩

private theorem false_mem_closed_of_true_mem {s : Set Prop} (hs : IsClosed s) (h : True ∈ s) :
    False ∈ s := by
  by_contra hFalse
  have hcompl : sᶜ ∈ 𝓝 False := hs.isOpen_compl.mem_nhds hFalse
  rw [nhds_false, mem_top_iff_forall] at hcompl
  exact (hcompl True) h

-- The two-point Sierpiński space satisfies the cover-refinement axiom by finiteness,
-- but no open Fσ neighborhood of its open point is contained in its singleton.
example : ParacompactSpace Prop ∧ ¬ IsTopologicalBasis (paracompactOpenBasis Prop) := by
  refine ⟨inferInstance, ?_⟩
  intro hb
  obtain ⟨U, hU, hTrue, hsub⟩ :=
    hb.exists_subset_of_mem_open (mem_singleton True) isOpen_singleton_true
  obtain ⟨_, K, hK, hEq⟩ := hU
  have hTrue' : True ∈ ⋃ n, K n := hEq ▸ hTrue
  obtain ⟨n, hn⟩ := mem_iUnion.mp hTrue'
  have hFalse' : False ∈ ⋃ n, K n :=
    mem_iUnion.mpr ⟨n, false_mem_closed_of_true_mem (hK n) hn⟩
  exact false_ne_true (hsub (hEq.symm ▸ hFalse'))
