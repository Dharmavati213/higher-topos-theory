module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Order.Disjointed
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Regular

/-!
# Infinitely connective sheaves on the Cantor space, the rationals and the interval

`IsNConnective.isFinal_of_metrizableSpace` needs a bound for the covering dimension of every open
subset. Let `X` be a second countable Hausdorff space with a basis of clopen subsets. Every subspace
of `X` has the same properties, and such a space has covering dimension `0`: an open cover has a
countable refinement by clopen subsets, which can be made disjoint. So the theorem applies to `X`,
for example to the Cantor space `ℕ → Bool` and to the space of rational numbers.

The Cantor space is compact, but the complement of a point is not. So the theorem on the covering
dimension of compact totally disconnected spaces does not give the bound for all open subsets.

In positive dimension we consider the unit interval. It has covering dimension `1`, and the bound
for its open subsets is `HasCoveringDimLE.opens`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.InfinityConnectiveSheaves

/-- A second countable space with a basis of clopen subsets has covering dimension at most `0`. -/
theorem hasCoveringDimLE_zero_of_zeroDimensionalSpace (Y : Type u) [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] : HasCoveringDimLE Y 0 := by
  intro α U hU hcov
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨U, hU, hcov, fun _ ↦ subset_rfl, fun _ _ ↦ Set.eq_empty_of_isEmpty _⟩
  | inr h =>
    have key (y : Y) : ∃ (a : α) (C : Set Y), IsClopen C ∧ y ∈ C ∧ C ⊆ U a := by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hcov.ge (Set.mem_univ y))
      obtain ⟨C, hC, hyC, hCU⟩ := exists_isClopen_mem_of_isOpen (hU a) ha
      exact ⟨a, C, hC, hyC, hCU⟩
    choose a C hC hyC hCU using key
    obtain ⟨s, hs, hsC⟩ :=
      TopologicalSpace.countable_cover_nhds fun y ↦ (hC y).isOpen.mem_nhds (hyC y)
    have hne : s.Nonempty := by
      by_contra hs'
      rw [Set.not_nonempty_iff_eq_empty.1 hs', Set.biUnion_empty] at hsC
      exact Set.empty_ne_univ hsC
    obtain ⟨y, rfl⟩ := hs.exists_eq_range hne
    let D : ℕ → Set Y := disjointed fun n ↦ C (y n)
    have hD (n : ℕ) : IsOpen (D n) := by
      simp only [D, disjointed_apply, Finset.sup_eq_iSup]
      exact (hC _).isOpen.sdiff ((Finset.finite_toSet (Finset.Iio n)).isClosed_biUnion
        fun i _ ↦ (hC (y i)).isClosed)
    refine ⟨fun b ↦ ⋃ (n : ℕ) (_ : a (y n) = b), D n,
      fun b ↦ isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ hD n, ?_, fun b ↦ ?_, fun f hf ↦ ?_⟩
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      have hz : z ∈ ⋃ n, D n := by
        rw [iUnion_disjointed, ← Set.biUnion_range (f := y) (g := C), hsC]
        trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
      exact Set.mem_iUnion.2 ⟨a (y n), Set.mem_iUnion₂.2 ⟨n, rfl, hn⟩⟩
    · refine Set.iUnion₂_subset fun n hn ↦ ?_
      exact ((disjointed_subset _ n).trans (hCU (y n))).trans (hn ▸ subset_rfl)
    · refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hz 0)
      obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hz 1)
      obtain rfl : m = n := by
        by_contra hmn
        exact Set.disjoint_left.1 (disjoint_disjointed _ hmn) hzm hzn
      exact Fin.zero_ne_one (hf (hm.symm.trans hn))

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ZeroDimensionalSpace X]

omit [T2Space X] in
/-- Every open subset of `X` has covering dimension at most `0`. -/
theorem hasCoveringDimLE_zero_opens (U : Opens X) : HasCoveringDimLE U 0 :=
  have : ZeroDimensionalSpace U := .of_isTopologicalBasis
    (by rintro _ ⟨s, hs, rfl⟩; exact IsClopen.preimage hs continuous_subtype_val)
    ((isTopologicalBasis_isClopen (X := X)).induced Subtype.val)
  hasCoveringDimLE_zero_of_zeroDimensionalSpace U

/-- Infinitely connective sheaves on `X` are final. -/
theorem isFinal_of_isNConnective_top
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  hf.isFinal_of_metrizableSpace hasCoveringDimLE_zero_opens ht

/-- Infinitely connective sheaves on the Cantor space are final. -/
example {F t : (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) F :=
  isFinal_of_isNConnective_top ht hf

/-- Infinitely connective sheaves on the space of rational numbers are final. This space is neither
locally compact nor discrete. -/
example {F t : (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) F :=
  isFinal_of_isNConnective_top ht hf

/-- Infinitely connective sheaves on the unit interval are final. -/
example {F t : (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) F :=
  hasCoveringDimLE_one_unitInterval.isFinal_of_isNConnective_top_of_metrizableSpace ht hf

/-- The open interval has covering dimension at most `1`. It is not closed in the unit interval. -/
example : HasCoveringDimLE (Set.Ioo (0 : unitInterval) 1) 1 :=
  have := paracompactSpace_opens_of_metrizableSpace unitInterval ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  hasCoveringDimLE_one_unitInterval.of_isOpen isOpen_Ioo

/-- The open complement of the zero sequence in the Cantor space is not compact. -/
example : ¬ IsCompact ({fun _ ↦ false}ᶜ : Set (ℕ → Bool)) := fun h ↦ by
  have hlim : Filter.Tendsto (fun n k : ℕ ↦ decide (k = n)) Filter.atTop
      (nhds fun _ ↦ false) := by
    refine tendsto_pi_nhds.2 fun k ↦ tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    exact decide_eq_false hn.ne
  obtain ⟨n, hn⟩ := (hlim.eventually_mem
    ((isClosed_compl_iff.1 h.isClosed).mem_nhds rfl)).exists
  exact absurd (congrFun hn n) (by simp)

end HigherToposTheory.Examples.InfinityConnectiveSheaves
