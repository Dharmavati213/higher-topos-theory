module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# The open Fσ basis of a paracompact Hausdorff space

[HTT Proposition 7.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708)
(April 9, 2017, printed pp. 690–692) describes a basis of paracompact open
subspaces for the comparison with spaces over the base in §7.1.2. We state
the ambient Hausdorff assumption explicitly because Mathlib's
`ParacompactSpace` only asserts the open-cover refinement property.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X]

/-- The open sets which are countable unions of closed sets. -/
@[expose] def paracompactOpenBasis (X : Type u) [TopologicalSpace X] : Set (Set X) :=
  {U | IsOpen U ∧ ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧ U = ⋃ n, K n}

/-- An exhaustion by closed sets, each contained in the interior of its successor. -/
@[expose] def HasClosedExhaustion (U : Set X) : Prop :=
  ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
    U = ⋃ n, K n

private theorem closedExhaustion_positiveLocus (f : C(X, Icc (0 : ℝ) 1)) :
    HasClosedExhaustion {x | 0 < (f x : ℝ)} := by
  let level (n : ℕ) : ℝ := 1 / (n + 1)
  let K (n : ℕ) := {x : X | level n ≤ (f x : ℝ)}
  have hf : Continuous (fun x ↦ (f x : ℝ)) := continuous_subtype_val.comp f.continuous
  refine ⟨K, fun n ↦ isClosed_le continuous_const hf, fun n ↦ ?_, ?_⟩
  · have hlevel : level (n + 1) < level n := by
      apply one_div_lt_one_div_of_lt
      · positivity
      · push_cast
        linarith
    have hlt : K n ⊆ {x | level (n + 1) < (f x : ℝ)} := fun _ hx ↦ hlevel.trans_le hx
    apply hlt.trans (interior_maximal ?_ (isOpen_lt continuous_const hf))
    intro x hx
    change level (n + 1) ≤ (f x : ℝ)
    exact le_of_lt hx
  · ext x
    simp only [mem_ofPred_eq, mem_iUnion, K]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact (show 0 < level n by dsimp [level]; positivity).trans_le hn

private theorem mem_paracompactOpenBasis_of_closedExhaustion {U : Set X}
    (hU : HasClosedExhaustion U) : U ∈ paracompactOpenBasis X := by
  obtain ⟨K, hClosed, hNested, hUnion⟩ := hU
  refine ⟨?_, K, hClosed, hUnion⟩
  rw [hUnion, show (⋃ n, K n) = ⋃ n, interior (K n) from
    (iUnion_subset fun n ↦ (hNested n).trans (subset_iUnion (fun k ↦ interior (K k)) (n + 1))).antisymm
      (iUnion_mono fun _ ↦ interior_subset)]
  exact isOpen_iUnion fun _ ↦ isOpen_interior

private theorem exists_unitInterval_positiveLocus [NormalSpace X] {U : Set X}
    (hU : U ∈ paracompactOpenBasis X) :
    ∃ f : C(X, Icc (0 : ℝ) 1), U = {x | 0 < (f x : ℝ)} := by
  obtain ⟨hOpen, K, hClosed, hUnion⟩ := hU
  have hsub (n : ℕ) : K n ⊆ U := hUnion ▸ subset_iUnion K n
  choose f hzero hone hrange using fun n ↦
    exists_continuous_zero_one_of_isClosed hOpen.isClosed_compl (hClosed n)
      (disjoint_compl_left_iff_subset.mpr (hsub n))
  let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  let g (x : X) : ℝ := ∑' n, w n * f n x
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hnonneg (x : X) (n : ℕ) : 0 ≤ w n * f n x :=
    mul_nonneg (hw n).le (hrange n x).1
  have hle (x : X) (n : ℕ) : w n * f n x ≤ w n :=
    mul_le_of_le_one_right (hw n).le (hrange n x).2
  have hs (x : X) : Summable (fun n ↦ w n * f n x) :=
    Summable.of_nonneg_of_le (hnonneg x) (hle x) (summable_geometric_two' 1)
  have hg : Continuous g := by
    apply continuous_tsum (fun n ↦ continuous_const.mul (f n).continuous)
      (summable_geometric_two' 1)
    intro n x
    change ‖w n * f n x‖ ≤ w n
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg x n)] using hle x n
  have hg_range (x : X) : g x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨tsum_nonneg (hnonneg x), ?_⟩
    calc
      g x ≤ ∑' n, w n := (hs x).tsum_le_tsum (hle x) (summable_geometric_two' 1)
      _ = 1 := tsum_geometric_two' 1
  refine ⟨⟨fun x ↦ ⟨g x, hg_range x⟩, hg.subtype_mk hg_range⟩, ?_⟩
  ext x
  change x ∈ U ↔ 0 < g x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hUnion ▸ hx)
    have hterm : w n * f n x = w n := by
      rw [show f n x = 1 from hone n hn, mul_one]
    exact (hw n).trans_le (hterm ▸ (hs x).le_tsum n (fun j _ ↦ hnonneg x j))
  · intro hx
    by_contra hxU
    have hterm (n : ℕ) : w n * f n x = 0 := by
      rw [show f n x = 0 from hzero n hxU, mul_zero]
    have hz : g x = 0 := by simp [g, hterm]
    exact hx.ne' hz

/-- The open Fσ sets are precisely the positive loci of continuous unit-interval functions. -/
theorem mem_paracompactOpenBasis_iff_exists_pos [NormalSpace X] {U : Set X} :
    U ∈ paracompactOpenBasis X ↔ ∃ f : C(X, Icc (0 : ℝ) 1), U = {x | 0 < (f x : ℝ)} := by
  refine ⟨exists_unitInterval_positiveLocus, ?_⟩
  rintro ⟨f, rfl⟩
  exact mem_paracompactOpenBasis_of_closedExhaustion (closedExhaustion_positiveLocus f)

/-- The open Fσ sets are precisely the sets admitting nested closed exhaustions. -/
theorem mem_paracompactOpenBasis_iff_closedExhaustion [NormalSpace X] {U : Set X} :
    U ∈ paracompactOpenBasis X ↔ HasClosedExhaustion U := by
  refine ⟨?_, mem_paracompactOpenBasis_of_closedExhaustion⟩
  intro hU
  obtain ⟨f, rfl⟩ := exists_unitInterval_positiveLocus hU
  exact closedExhaustion_positiveLocus f

/-- The open Fσ sets form a topological basis in a paracompact Hausdorff space. -/
theorem isTopologicalBasis_paracompactOpenBasis [T2Space X] [ParacompactSpace X] :
    IsTopologicalBasis (paracompactOpenBasis X) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_
  intro x U hx hU
  obtain ⟨f, hzero, hone, hrange⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl (isClosed_singleton (x := x))
      (disjoint_compl_left_iff_subset.mpr (singleton_subset_iff.mpr hx))
  let g : C(X, Icc (0 : ℝ) 1) := ⟨fun y ↦ ⟨f y, hrange y⟩, f.continuous.subtype_mk hrange⟩
  refine ⟨_, mem_paracompactOpenBasis_iff_exists_pos.mpr ⟨g, rfl⟩, ?_, ?_⟩
  · change 0 < f x
    rw [show f x = 1 from hone rfl]
    exact zero_lt_one
  · intro y hy
    change 0 < f y at hy
    by_contra hn
    exact hy.ne' (hzero hn)

/-- The whole space belongs to the open Fσ basis. -/
theorem univ_mem_paracompactOpenBasis : univ ∈ paracompactOpenBasis X :=
  ⟨isOpen_univ, fun _ ↦ univ, fun _ ↦ isClosed_univ,
    (iUnion_eq_univ_iff.mpr fun x ↦ ⟨0, mem_univ x⟩).symm⟩

/-- The empty set belongs to the open Fσ basis. -/
theorem empty_mem_paracompactOpenBasis : ∅ ∈ paracompactOpenBasis X :=
  ⟨isOpen_empty, fun _ ↦ ∅, fun _ ↦ isClosed_empty, by simp⟩

/-- The open Fσ basis is closed under binary intersections. -/
theorem inter_mem_paracompactOpenBasis {U V : Set X}
    (hU : U ∈ paracompactOpenBasis X) (hV : V ∈ paracompactOpenBasis X) :
    U ∩ V ∈ paracompactOpenBasis X := by
  obtain ⟨hUo, K, hK, rfl⟩ := hU
  obtain ⟨hVo, L, hL, rfl⟩ := hV
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨hUo.inter hVo, fun n ↦ K (e n).1 ∩ L (e n).2,
    fun n ↦ (hK _).inter (hL _), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, j, hj⟩
    obtain ⟨n, hn⟩ := e.surjective (i, j)
    exact ⟨n, hn ▸ ⟨hi, hj⟩⟩
  · rintro ⟨n, hK, hL⟩
    exact ⟨⟨_, hK⟩, _, hL⟩

/-- The open Fσ basis is closed under finite intersections, including the nullary one. -/
theorem biInter_finset_mem_paracompactOpenBasis {ι : Type*} (s : Finset ι) (U : ι → Set X)
    (hU : ∀ i ∈ s, U i ∈ paracompactOpenBasis X) :
    (⋂ i ∈ s, U i) ∈ paracompactOpenBasis X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (univ_mem_paracompactOpenBasis (X := X))
  | @insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact inter_mem_paracompactOpenBasis (hU i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hU j (Finset.mem_insert_of_mem hj))

private theorem locallyFinite_layeredRefinement {Y : Type*} [TopologicalSpace Y]
    {ι κ : Type*} {A : ι → Set Y} {B : ι → κ → Set Y}
    (hA : LocallyFinite A) (hB : ∀ i, LocallyFinite (B i))
    (hsub : ∀ i j, B i j ⊆ A i) : LocallyFinite (fun p : ι × κ ↦ B p.1 p.2) := by
  classical
  intro x
  obtain ⟨V, hV, hFinV⟩ := hA x
  choose W hW hFinW using fun i ↦ hB i x
  let F := {i | (A i ∩ V).Nonempty}
  refine ⟨V ∩ ⋂ i ∈ F, W i, inter_mem hV ((biInter_mem hFinV).2 fun i _ ↦ hW i), ?_⟩
  refine (hFinV.biUnion fun i _ ↦ (hFinW i).image (fun j ↦ (i, j))).subset ?_
  rintro ⟨i, j⟩ ⟨y, hy, hyV, hyW⟩
  have hi : i ∈ F := ⟨y, hsub i j hy, hyV⟩
  exact mem_iUnion₂.2 ⟨i, hi, j, ⟨y, hy, mem_iInter₂.mp hyW i hi⟩, rfl⟩

/-- In a paracompact space, a subspace admitting a nested closed exhaustion is paracompact. -/
theorem paracompactSpace_of_closedExhaustion [ParacompactSpace X] {U : Set X}
    (hU : HasClosedExhaustion U) : ParacompactSpace U := by
  classical
  have hOpen : IsOpen U := (mem_paracompactOpenBasis_of_closedExhaustion hU).1
  obtain ⟨K, hClosed, hNested, hUnion⟩ := hU
  have hMonotone : Monotone K :=
    monotone_nat_of_le_succ fun n ↦ (hNested n).trans interior_subset
  let previous : ℕ → Set X
    | 0 => ∅
    | n + 1 => K n
  -- The first closed set containing a point determines an open layer containing it.
  -- A neighborhood inside an exhaustion set misses all sufficiently late layers.
  let layer (n : ℕ) : Set U := Subtype.val ⁻¹' (interior (K (n + 1)) \ previous n)
  have hLayerOpen (n : ℕ) : IsOpen (layer n) :=
    (isOpen_interior.sdiff (by cases n; exacts [isClosed_empty, hClosed _])).preimage
      continuous_subtype_val
  have hLayerCover (x : U) : ∃ n, x ∈ layer n := by
    have hx : ∃ n, (x : X) ∈ K n := mem_iUnion.mp (hUnion ▸ x.property)
    refine ⟨Nat.find hx, hNested _ (Nat.find_spec hx), ?_⟩
    generalize hn : Nat.find hx = n
    cases n with
    | zero => exact notMem_empty _
    | succ n => exact Nat.find_min hx (by rw [hn]; exact Nat.lt_succ_self n)
  have hLayerFinite : LocallyFinite layer := by
    intro x
    have hx : (x : X) ∈ ⋃ n, K n := by rw [← hUnion]; exact x.property
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    refine ⟨Subtype.val ⁻¹' interior (K (m + 1)),
      (isOpen_interior.preimage continuous_subtype_val).mem_nhds (hNested m hm),
      (finite_Iic (m + 1)).subset ?_⟩
    rintro n ⟨y, hy, hyM⟩
    by_contra hn
    have hgt : m + 1 < n := lt_of_not_ge hn
    cases n with
    | zero => exact (Nat.not_lt_zero _ hgt)
    | succ n =>
      exact hy.2 (hMonotone (Nat.lt_succ_iff.mp hgt) (interior_subset hyM))
  refine ⟨fun ι S hS hCover ↦ ?_⟩
  let openCover (i : ι) : Set X := Subtype.val '' S i
  have hOpenCover (i : ι) : IsOpen (openCover i) := hOpen.isOpenMap_subtype_val _ (hS i)
  have hOpenUnion : U ⊆ ⋃ i, openCover i := by
    intro x hx
    have hx' : (⟨x, hx⟩ : U) ∈ ⋃ i, S i := by rw [hCover]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩
  -- Refine on each closed exhaustion set and restrict the refinement to its layer.
  choose V hVo hVCover hVFinite hVSub using fun n ↦
    precise_refinement_set (hClosed (n + 1)) openCover hOpenCover
      ((hUnion ▸ subset_iUnion K (n + 1) : K (n + 1) ⊆ U).trans hOpenUnion)
  let B (n : ℕ) (i : ι) : Set U := layer n ∩ Subtype.val ⁻¹' V n i
  refine ⟨ℕ × ι, fun p ↦ B p.1 p.2, fun ⟨n, i⟩ ↦
    (hLayerOpen n).inter ((hVo n i).preimage continuous_subtype_val), ?_, ?_, ?_⟩
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := hLayerCover x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVCover n (interior_subset hn.1))
    exact ⟨(n, i), hn, hi⟩
  · refine locallyFinite_layeredRefinement hLayerFinite ?_ (fun _ _ ↦ inter_subset_left)
    intro n
    exact ((hVFinite n).preimage_continuous continuous_subtype_val).subset
      fun _ ↦ inter_subset_right
  · intro ⟨n, i⟩
    refine ⟨i, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := hVSub n i hx.2
    exact (Subtype.ext hyx) ▸ hy

/-- The subspace of every open Fσ set in a paracompact Hausdorff space is paracompact. -/
theorem paracompactSpace_of_mem_paracompactOpenBasis [T2Space X] [ParacompactSpace X]
    {U : Set X} (hU : U ∈ paracompactOpenBasis X) : ParacompactSpace U :=
  paracompactSpace_of_closedExhaustion (mem_paracompactOpenBasis_iff_closedExhaustion.mp hU)

end HigherToposTheory
