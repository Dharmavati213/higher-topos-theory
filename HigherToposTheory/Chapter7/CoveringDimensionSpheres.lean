module

public import HigherToposTheory.Chapter7.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UnitInterval

/-!
# Covering dimension from extension of maps to spheres (toward HTT 7.2.3.7)

Part of **HTT Corollary 7.2.3.7** (April 9, 2017,
[PDF p. 758](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758), printed p. 740): the
implication (3) ⇒ (1), in the stronger form that uses only the sphere of dimension `n`.

- `HasSphereExtensionProperty X n`: every continuous map from a closed subset of `X` to the unit
  sphere `Sⁿ` of `EuclideanSpace ℝ (Fin (n + 1))` extends to a continuous map on `X`.
- `exists_shrink_iInter_eq_empty_of_hasSphereExtensionProperty`: in a normal space with this
  property, any `n + 2` members of a finite open cover can be shrunk, keeping a cover, so that
  their common intersection becomes empty.
- `HasSphereExtensionProperty.hasFiniteCoveringDimLE`: for a normal space, the extension property
  for `Sⁿ` implies the finite-cover form of covering dimension `≤ n`.
- `HasSphereExtensionProperty.hasCoveringDimLE`: for a paracompact normal space (in particular a
  paracompact Hausdorff space), it implies covering dimension `≤ n` (Definition 7.2.3.1).
- `not_hasFiniteCoveringDimLE_zero`: a preconnected `T₁` space with two points does not have
  covering dimension `≤ 0`, even for finite covers.
- `hasCoveringDimLE_one_unitInterval` and `coveringDim_unitInterval`: the unit interval has
  covering dimension exactly `1`. The upper bound is proved directly: by a Lebesgue number, every
  open cover is refined by balls of radius `1 / N` around the points `k / N`, of order `≤ 2`.

The proof of the shrinking step: shrink the cover `U` to `W` with `closure (W i) ⊆ U i`, and pick
Urysohn functions `f j` (for the chosen indices `e j`) equal to `1` on `closure (W (e j))` and `0`
off `U (e j)`. On the closed set `C` outside the other members `W i`, the vector of differences
`f j - f (last)` does not vanish where some `f j` is zero; normalized, it is a map to `Sⁿ` on that
closed set `D`. An extension `g : X → Sⁿ` gives coordinates `Y j` (with `Y (last) = 0`), and the
sets `G j` where `Y j` is not minimal have empty common intersection. Replacing `U (e j)` by
`U (e j) ∩ G j` keeps a cover: a point of `C` lies in some `G j`, and in `U (e j)` because either
it lies in every `U (e j)` or it lies in `D`, where `g` compares the coordinates as the `f j` do.
-/

public section

open Set Topology

universe u v

namespace HigherToposTheory

noncomputable section

/-- A space `X` has the *extension property for the `n`-sphere* if every continuous map from a
closed subset `A ⊆ X` to the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))` is the restriction
of a continuous map defined on all of `X` (HTT Corollary `7.2.3.7`, condition (3) for `m = n`). -/
@[expose]
def HasSphereExtensionProperty (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ A : Set X, IsClosed A →
    ∀ f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Continuous f →
      ∃ g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Continuous g ∧ ∀ a : A, g a = f a

/-- **Shrinking step for HTT Corollary 7.2.3.7.** Let `X` be a normal space with the extension
property for `Sⁿ`, and `U` a finite open cover of `X`. For `n + 2` distinct indices `e j`, there is
an open cover `V` with `V i ⊆ U i` such that `V (e 0) ∩ ⋯ ∩ V (e (n + 1))` is empty. -/
theorem exists_shrink_iInter_eq_empty_of_hasSphereExtensionProperty {X : Type u}
    [TopologicalSpace X] [NormalSpace X] {n : ℕ} (hX : HasSphereExtensionProperty X n)
    {ι : Type v} [Finite ι] {U : ι → Set X} (hUo : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ)
    (e : Fin (n + 2) → ι) (he : Function.Injective e) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ ⋃ i, V i = univ ∧ (∀ i, V i ⊆ U i) ∧
      ⋂ j, V (e j) = ∅ := by
  classical
  obtain ⟨W, hW, hWo, hWU⟩ := exists_iUnion_eq_closure_subset hUo (fun _ ↦ Set.toFinite _) hU
  have hUry : ∀ j : Fin (n + 2), ∃ f : C(X, ℝ), EqOn f 0 (U (e j))ᶜ ∧
      EqOn f 1 (closure (W (e j))) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun j ↦
    exists_continuous_zero_one_of_isClosed (hUo _).isClosed_compl isClosed_closure
      (disjoint_compl_left_iff_subset.mpr (hWU _))
  choose f hf0 hf1 hf01 using hUry
  -- The closed set outside the members not indexed by `e`, and its part where some `f j` vanishes.
  let C : Set X := ⋂ i ∈ (range e)ᶜ, (W i)ᶜ
  let D : Set X := C ∩ ⋃ j, {x | f j x = 0}
  have hC : IsClosed C := isClosed_biInter fun i _ ↦ (hWo i).isClosed_compl
  have hD : IsClosed D :=
    hC.inter (isClosed_iUnion_of_finite fun j ↦ isClosed_eq (f j).continuous continuous_const)
  have hCone : ∀ x ∈ C, ∃ j, f j x = 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hW ▸ mem_univ x : x ∈ ⋃ i, W i)
    by_cases hie : i ∈ range e
    · obtain ⟨j, rfl⟩ := hie
      exact ⟨j, hf1 j (subset_closure hi)⟩
    · exact (mem_iInter₂.1 hx i hie hi).elim
  let z : X → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦
    WithLp.toLp 2 fun i ↦ f i.castSucc x - f (Fin.last (n + 1)) x
  have hzc : Continuous z :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (f i.castSucc).continuous.sub (f _).continuous)
  have hz : ∀ x ∈ D, z x ≠ 0 := by
    rintro x ⟨hxC, hx0⟩ hzx
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx0
    obtain ⟨j₁, hj₁⟩ := hCone x hxC
    have hEq : ∀ j, f j x = f (Fin.last (n + 1)) x := by
      intro j
      induction j using Fin.lastCases with
      | last => rfl
      | cast i =>
        have := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w i) hzx
        simp only [z, PiLp.zero_apply] at this
        linarith
    have h0 : f j₀ x = 0 := hj₀
    rw [hEq] at h0 hj₁
    rw [h0] at hj₁
    exact zero_ne_one hj₁
  let h : D → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x ↦
    ⟨‖z x‖⁻¹ • z x, by
      rw [mem_sphere_iff_norm, sub_zero]
      exact norm_smul_inv_norm (𝕜 := ℝ) (hz x x.2)⟩
  have hh : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    have hzD : Continuous fun x : D ↦ z x := hzc.comp continuous_subtype_val
    exact ((continuous_norm.comp hzD).inv₀ fun x ↦ norm_ne_zero_iff.2 (hz x x.2)).smul hzD
  obtain ⟨g, hg, hgh⟩ := hX D hD h hh
  -- Coordinates of `g` indexed by `Fin (n + 2)`, the last one being `0`.
  let Y : Fin (n + 2) → X → ℝ := fun j x ↦
    if hj : j = Fin.last (n + 1) then 0
    else (g x : EuclideanSpace ℝ (Fin (n + 1))) (j.castPred hj)
  have hYc : ∀ j, Continuous (Y j) := by
    intro j
    by_cases hj : j = Fin.last (n + 1)
    · simp only [Y, hj, ↓reduceDIte]
      exact continuous_const
    · simp only [Y, hj, ↓reduceDIte]
      exact (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp hg)
  have hYD : ∀ x (hx : x ∈ D) j, Y j x = ‖z x‖⁻¹ * (f j x - f (Fin.last (n + 1)) x) := by
    intro x hx j
    have hgx : g x = h ⟨x, hx⟩ := hgh ⟨x, hx⟩
    by_cases hj : j = Fin.last (n + 1)
    · subst hj
      simp only [Y, ↓reduceDIte, sub_self, mul_zero]
    · simp only [Y, hj, ↓reduceDIte, hgx, h, z, PiLp.smul_apply, smul_eq_mul,
        Fin.castSucc_castPred]
  have hYne : ∀ x, ∃ j k, Y k x < Y j x := by
    intro x
    by_contra hcon
    push Not at hcon
    have hall : ∀ i : Fin (n + 1), (g x : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
      intro i
      have h1 := hcon i.castSucc (Fin.last (n + 1))
      have h2 := hcon (Fin.last (n + 1)) i.castSucc
      simp only [Y, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc] at h1 h2
      linarith
    have hg0 : (g x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      ext i
      simpa using hall i
    have hnorm := (g x).2
    rw [hg0, mem_sphere_iff_norm, sub_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let G : Fin (n + 2) → Set X := fun j ↦ ⋃ k, {x | Y k x < Y j x}
  have hGo : ∀ j, IsOpen (G j) := fun j ↦
    isOpen_iUnion fun k ↦ isOpen_lt (hYc k) (hYc j)
  let V : ι → Set X := fun i ↦ U i ∩ ⋂ j ∈ {j | e j = i}, G j
  refine ⟨V, fun i ↦ (hUo i).inter ((Set.toFinite _).isOpen_biInter fun j _ ↦ hGo j), ?_,
    fun i ↦ inter_subset_left, ?_⟩
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    by_cases hxC : x ∈ C
    · obtain ⟨j, k, hjk⟩ := hYne x
      refine ⟨e j, ?_, mem_iInter₂.2 fun j' hj' ↦ ?_⟩
      · by_contra hxU
        have hfj : f j x = 0 := hf0 j hxU
        have hxD : x ∈ D := ⟨hxC, mem_iUnion.2 ⟨j, hfj⟩⟩
        rw [hYD x hxD, hYD x hxD] at hjk
        have hpos : 0 < ‖z x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hz x hxD))
        have hlt : f k x < f j x := by nlinarith
        linarith [(hf01 k x).1]
      · rw [he hj']
        exact mem_iUnion.2 ⟨k, hjk⟩
    · simp only [C, mem_iInter₂, mem_compl_iff, not_forall, not_not] at hxC
      obtain ⟨i, hi, hxi⟩ := hxC
      refine ⟨i, hWU i (subset_closure hxi), mem_iInter₂.2 fun j hj ↦ (hi ⟨j, hj⟩).elim⟩
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j ↦ Y j x
    have hxG : x ∈ G j₀ := mem_iInter₂.1 (mem_iInter.1 hx j₀).2 j₀ rfl
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxG
    exact (lt_irrefl _ ((hj₀ k).trans_lt hk))

/-- **HTT Corollary 7.2.3.7, (3) ⇒ (1), finite covers.** A normal space with the extension
property for `Sⁿ` satisfies the finite-cover form of covering dimension `≤ n`. -/
theorem HasSphereExtensionProperty.hasFiniteCoveringDimLE {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {n : ℕ} (hX : HasSphereExtensionProperty X n) :
    HasFiniteCoveringDimLE X n := by
  classical
  intro m U hUo hU
  suffices hs : ∀ s : Finset (Fin (n + 2) → Fin m), ∃ V : Fin m → Set X, (∀ i, IsOpen (V i)) ∧
      ⋃ i, V i = univ ∧ (∀ i, V i ⊆ U i) ∧
        ∀ e ∈ s, Function.Injective e → ⋂ j, V (e j) = ∅ by
    obtain ⟨V, hVo, hV, hVU, hVe⟩ := hs Finset.univ
    exact ⟨V, hVo, hV, hVU, fun e he ↦ hVe e (Finset.mem_univ e) he⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U, hUo, hU, fun _ ↦ subset_rfl, by simp⟩
  | insert e s _ ih =>
    obtain ⟨V, hVo, hV, hVU, hVe⟩ := ih
    by_cases hinj : Function.Injective e
    · obtain ⟨V', hV'o, hV', hV'V, hV'e⟩ :=
        exists_shrink_iInter_eq_empty_of_hasSphereExtensionProperty hX hVo hV e hinj
      refine ⟨V', hV'o, hV', fun i ↦ (hV'V i).trans (hVU i), fun e' he' hinj' ↦ ?_⟩
      rcases Finset.mem_insert.1 he' with rfl | he'
      · exact hV'e
      · exact subset_empty_iff.1
          ((iInter_mono fun j ↦ hV'V (e' j)).trans (hVe e' he' hinj').le)
    · refine ⟨V, hVo, hV, hVU, fun e' he' hinj' ↦ ?_⟩
      rcases Finset.mem_insert.1 he' with rfl | he'
      · exact (hinj hinj').elim
      · exact hVe e' he' hinj'

/-- **HTT Corollary 7.2.3.7, (3) ⇒ (1).** A paracompact normal space (in particular a paracompact
Hausdorff space) with the extension property for `Sⁿ` has covering dimension `≤ n`. -/
theorem HasSphereExtensionProperty.hasCoveringDimLE {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ} (hX : HasSphereExtensionProperty X n) :
    HasCoveringDimLE X n :=
  hasCoveringDimLE_iff_hasFiniteCoveringDimLE.2 hX.hasFiniteCoveringDimLE

/-! ### The unit interval -/

/-- A preconnected `T₁` space with two distinct points does not have covering dimension `≤ 0`:
the cover by the complements of the two points has no disjoint open refinement. -/
theorem not_hasFiniteCoveringDimLE_zero (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [T1Space X] [Nontrivial X] : ¬ HasFiniteCoveringDimLE X 0 := by
  intro hX
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let U : Fin 2 → Set X := ![{y}ᶜ, {x}ᶜ]
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact isOpen_compl_singleton
    · exact isOpen_compl_singleton
  have hU : ⋃ i, U i = univ := by
    refine eq_univ_of_forall fun w ↦ mem_iUnion.2 ?_
    by_cases hw : w = y
    · refine ⟨1, ?_⟩
      subst hw
      simpa [U] using hxy.symm
    · exact ⟨0, by simpa [U] using hw⟩
  obtain ⟨V, hVo, hV, hVU, hVord⟩ := hX 2 U hUo hU
  have hcov : ∀ w, w ∈ V 0 ∨ w ∈ V 1 := fun w ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV ▸ mem_univ w : w ∈ ⋃ i, V i)
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hx : x ∈ V 0 := (hcov x).resolve_right fun h ↦ by simpa [U] using hVU 1 h
  have hy : y ∈ V 1 := (hcov y).resolve_left fun h ↦ by simpa [U] using hVU 0 h
  obtain ⟨w, -, hw0, hw1⟩ := isPreconnected_univ (V 0) (V 1) (hVo 0) (hVo 1)
    (fun w _ ↦ hcov w) ⟨x, mem_univ x, hx⟩ ⟨y, mem_univ y, hy⟩
  have hw : w ∈ ⋂ i : Fin (0 + 2), V (id i) := mem_iInter.2 fun i ↦ by
    fin_cases i
    · exact hw0
    · exact hw1
  rw [hVord id Function.injective_id] at hw
  exact hw

/-- The unit interval has covering dimension `≤ 1`. -/
theorem hasCoveringDimLE_one_unitInterval : HasCoveringDimLE unitInterval 1 := by
  rw [hasCoveringDimLE_iff_exists_refinement]
  intro α U hUo hU
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hUo (hU ▸ subset_rfl)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let pt : Fin (N + 2) → unitInterval := fun k ↦
    ⟨(k : ℝ) / (N + 1), div_nonneg (Nat.cast_nonneg _) hN0.le, by
      rw [div_le_one hN0]
      exact_mod_cast Nat.lt_succ_iff.1 k.2⟩
  let O : Fin (N + 2) → Set unitInterval := fun k ↦ Metric.ball (pt k) (1 / (N + 1))
  choose π hπ using fun k ↦ hball (pt k) (mem_univ _)
  -- Membership in `O k` means `|x (N + 1) - k| < 1`.
  have hmem : ∀ (x : unitInterval) (k : Fin (N + 2)),
      x ∈ O k ↔ |(x : ℝ) * (N + 1) - k| < 1 := by
    intro x k
    simp only [O, pt, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [← mul_lt_mul_iff_of_pos_right hN0, ← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0,
      one_div, inv_mul_cancel₀ hN0.ne', sub_mul, div_mul_cancel₀ _ hN0.ne']
  refine ⟨Fin (N + 2), O, π, fun k ↦ Metric.isOpen_ball, ?_, fun k ↦ ?_, ?_⟩
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    have hx0 : 0 ≤ (x : ℝ) * (N + 1) := mul_nonneg x.2.1 hN0.le
    have hfl : ⌊(x : ℝ) * (N + 1)⌋₊ < N + 2 := by
      have : (x : ℝ) * (N + 1) ≤ N + 1 := by nlinarith [x.2.2]
      have h' : (⌊(x : ℝ) * (N + 1)⌋₊ : ℝ) ≤ N + 1 := (Nat.floor_le hx0).trans this
      have h'' : ⌊(x : ℝ) * (N + 1)⌋₊ ≤ N + 1 := by exact_mod_cast h'
      omega
    refine ⟨⟨_, hfl⟩, (hmem x _).2 ?_⟩
    rw [abs_lt]
    constructor
    · linarith [Nat.floor_le hx0]
    · linarith [Nat.lt_floor_add_one ((x : ℝ) * (N + 1))]
  · exact (Metric.ball_subset_ball hN.le).trans (hπ k)
  · rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hf hx
    have h := fun i ↦ abs_lt.1 ((hmem x (f i)).1 (hx i))
    have hlt : ∀ i j, ((f i : ℕ) : ℝ) < f j + 2 := fun i j ↦ by
      linarith [(h i).1, (h i).2, (h j).1, (h j).2]
    have hlt' : ∀ i j, (f i : ℕ) < f j + 2 := fun i j ↦ by exact_mod_cast hlt i j
    have hne : ∀ i j, i ≠ j → (f i : ℕ) ≠ f j := fun i j hij h ↦ hij (hf (Fin.ext h))
    have h01 := hne 0 1 (by decide)
    have h02 := hne 0 2 (by decide)
    have h12 := hne 1 2 (by decide)
    have := hlt' 0 1
    have := hlt' 1 0
    have := hlt' 0 2
    have := hlt' 2 0
    have := hlt' 1 2
    have := hlt' 2 1
    omega

/-- If `X` has covering dimension `≤ n + 1` but not `≤ n`, then its covering dimension is
`n + 1`. -/
theorem coveringDim_eq_of_hasCoveringDimLE {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hle : HasCoveringDimLE X (n + 1)) (hnot : ¬ HasCoveringDimLE X n) :
    coveringDim X = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  refine le_antisymm ((coveringDim_le_nat_iff X (n + 1)).2 hle) (le_sInf ?_)
  rintro d (⟨rfl, hE⟩ | ⟨m, rfl, hm⟩)
  · exact (hnot fun α U _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty,
      by ext x; exact (hE.false x).elim, fun _ ↦ empty_subset _,
      fun _ _ ↦ by ext x; exact (hE.false x).elim⟩).elim
  · have hnm : n < m := by
      by_contra hmn
      exact hnot (hm.mono (not_lt.1 hmn))
    exact WithBot.coe_le_coe.2 (Nat.cast_le.2 hnm)

/-- The unit interval has covering dimension exactly `1`. -/
theorem coveringDim_unitInterval : coveringDim unitInterval = ((1 : ℕ∞) : WithBot ℕ∞) := by
  have : Nontrivial unitInterval := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact coveringDim_eq_of_hasCoveringDimLE (n := 0) hasCoveringDimLE_one_unitInterval
    fun h ↦ not_hasFiniteCoveringDimLE_zero unitInterval h.toFinite

end

end HigherToposTheory
