module

import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples and Negative Controls for HTT Remarks 7.1.1.2, 7.1.1.3, 7.1.5.9, and 7.1.5.10

1. **Positive witness (`7.1.1.2` & `7.1.1.3`)**: `(0, 1) ⊆ ℝ` is open `Fσ` and belongs to
   `paracompactOpenBasis ℝ`, with an explicit unit-interval witness.
2. **Negative control (`7.1.1.2`)**: `[0, 1] ⊆ ℝ` is `Fσ` yet does not belong to
   `paracompactOpenBasis ℝ` (openness is essential).
3. **Positive witness (`7.1.5.9` & `7.1.5.10`)**: `ℝ` is the sequential direct limit of the closed
   intervals `[-n - 1, n + 1]`, which yields a `TopCat` colimit cocone, product stability with
   `Convexity.StdSimplex ℝ (Fin (k + 1))`, explicit continuous retractions `S (n + 1) → S n`,
   and an independent proof of `ParacompactSpace ℝ ∧ T2Space ℝ` via `7.1.5.10`.
4. **Negative control (`7.1.5.9`)**: The monotone closed exhaustion
   `S n := {0} ∪ [1/(n+1), ∞) ∪ (-∞, -1/(n+1)]` covers `ℝ` yet fails `IsSequentialDirectLimit`
   (and its `TopCat` cocone is not a colimit), because `{0}` is open in every `S n` but not in `ℝ`.
5. **Negative control (Michael's theorem / normality vs regularity)**: A 2-point Sierpiński space
   is `NormalSpace` yet not `RegularSpace`, showing why a separation hypothesis (`T1Space` or
   `RegularSpace`) is genuinely required alongside `NormalSpace` in `7.1.5.10`.
-/

open CategoryTheory Set TopologicalSpace
open scoped Topology

namespace HigherToposTheory.Examples.SequentialDirectLimitParacompact

/-! ### 1. Positive witness and negative control for HTT Remarks 7.1.1.2 & 7.1.1.3 -/

example : Set.Ioo (0 : ℝ) 1 ∈ paracompactOpenBasis ℝ :=
  isOpen_mem_paracompactOpenBasis_of_metrizable isOpen_Ioo

example : IsFσ (Set.Ioo (0 : ℝ) 1) :=
  (mem_paracompactOpenBasis_iff_isOpen_and_isFσ.mp
    (isOpen_mem_paracompactOpenBasis_of_pseudoMetric isOpen_Ioo)).2

example : ∃ f : C(ℝ, Set.Icc (0 : ℝ) 1),
    Set.Ioo (0 : ℝ) 1 = Set.ofPred fun x ↦ 0 < (f x : ℝ) :=
  exists_unitInterval_pos_of_isOpen_pseudoMetric isOpen_Ioo

/-- Negative control: `[0, 1]` is `Fσ` (closed) yet not in `paracompactOpenBasis ℝ`. -/
example : IsFσ (Set.Icc (0 : ℝ) 1) ∧ Set.Icc (0 : ℝ) 1 ∉ paracompactOpenBasis ℝ := by
  refine ⟨⟨fun _ ↦ Set.Icc (0 : ℝ) 1, fun _ ↦ isClosed_Icc, (Set.iUnion_const _).symm⟩, fun hMem ↦ ?_⟩
  have hOpen : IsOpen (Set.Icc (0 : ℝ) 1) :=
    (mem_paracompactOpenBasis_iff_isOpen_and_isFσ.mp hMem).1
  obtain ⟨ε, hε, hSub⟩ := Metric.isOpen_iff.mp hOpen 0 ⟨le_rfl, zero_le_one⟩
  have hNeg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hGe : (0 : ℝ) ≤ -(ε / 2) := (hSub hNeg).1
  linarith

/-! ### 2. Positive witness for HTT Remarks 7.1.5.9 & 7.1.5.10 on `ℝ` -/

private def realExhaustion (n : ℕ) : Set ℝ :=
  Set.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)

private theorem realExhaustion_mono : Monotone realExhaustion := by
  intro m n hmn x ⟨hLo, hHi⟩
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact ⟨by linarith, by linarith⟩

private theorem realExhaustion_isDirectLimit : IsSequentialDirectLimit realExhaustion where
  mono := realExhaustion_mono
  iUnion_eq := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · have := neg_abs_le x; linarith
    · have := le_abs_self x; linarith
  isOpen_iff U := by
    constructor
    · intro hUo n
      exact continuous_subtype_val.isOpen_preimage U hUo
    · intro hOpenAll
      rw [Metric.isOpen_iff]
      intro x hxU
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hxIn : x ∈ realExhaustion n :=
        ⟨by have := neg_abs_le x; linarith, by have := le_abs_self x; linarith⟩
      have hSubOpen := hOpenAll n
      rw [isOpen_induced_iff] at hSubOpen
      obtain ⟨V, hVo, hVeq⟩ := hSubOpen
      have hxV : x ∈ V := by
        have : (⟨x, hxIn⟩ : realExhaustion n) ∈ (Subtype.val : realExhaustion n → ℝ) ⁻¹' V := by
          rw [hVeq]; exact hxU
        exact this
      obtain ⟨δ, hδ, hBallV⟩ := Metric.isOpen_iff.mp hVo x hxV
      let ε := min δ (1 / 2 : ℝ)
      have hε : 0 < ε := lt_min hδ (by norm_num)
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      have hyDist : |y - x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hyIn : y ∈ realExhaustion n := by
        have h1 : |y - x| < 1 / 2 := hyDist.trans_le (min_le_right _ _)
        have h2 : |y| ≤ |x| + |y - x| := by
          calc |y| = |x + (y - x)| := by ring_nf
            _ ≤ |x| + |y - x| := abs_add_le _ _
        refine ⟨?_, ?_⟩
        · have := neg_abs_le y; linarith
        · have := le_abs_self y; linarith
      have hyV : y ∈ V := hBallV (Metric.mem_ball.mpr (by
        rw [Real.dist_eq]
        exact hyDist.trans_le (min_le_left _ _)))
      have hyPre : (⟨y, hyIn⟩ : realExhaustion n) ∈ (Subtype.val : realExhaustion n → ℝ) ⁻¹' U := by
        rw [← hVeq]; exact hyV
      exact hyPre

/-- `ℝ` is a colimit in `TopCat` of the intervals `[-n - 1, n + 1]` (via `TopologicalTowerProducts`). -/
example :
    Nonempty (Limits.IsColimit
      (TopologicalTowerProducts.subsetTowerCocone realExhaustion realExhaustion_mono)) :=
  (isSequentialDirectLimit_iff_nonempty_isColimit realExhaustion_mono).1
    realExhaustion_isDirectLimit

/-- `ℝ × Δ^k` is the sequential direct limit of `[-n - 1, n + 1] × Δ^k`. -/
example (k : ℕ) :
    IsSequentialDirectLimit
      (fun n ↦ realExhaustion n ×ˢ (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (k + 1))))) :=
  realExhaustion_isDirectLimit.prod_stdSimplex k

/-- Explicit continuous clamping retractions `S (n + 1) → S n` witnessing `HasSequentialRetractions`
and yielding `ParacompactSpace ℝ ∧ T2Space ℝ` via HTT Remark `7.1.5.10`. -/
noncomputable example : ParacompactSpace ℝ ∧ T2Space ℝ := by
  let R : HasSequentialRetractions realExhaustion realExhaustion_mono :=
    { nbhd := fun _ ↦ Set.univ
      isOpen_nbhd := fun _ ↦ isOpen_univ
      subset_nbhd := fun _ _ ↦ trivial
      retract := fun n ↦
        let clamp (t : ℝ) : ℝ := max (-(n : ℝ) - 1) (min ((n : ℝ) + 1) t)
        have hClampMem (t : ℝ) : clamp t ∈ realExhaustion n := by
          refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
          linarith
        have hClampCont : Continuous clamp :=
          continuous_const.max (continuous_const.min continuous_id)
        ⟨fun z ↦ ⟨clamp z.1.1, hClampMem z.1.1⟩,
          (hClampCont.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
      retract_self := fun n x ↦ by
        ext
        change max (-(n : ℝ) - 1) (min ((n : ℝ) + 1) x.1) = x.1
        rw [min_eq_right x.2.2, max_eq_right x.2.1] }
  have hClosed : ∀ n, IsClosed (realExhaustion n) := fun _ ↦ isClosed_Icc
  have hT2 : ∀ n, T2Space (realExhaustion n) := fun _ ↦ inferInstance
  have hPara : ∀ n, ParacompactSpace (realExhaustion n) := fun n ↦ by
    have : CompactSpace (realExhaustion n) := isCompact_iff_compactSpace.mp isCompact_Icc
    infer_instance
  exact paracompactSpace_and_t2Space_of_sequential_retract_filtration
    realExhaustion_isDirectLimit hClosed hT2 hPara R

/-! ### 3. Negative control for HTT Remark 7.1.5.9 (failure of direct-limit topology) -/

private noncomputable def puncturedZeroExhaustion (n : ℕ) : Set ℝ :=
  {0} ∪ Set.Ici ((1 : ℝ) / (n + 1 : ℝ)) ∪ Set.Iic (-((1 : ℝ) / (n + 1 : ℝ)))

private theorem puncturedZeroExhaustion_mono : Monotone puncturedZeroExhaustion := by
  intro m n hmn x hx
  have hInv : (1 : ℝ) / (n + 1 : ℝ) ≤ (1 : ℝ) / (m + 1 : ℝ) := by
    have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hle : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm hle
  rcases hx with (h0 | hPos) | hNeg
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr (hInv.trans hPos))
  · exact Or.inr (hNeg.trans (neg_le_neg hInv))

/-- Negative control: `puncturedZeroExhaustion` is a monotone sequence of closed subsets covering
`ℝ`, yet it fails `IsSequentialDirectLimit` and its `TopCat` cocone is not a colimit. -/
example :
    (⋃ n, puncturedZeroExhaustion n) = Set.univ ∧
    ¬ IsSequentialDirectLimit puncturedZeroExhaustion ∧
    IsEmpty (Limits.IsColimit
      (TopologicalTowerProducts.subsetTowerCocone puncturedZeroExhaustion
        puncturedZeroExhaustion_mono)) := by
  have hCov : (⋃ n, puncturedZeroExhaustion n) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    rcases lt_trichotomy x 0 with hxNeg | rfl | hxPos
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hxNeg)
      exact Set.mem_iUnion.mpr ⟨n, Or.inr (show x ≤ -((1 : ℝ) / (n + 1 : ℝ)) by linarith)⟩
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hxPos
      exact Set.mem_iUnion.mpr ⟨n, Or.inl (Or.inr hn.le)⟩
  have hNotDL : ¬ IsSequentialDirectLimit puncturedZeroExhaustion := by
    intro hDL
    have hZeroOpen : IsOpen ({0} : Set ℝ) := by
      rw [hDL.isOpen_iff]
      intro n
      have hEq : (Subtype.val : puncturedZeroExhaustion n → ℝ) ⁻¹' {0} =
          (Subtype.val : puncturedZeroExhaustion n → ℝ) ⁻¹'
            Set.Ioo (-((1 : ℝ) / (n + 1 : ℝ))) ((1 : ℝ) / (n + 1 : ℝ)) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
        constructor
        · rintro rfl
          have hPos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℝ) := by positivity
          exact ⟨neg_lt_zero.mpr hPos, hPos⟩
        · rintro ⟨hLo, hHi⟩
          rcases hx with (h0 | hPos) | hNeg
          · exact h0
          · exact absurd hHi (not_lt.mpr hPos)
          · exact absurd hLo (not_lt.mpr hNeg)
      rw [hEq]
      exact isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨ε, hε, hSub⟩ := Metric.isOpen_iff.mp hZeroOpen 0 rfl
    have hMem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hEq0 : ε / 2 = 0 := hSub hMem
    linarith
  refine ⟨hCov, hNotDL, ⟨fun hColim ↦ hNotDL
    ((isSequentialDirectLimit_iff_nonempty_isColimit puncturedZeroExhaustion_mono).2 ⟨hColim⟩)⟩⟩

/-! ### 4. Negative control for separation in Michael's theorem / HTT Remark 7.1.5.10 -/

private structure TwoPtSierp where
  val : Bool

private instance : TopologicalSpace TwoPtSierp where
  IsOpen s := ∀ a b : TwoPtSierp, a ∈ s → a.val = false → b.val = true → b ∈ s
  isOpen_univ _ _ _ _ _ := trivial
  isOpen_inter s t hs ht a b hab ha hb := ⟨hs a b hab.1 ha hb, ht a b hab.2 ha hb⟩
  isOpen_sUnion S hS a b h ha hb := by
    rcases h with ⟨t, htS, hat⟩
    exact ⟨t, htS, hS t htS a b hat ha hb⟩

/-- Negative control: `TwoPtSierp` is `NormalSpace` (vacuously, since every nonempty closed set
contains `⟨false⟩`) yet not `RegularSpace`, showing why `NormalSpace` alone does not suffice for
`RegularSpace` in Michael's theorem or `paracompactSpace_of_sequential_retract_filtration`. -/
example : NormalSpace TwoPtSierp ∧ ¬ RegularSpace TwoPtSierp := by
  have hFalseInClosed (K : Set TwoPtSierp) (hK : IsClosed K) (hNE : K.Nonempty) :
      (⟨false⟩ : TwoPtSierp) ∈ K := by
    by_contra hNot
    have hOpen : IsOpen Kᶜ := hK.isOpen_compl
    have hTNot : (⟨true⟩ : TwoPtSierp) ∈ Kᶜ := hOpen ⟨false⟩ ⟨true⟩ hNot rfl rfl
    obtain ⟨⟨b⟩, hbK⟩ := hNE
    cases b
    · exact hNot hbK
    · exact hTNot hbK
  have hNorm : NormalSpace TwoPtSierp := by
    refine ⟨fun A B hA hB hDisj ↦ ?_⟩
    by_cases hAE : A = ∅
    · subst hAE
      exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _,
        Set.empty_disjoint _⟩
    · by_cases hBE : B = ∅
      · subst hBE
        exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl,
          Set.disjoint_empty _⟩
      · have hFA := hFalseInClosed A hA (Set.nonempty_iff_ne_empty.mpr hAE)
        have hFB := hFalseInClosed B hB (Set.nonempty_iff_ne_empty.mpr hBE)
        exact (Set.disjoint_left.mp hDisj hFA hFB).elim
  have hNotReg : ¬ RegularSpace TwoPtSierp := by
    intro hReg
    have hClosedF : IsClosed ({(⟨false⟩ : TwoPtSierp)} : Set TwoPtSierp) := by
      rw [← isOpen_compl_iff]
      intro a b ha haF hbT
      cases a with
      | mk val =>
        cases val
        · exact (ha rfl).elim
        · cases haF
    have hOpenT : IsOpen ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := by
      intro a b ha haF hbT
      cases a with
      | mk val =>
        cases val
        · cases ha
        · cases haF
    have hNhds : ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) ∈ 𝓝ˢ ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := by
      rw [nhdsSet_singleton]
      exact hOpenT.mem_nhds rfl
    obtain ⟨O, hOo, hTO, hClSub⟩ := isCompact_singleton.exists_isOpen_closure_subset hNhds
    have hFalseCl : (⟨false⟩ : TwoPtSierp) ∈ closure O := by
      rw [mem_closure_iff]
      intro V hVo hFV
      exact ⟨⟨true⟩, hVo ⟨false⟩ ⟨true⟩ hFV rfl rfl, hTO rfl⟩
    have hEq : (⟨false⟩ : TwoPtSierp) = ⟨true⟩ := hClSub hFalseCl
    cases hEq
  exact ⟨hNorm, hNotReg⟩

end HigherToposTheory.Examples.SequentialDirectLimitParacompact
