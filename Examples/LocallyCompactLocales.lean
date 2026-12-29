module

import HigherToposTheory.Chapter7.LocallyCompactLocales
import Mathlib.Topology.Instances.Rat

/-!
# Examples for Non-Hausdorff Local Compactness, Compact-Open Law, and Locale Products (HTT 7.3.1.7–7.3.1.11)

1. **Positive witnesses**:
   - `Bool` (discrete, prespectral, Hausdorff): locally compact via both
     `isLocallyCompactHTT_of_prespectralSpace` and `isLocallyCompactHTT_of_isTopologicalBasis_compactOpen`,
     with explicit currying equivalence (`compactOpenCurryEquiv`), binary frame coproduct
     (`isColimit_opensProdCofan`), binary locale product (`isLimit_opensProdFan`), and locale
     pullback (`isPullback_opensProd_locale Bool ℚ`, showing the second factor `Y = ℚ` needs no
     local compactness).
   - `SierpinskiSpace.{0}` (non-Hausdorff, locally compact): proves `¬ T2Space SierpinskiSpace.{0}`
     alongside `IsLocallyCompactHTT SierpinskiSpace.{0}`, continuous evaluation into `ℚ`, and
     `isPullback_opensProd_locale SierpinskiSpace.{0} ℚ`.
2. **Negative control 1 (`ℚ` for HTT 7.3.1.7, 7.3.1.8, 7.3.1.10)**:
   - `ℚ` is Hausdorff (`T2Space ℚ`), yet `¬ IsLocallyCompactHTT ℚ` and
     `¬ WeaklyLocallyCompactSpace ℚ`.
   - Consequently, evaluation `C(ℚ, SierpinskiSpace.{0}) × ℚ → SierpinskiSpace.{0}` is **not**
     continuous (directly witnessing the sharpness of HTT Remark `7.3.1.10`).
3. **Negative control 2 (non-Hausdorff compact space for HTT Example 7.3.1.8)**:
   - `NonHausdorffCompactRat := Option ℚ` with open sets `Set.univ` and `some '' U` (`U` open in
     `ℚ`) is **compact** (hence `WeaklyLocallyCompactSpace`), yet `¬ IsLocallyCompactHTT`!
     This proves the Hausdorff hypothesis `[T2Space X]` in HTT Example `7.3.1.8` is essential.
-/

open CategoryTheory Limits Set TopologicalSpace Topology
open HigherToposTheory

namespace LocallyCompactLocalesExamples

noncomputable section

/-! ### 1. Positive Witnesses: `Bool` and Non-Hausdorff `SierpinskiSpace.{0}` -/

private theorem bool_isLocallyCompactHTT : IsLocallyCompactHTT Bool :=
  isLocallyCompactHTT_of_prespectralSpace Bool

private theorem bool_isLocallyCompactHTT_via_basis : IsLocallyCompactHTT Bool :=
  isLocallyCompactHTT_of_isTopologicalBasis_compactOpen
    (isTopologicalBasis_singletons Bool) (by rintro _ ⟨b, rfl⟩; exact isCompact_singleton)

private theorem sierpinski_not_t2 : ¬ T2Space SierpinskiSpace.{0} := by
  intro hT2
  have hne : SierpinskiSpace.closedPoint ≠ (SierpinskiSpace.openPoint : SierpinskiSpace.{0}) := by
    intro h
    have := congrArg (fun p : SierpinskiSpace.{0} ↦ p.val.down) h
    cases this
  obtain ⟨U, V, hUo, hVo, hClosedU, hOpenV, hDisj⟩ := hT2.t2 hne
  rcases (isOpen_sierpinski_iff U).1 hUo with rfl | rfl | rfl
  · exact hClosedU
  · exact hne (mem_singleton_iff.1 hClosedU)
  · exact Set.disjoint_left.1 hDisj (mem_univ SierpinskiSpace.openPoint) hOpenV

private theorem sierpinski_isLocallyCompactHTT : IsLocallyCompactHTT SierpinskiSpace.{0} := by
  have : Finite SierpinskiSpace.{0} :=
    Finite.of_equiv (ULift.{0} Bool)
      ⟨fun b ↦ ⟨b⟩, fun p ↦ p.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  intro U hUo x hxU
  exact ⟨U, (Set.toFinite U).isCompact, Subset.rfl, U, hUo, hxU, Subset.rfl⟩

/-- Positive witness combining `7.3.1.7`–`7.3.1.11` on `Bool` and non-Hausdorff `SierpinskiSpace`,
including the locale pullback square `X × ℚ` where `Y = ℚ` is NOT locally compact. -/
example :
    IsLocallyCompactHTT Bool ∧
      IsLocallyCompactHTT SierpinskiSpace.{0} ∧
      ¬ T2Space SierpinskiSpace.{0} ∧
      Continuous (fun p : C(SierpinskiSpace.{0}, ℚ) × SierpinskiSpace.{0} ↦ p.1 p.2) ∧
      IsPullback
        (topToLocale.map (TopCat.ofHom (ContinuousMap.fst : C(SierpinskiSpace.{0} × ℚ, SierpinskiSpace.{0}))))
        (topToLocale.map (TopCat.ofHom (ContinuousMap.snd : C(SierpinskiSpace.{0} × ℚ, ℚ))))
        (topToLocale.map (TopCat.ofHom (ContinuousMap.const SierpinskiSpace.{0} PUnit.unit)))
        (topToLocale.map (TopCat.ofHom (ContinuousMap.const ℚ PUnit.unit))) := by
  refine ⟨bool_isLocallyCompactHTT, sierpinski_isLocallyCompactHTT, sierpinski_not_t2, ?_, ?_⟩
  · exact (isLocallyCompactHTT_iff_continuous_eval SierpinskiSpace.{0}).1
      sierpinski_isLocallyCompactHTT ℚ
  · exact isPullback_opensProd_locale SierpinskiSpace.{0} ℚ sierpinski_isLocallyCompactHTT

/-- Instantiates `isLocallyCompactHTT_of_isTopologicalBasis_compactOpen`, `compactOpenCurryEquiv`,
`isColimit_opensProdCofan`, `isLimit_opensProdFan`, and `isPullback_opensProd_locale` on `Bool`
and `ℚ`. -/
example :
    IsLocallyCompactHTT Bool ∧
      Function.Bijective (ContinuousMap.curry : C(ℚ × Bool, SierpinskiSpace.{0}) →
        C(ℚ, C(Bool, SierpinskiSpace.{0}))) ∧
      Nonempty (IsColimit (opensProdCofan Bool ℚ)) ∧
      Nonempty (IsLimit (opensProdFan Bool ℚ)) ∧
      IsPullback
        (topToLocale.map (TopCat.ofHom (ContinuousMap.fst : C(Bool × ℚ, Bool))))
        (topToLocale.map (TopCat.ofHom (ContinuousMap.snd : C(Bool × ℚ, ℚ))))
        (topToLocale.map (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)))
        (topToLocale.map (TopCat.ofHom (ContinuousMap.const ℚ PUnit.unit))) :=
  ⟨bool_isLocallyCompactHTT_via_basis,
    (compactOpenCurryEquiv bool_isLocallyCompactHTT).bijective,
    ⟨isColimit_opensProdCofan Bool ℚ bool_isLocallyCompactHTT⟩,
    ⟨isLimit_opensProdFan Bool ℚ bool_isLocallyCompactHTT⟩,
    isPullback_opensProd_locale Bool ℚ bool_isLocallyCompactHTT⟩

/-! ### 2. Negative Control 1: `ℚ` is Hausdorff Yet Not Locally Compact -/

private theorem dvd_two_of_dvd_sq {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  obtain ⟨k, hk⟩ := h
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, by omega⟩
  · exfalso
    have h1 : (2 * t + 1) ^ 2 = 2 * (2 * t * t + 2 * t) + 1 := by ring
    omega

private theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have hRat : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have hr' : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by
      simpa [Rat.num_div_den] using hr
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hr'
    exact hr'
  have hInt : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hRat
  have hNat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have := congrArg Int.natAbs hInt
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hEvenA : 2 ∣ r.num.natAbs := dvd_two_of_dvd_sq ⟨r.den ^ 2, hNat⟩
  obtain ⟨c, hc⟩ := hEvenA
  have hNatB : r.den ^ 2 = 2 * c ^ 2 := by
    have h4 : 4 * c ^ 2 = 2 * r.den ^ 2 := by
      calc 4 * c ^ 2 = (2 * c) ^ 2 := by ring
        _ = r.num.natAbs ^ 2 := by rw [← hc]
        _ = 2 * r.den ^ 2 := hNat
    omega
  have hEvenB : 2 ∣ r.den := dvd_two_of_dvd_sq ⟨c ^ 2, hNatB⟩
  have hGcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨c, hc⟩ hEvenB
  rw [r.reduced] at hGcd
  omega

private theorem rat_not_isLocallyCompactHTT : ¬ IsLocallyCompactHTT ℚ := by
  intro hLC
  obtain ⟨K, hKc, _, V, hVo, h0V, hVK⟩ := hLC Set.univ isOpen_univ (0 : ℚ) trivial
  obtain ⟨a, b, ⟨ha0, h0b⟩, hIooV⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hVo.mem_nhds h0V)
  obtain ⟨N, hNb⟩ := exists_nat_gt (2 / b)
  have hNpos : (0 : ℚ) < N := lt_trans (div_pos (by norm_num) h0b) hNb
  have h2N : (2 : ℚ) / N < b := (div_lt_iff₀ hNpos).2 <| by
    have := (div_lt_iff₀ h0b).1 hNb
    linarith
  let U : ℕ → Set ℚ := fun m ↦
    {q : ℚ | ((N : ℚ) * q) ^ 2 < 2 - 1 / ((m : ℚ) + 1) ∨
      2 + 1 / ((m : ℚ) + 1) < ((N : ℚ) * q) ^ 2}
  have hUo : ∀ m, IsOpen (U m) := fun m ↦ by
    have hCont : Continuous (fun q : ℚ ↦ ((N : ℚ) * q) ^ 2) :=
      (continuous_const.mul continuous_id).pow 2
    exact (isOpen_Iio.preimage hCont).union (isOpen_Ioi.preimage hCont)
  have hCov : K ⊆ ⋃ m : ℕ, U m := by
    intro q _
    have hne : ((N : ℚ) * q) ^ 2 ≠ 2 := rat_sq_ne_two ((N : ℚ) * q)
    have hPos : (0 : ℚ) < |((N : ℚ) * q) ^ 2 - 2| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hPos
    refine mem_iUnion.2 ⟨m, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      rw [abs_of_neg (sub_neg.2 hlt)] at hm
      linarith
    · right
      rw [abs_of_pos (sub_pos.2 hgt)] at hm
      linarith
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo hCov
  let M : ℕ := t.sup id
  let k : ℕ := 4 * (M + 1) + 1
  let d : ℕ := Nat.sqrt (2 * k ^ 2)
  have hkpos : 0 < k := by positivity
  have hd_ge_k : k ≤ d := Nat.le_sqrt.2 (by nlinarith)
  have hd_lt_2k : d < 2 * k := by
    have hsq : d ^ 2 ≤ 2 * k ^ 2 := Nat.sqrt_le' (2 * k ^ 2)
    nlinarith
  let q : ℚ := (d : ℚ) / ((N : ℚ) * (k : ℚ))
  have hkQ : (0 : ℚ) < k := Nat.cast_pos.2 hkpos
  have hNq : (N : ℚ) * q = (d : ℚ) / (k : ℚ) := by
    dsimp only [q]
    field_simp [hNpos.ne', hkQ.ne']
  have hqK : q ∈ K := by
    refine hVK (hIooV ⟨?_, ?_⟩)
    · have hqPos : (0 : ℚ) < q := by
        dsimp only [q]
        have hdPos : (0 : ℚ) < d := Nat.cast_pos.2 (lt_of_lt_of_le hkpos hd_ge_k)
        exact div_pos hdPos (mul_pos hNpos hkQ)
      exact lt_trans ha0 hqPos
    · have hqLe : q ≤ 2 / (N : ℚ) := by
        have hdk : (d : ℚ) / (k : ℚ) ≤ 2 := (div_le_iff₀ hkQ).2 (by exact_mod_cast hd_lt_2k.le)
        rw [← hNq] at hdk
        exact (le_div_iff₀' hNpos).2 hdk
      exact lt_of_le_of_lt hqLe h2N
  obtain ⟨m, hmt, hqm⟩ := mem_iUnion₂.1 (ht hqK)
  have hmM : m ≤ M := Finset.le_sup (f := id) hmt
  have hInv : 1 / ((M : ℚ) + 1) ≤ 1 / ((m : ℚ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right hmM 1
  have hsq_le : (d : ℚ) ^ 2 ≤ 2 * (k : ℚ) ^ 2 := by
    exact_mod_cast Nat.sqrt_le' (2 * k ^ 2)
  have hsq_gt : 2 * (k : ℚ) ^ 2 < ((d : ℚ) + 1) ^ 2 := by
    have hNatGt : 2 * k ^ 2 < (d + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (2 * k ^ 2)
      nlinarith
    exact_mod_cast hNatGt
  have h4k : 4 / (k : ℚ) < 1 / ((M : ℚ) + 1) := by
    have hkDef : (k : ℚ) = 4 * ((M : ℚ) + 1) + 1 := by
      dsimp only [k]
      push_cast
      ring
    rw [div_lt_div_iff₀ hkQ (by positivity)]
    linarith
  have hd_bound : 2 * (d : ℚ) + 1 ≤ 4 * (k : ℚ) := by
    have : 2 * d + 1 ≤ 4 * k := by omega
    exact_mod_cast this
  have hLower : 2 - 4 / (k : ℚ) < ((d : ℚ) / (k : ℚ)) ^ 2 := by
    rw [div_pow]
    have hDiff : 2 * (k : ℚ) ^ 2 - (d : ℚ) ^ 2 < 4 * (k : ℚ) := by nlinarith
    have hDiv : (2 * (k : ℚ) ^ 2 - (d : ℚ) ^ 2) / (k : ℚ) ^ 2 < 4 / (k : ℚ) := by
      rw [div_lt_div_iff₀ (pow_pos hkQ 2) hkQ]
      nlinarith
    have hSplit : (2 * (k : ℚ) ^ 2 - (d : ℚ) ^ 2) / (k : ℚ) ^ 2 =
        2 - (d : ℚ) ^ 2 / (k : ℚ) ^ 2 := by
      field_simp [hkQ.ne']
    linarith
  have hUpper : ((d : ℚ) / (k : ℚ)) ^ 2 ≤ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hkQ 2)]
    exact hsq_le
  simp only [U, mem_ofPred_eq] at hqm
  rw [hNq] at hqm
  rcases hqm with hlt | hgt
  · linarith
  · have hPosInv : (0 : ℚ) < 1 / ((m : ℚ) + 1) := by positivity
    linarith

/-- Negative control for **HTT 7.3.1.7, 7.3.1.8, and 7.3.1.10**: `ℚ` is Hausdorff, not locally
compact, not weakly locally compact, and evaluation `C(ℚ, SierpinskiSpace.{0}) × ℚ → SierpinskiSpace.{0}`
is NOT continuous (and currying fails to be bijective). -/
example :
    T2Space ℚ ∧
      ¬ IsLocallyCompactHTT ℚ ∧
      ¬ WeaklyLocallyCompactSpace ℚ ∧
      ¬ Continuous (fun p : C(ℚ, SierpinskiSpace.{0}) × ℚ ↦ p.1 p.2) ∧
      ¬ (∀ (Z Y : Type) [TopologicalSpace Z] [TopologicalSpace Y],
          Function.Bijective (ContinuousMap.curry : C(Z × ℚ, Y) → C(Z, C(ℚ, Y)))) := by
  refine ⟨inferInstance, rat_not_isLocallyCompactHTT, ?_, ?_, ?_⟩
  · intro hWLC
    exact rat_not_isLocallyCompactHTT
      ((isLocallyCompactHTT_iff_weaklyLocallyCompactSpace_of_t2 ℚ).2 hWLC)
  · intro hEv
    exact rat_not_isLocallyCompactHTT (isLocallyCompactHTT_of_continuous_eval_sierpinski ℚ hEv)
  · intro hRep
    exact rat_not_isLocallyCompactHTT
      ((isLocallyCompactHTT_iff_compactOpen_represents ℚ).2 hRep)

/-! ### 3. Negative Control 2: Hausdorff Is Essential in HTT Example 7.3.1.8 -/

/-- `Option ℚ` equipped with the non-Hausdorff topology where open sets are `Set.univ` and open
subsets of `ℚ` embedded via `Option.some` (so `Set.univ` is the unique open neighborhood of
`none`). -/
private structure NonHausdorffCompactRat where
  val : Option ℚ

private instance : TopologicalSpace NonHausdorffCompactRat where
  IsOpen U :=
    U = Set.univ ∨
      (⟨none⟩ ∉ U ∧ IsOpen {q : ℚ | (⟨some q⟩ : NonHausdorffCompactRat) ∈ U})
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨hUn, hUo⟩
    · simpa only [univ_inter] using hV
    · rcases hV with rfl | ⟨hVn, hVo⟩
      · simpa only [inter_univ] using Or.inr ⟨hUn, hUo⟩
      · exact Or.inr ⟨fun h ↦ hUn h.1, hUo.inter hVo⟩
  isOpen_sUnion S hS := by
    by_cases hUniv : Set.univ ∈ S
    · left
      exact eq_univ_of_subset (subset_sUnion_of_mem hUniv) rfl
    · right
      have hEach : ∀ U ∈ S,
          ⟨none⟩ ∉ U ∧ IsOpen {q : ℚ | (⟨some q⟩ : NonHausdorffCompactRat) ∈ U} := by
        intro U hUS
        rcases hS U hUS with rfl | h
        · exact (hUniv hUS).elim
        · exact h
      refine ⟨?_, ?_⟩
      · rintro ⟨U, hUS, hMem⟩
        exact (hEach U hUS).1 hMem
      · have hEq : {q : ℚ | (⟨some q⟩ : NonHausdorffCompactRat) ∈ ⋃₀ S} =
            ⋃ U ∈ S, {q : ℚ | (⟨some q⟩ : NonHausdorffCompactRat) ∈ U} := by
          ext q
          simp
        rw [hEq]
        exact isOpen_biUnion fun U hUS ↦ (hEach U hUS).2

private instance : CompactSpace NonHausdorffCompactRat where
  isCompact_univ := by
    refine isCompact_iff_finite_subcover.2 fun c hc hCov ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCov (mem_univ (⟨none⟩ : NonHausdorffCompactRat)))
    rcases hc i with hEq | ⟨hNone, _⟩
    · refine ⟨{i}, fun x _ ↦ ?_⟩
      simp [hEq]
    · exact (hNone hi).elim

private theorem nonHausdorffCompactRat_not_isLocallyCompactHTT :
    ¬ IsLocallyCompactHTT NonHausdorffCompactRat := by
  intro hLC
  let U : Set NonHausdorffCompactRat := {p | p ≠ ⟨none⟩}
  have hUo : IsOpen U := Or.inr ⟨fun h ↦ h rfl, by
    convert isOpen_univ using 1
    ext q
    simp [U]⟩
  obtain ⟨K, hKc, hKU, V, hVo, h0V, hVK⟩ := hLC U hUo ⟨some 0⟩ (by simp [U])
  have hNoneNotV : ⟨none⟩ ∉ V := fun h ↦ hKU (hVK h) rfl
  rcases hVo with rfl | ⟨_, hVq⟩
  · exact hNoneNotV (mem_univ _)
  · -- Show `ℚ` admits a compact neighborhood of `0` via `K`, contradicting `rat_not_isLocallyCompactHTT`.
    let Kq : Set ℚ := {q : ℚ | (⟨some q⟩ : NonHausdorffCompactRat) ∈ K}
    have hKqc : IsCompact Kq := by
      refine isCompact_iff_finite_subcover.2 fun c hc hKcov ↦ ?_
      let c' : _ → Set NonHausdorffCompactRat := fun i ↦
        {p | ∃ q ∈ c i, p = ⟨some q⟩}
      have hc' : ∀ i, IsOpen (c' i) := fun i ↦
        Or.inr ⟨(by rintro ⟨q, _, h⟩; cases h), by
          convert hc i using 1
          ext q
          simp [c']⟩
      have hCov' : K ⊆ ⋃ i, c' i := by
        intro ⟨x⟩ hx
        cases x with
        | none => exact (hKU hx rfl).elim
        | some q =>
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hKcov hx)
          exact mem_iUnion.2 ⟨i, q, hi, rfl⟩
      obtain ⟨t, ht⟩ := hKc.elim_finite_subcover c' hc' hCov'
      refine ⟨t, fun q hq ↦ ?_⟩
      obtain ⟨i, hit, ⟨q', hq'c, hEq⟩⟩ := mem_iUnion₂.1 (ht hq)
      have hqq : q = q' := by
        have := congrArg NonHausdorffCompactRat.val hEq
        simpa using this
      exact mem_iUnion₂.2 ⟨i, hit, hqq ▸ hq'c⟩
    have hWLC : WeaklyLocallyCompactSpace ℚ := by
      refine ⟨fun x ↦ ?_⟩
      -- Translate the compact neighborhood `Kq` of `0` to `x`.
      refine ⟨(fun q : ℚ ↦ q + x) '' Kq, hKqc.image (continuous_id.add continuous_const), ?_⟩
      refine mem_nhds_iff.2 ⟨(fun q : ℚ ↦ q + x) ''
          {q : ℚ | (⟨some q⟩ : NonHausdorffCompactRat) ∈ V},
        image_mono (fun q hq ↦ hVK hq), ?_, ⟨0, h0V, zero_add x⟩⟩
      exact (Homeomorph.addRight x).isOpenMap _ hVq
    exact rat_not_isLocallyCompactHTT
      ((isLocallyCompactHTT_iff_weaklyLocallyCompactSpace_of_t2 ℚ).2 hWLC)

/-- Negative control for **HTT Example 7.3.1.8**: `NonHausdorffCompactRat` is compact (hence
`WeaklyLocallyCompactSpace`), yet NOT locally compact in the sense of HTT Definition `7.3.1.7`.
Therefore the Hausdorff hypothesis `[T2Space X]` in Example `7.3.1.8` cannot be dropped. -/
example :
    CompactSpace NonHausdorffCompactRat ∧
      WeaklyLocallyCompactSpace NonHausdorffCompactRat ∧
      ¬ IsLocallyCompactHTT NonHausdorffCompactRat :=
  ⟨inferInstance, inferInstance, nonHausdorffCompactRat_not_isLocallyCompactHTT⟩

end

end LocallyCompactLocalesExamples
