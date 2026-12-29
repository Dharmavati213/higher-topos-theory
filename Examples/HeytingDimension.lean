module

import HigherToposTheory.Chapter7.HeytingDimension

/-!
# Examples and Negative Controls for HTT §7.2.4 (Heyting Spaces and Heyting Dimension)

Exercises the public API of `HigherToposTheory.Chapter7.HeytingDimension` on concrete positive
witnesses and negative controls:

- **Positive witnesses**:
  1. `Empty`: Heyting dimension and Krull dimension both equal `⊥`.
  2. `Bool` (discrete): compact totally disconnected Hausdorff space, Heyting space of Heyting and
     Krull dimension `0`, paracompact with finite disjoint clopen refinements (Remark `7.2.4.4`),
     and sober recovery `Bool ≃ₜ HeytingSpectrum (CompactOpens Bool)` (Remark `7.2.4.1`).
  3. `SierpinskiTwo`: Heyting dimension and Krull dimension both equal `1`.
  4. `ChainThree` (`Fin 3` with upper-set Alexandrov topology): Noetherian Heyting space whose
     Krull dimension and Heyting dimension both equal `2` (Proposition `7.2.4.7`).
- **Negative controls**:
  1. **Necessity of `T0Space` in Remark `7.2.4.4`**: the 2-point indiscrete space `IndiscreteTwo`
     is a Heyting space with Heyting dimension `≤ 0`, yet is neither `T0Space` nor `T2Space`.
  2. **Failure of locally closed finite union (Remark `7.2.4.6`)**: `SierpinskiTwo` has Heyting
     dimension `1` (not `≤ 0`), yet is the union of an open point and a closed point each of
     Heyting dimension `0`.
  3. **Non-Heyting space**: `ℕ` with the discrete topology is not compact, hence not a Heyting
     space.
-/

open TopologicalSpace Topology HigherToposTheory

namespace HigherToposTheory.Examples.HeytingDimension

noncomputable section

/-! ### Positive witness 1: Empty space (`heytingDim = krullDim = ⊥`) -/

example : IsHeytingSpace Empty :=
  IsHeytingSpace.of_noetherianSpace Empty

example : krullDim Empty = ⊥ :=
  le_bot_iff.mp ((krullDim_le_bot_iff Empty).2 inferInstance)

example : heytingDim Empty = (⊥ : WithBot Ordinal.{0}) := by
  rw [heytingDim_eq_krullDim Empty]
  exact congrArg _ (le_bot_iff.mp ((krullDim_le_bot_iff Empty).2 inferInstance))

/-! ### Positive witness 2: Discrete `Bool` (Remarks `7.2.4.1`, `7.2.4.4`, Proposition `7.2.4.7`) -/

example : IsHeytingSpace Bool ∧ T0Space Bool ∧
    HasHeytingDimLE Bool ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) :=
  (isHeytingSpace_t0_dimZero_iff_compact_t2_totallyDisconnected Bool).2
    ⟨inferInstance, inferInstance, inferInstance⟩

example : heytingDim Bool = (((0 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) := by
  apply le_antisymm
  · rw [heytingDim_le_iff]
    exact (hasHeytingDimLE_zero_iff_t2Space Bool).2 inferInstance
  · by_contra hNot
    have hLt : heytingDim Bool < (((0 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) :=
      lt_of_not_ge hNot
    have hLeBot : heytingDim Bool ≤ (⊥ : WithBot Ordinal.{0}) := by
      cases hEq : heytingDim Bool with
      | top => rw [hEq] at hLt; exact (not_top_lt hLt).elim
      | coe α =>
        rw [hEq] at hLt
        cases α with
        | bot => exact le_rfl
        | coe β =>
          exact (not_lt.mpr zero_le (WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hLt))).elim
    have hEmpty : IsEmpty Bool := (hasHeytingDimLE_bot_iff Bool).1 ((heytingDim_le_iff Bool ⊥).1 hLeBot)
    exact hEmpty.false true

example : krullDim Bool = ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  have hEq := heytingDim_eq_krullDim Bool
  have hHeyt : heytingDim Bool = (((0 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) := by
    apply le_antisymm
    · rw [heytingDim_le_iff]
      exact (hasHeytingDimLE_zero_iff_t2Space Bool).2 inferInstance
    · by_contra hNot
      have hLt : heytingDim Bool < (((0 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) :=
        lt_of_not_ge hNot
      have hLeBot : heytingDim Bool ≤ (⊥ : WithBot Ordinal.{0}) := by
        cases hEq' : heytingDim Bool with
        | top => rw [hEq'] at hLt; exact (not_top_lt hLt).elim
        | coe α =>
          rw [hEq'] at hLt
          cases α with
          | bot => exact le_rfl
          | coe β =>
            exact (not_lt.mpr zero_le (WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hLt))).elim
      exact ((hasHeytingDimLE_bot_iff Bool).1 ((heytingDim_le_iff Bool ⊥).1 hLeBot)).false true
  exact WithTop.coe_injective (hEq.symm.trans hHeyt)

example : Bool ≃o CompactOpens (HeytingSpectrum Bool) :=
  HeytingSpectrum.compactOpensOrderIso Bool

example : Bool ≃ₜ HeytingSpectrum (CompactOpens Bool) :=
  HeytingSpectrum.soberHeytingHomeoSpectrum Bool

example : ParacompactSpace Bool :=
  (paracompact_and_coveringDim_zero_of_compact_t2_totallyDisconnected Bool).1

/-! ### Positive witness 3: `SierpinskiTwo` (`heytingDim = krullDim = 1`) -/

example : heytingDim SierpinskiTwo.{0} =
    (((1 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) := by
  have hEx := SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{0}
  apply le_antisymm
  · exact (heytingDim_le_iff _ _).2 hEx.2.1
  · by_contra hNot
    have hLt := lt_of_not_ge hNot
    have hLeZero : heytingDim SierpinskiTwo.{0} ≤ (((0 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) := by
      cases hEq : heytingDim SierpinskiTwo.{0} with
      | top => rw [hEq] at hLt; exact (not_top_lt hLt).elim
      | coe α =>
        rw [hEq] at hLt
        cases α with
        | bot => exact WithTop.coe_le_coe.mpr bot_le
        | coe β =>
          have hβLt : β < Order.succ (0 : Ordinal.{0}) := by
            simpa only [Order.succ_eq_add_one, zero_add] using WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hLt)
          have hβZero : β = 0 := le_antisymm (Order.lt_succ_iff.mp hβLt) zero_le
          subst hβZero
          exact le_rfl
    exact hEx.2.2.1 ((heytingDim_le_iff _ _).1 hLeZero)

example : krullDim SierpinskiTwo.{0} = ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  have hEx := SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{0}
  apply le_antisymm
  · exact (hasHeytingDimLE_iff_krullDim_le SierpinskiTwo.{0} _).1 hEx.2.1
  · by_contra hNot
    have hLt := lt_of_not_ge hNot
    have hLeZero : krullDim SierpinskiTwo.{0} ≤ ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
      cases hKr : krullDim SierpinskiTwo.{0} with
      | bot => exact bot_le
      | coe β =>
        rw [hKr] at hLt
        have hβLt : β < Order.succ (0 : Ordinal.{0}) := by
          simpa only [Order.succ_eq_add_one, zero_add] using WithBot.coe_lt_coe.mp hLt
        have hβZero : β = 0 := le_antisymm (Order.lt_succ_iff.mp hβLt) zero_le
        subst hβZero
        exact le_rfl
    exact hEx.2.2.1 ((hasHeytingDimLE_iff_krullDim_le SierpinskiTwo.{0} _).2 hLeZero)

/-! ### Positive witness 4: 3-point specialization chain (`heytingDim = krullDim = 2`) -/

/-- A 3-point finite poset `p0 < p1 < p2` with the upper-set Alexandrov topology
(open sets are upward closed; closed sets are downward closed). -/
structure ChainThree : Type where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace ChainThree

instance : LinearOrder ChainThree :=
  LinearOrder.lift' ChainThree.val fun _ _ h ↦ by cases ‹ChainThree›; cases ‹ChainThree›; congr

instance : Finite ChainThree :=
  Finite.of_equiv (Fin 3) ⟨ChainThree.mk, ChainThree.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : TopologicalSpace ChainThree where
  IsOpen S := ∀ i j : ChainThree, i ∈ S → i ≤ j → j ∈ S
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hS hT i j hi hij := ⟨hS i j hi.1 hij, hT i j hi.2 hij⟩
  isOpen_sUnion 𝒜 h𝒜 i j hi hij := by
    obtain ⟨S, hS𝒜, hiS⟩ := hi
    exact ⟨S, hS𝒜, h𝒜 S hS𝒜 i j hiS hij⟩

instance : NoetherianSpace ChainThree :=
  noetherianSpace_iff_isCompact.2 fun s ↦ s.toFinite.isCompact

private def p0 : ChainThree := ⟨0⟩
private def p1 : ChainThree := ⟨1⟩
private def p2 : ChainThree := ⟨2⟩

private theorem eq_cases (x : ChainThree) : x = p0 ∨ x = p1 ∨ x = p2 := by
  rcases x with ⟨⟨n, hn⟩⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

private theorem isClosed_down (k : ChainThree) :
    IsClosed ({ i : ChainThree | i ≤ k } : Set ChainThree) := by
  rw [← isOpen_compl_iff]
  intro i j hi hij hj
  exact hi (hij.trans hj)

private theorem isIrreducible_down (k : ChainThree) :
    IsIrreducible ({ i : ChainThree | i ≤ k } : Set ChainThree) := by
  refine ⟨⟨k, le_refl k⟩, fun U V hUo hVo ⟨i, hi, hiU⟩ ⟨j, hj, hjV⟩ ↦ ?_⟩
  exact ⟨k, le_refl k, hUo i k hiU hi, hVo j k hjV hj⟩

private def irrDown (k : ChainThree) : IrreducibleCloseds ChainThree :=
  ⟨{ i : ChainThree | i ≤ k }, isIrreducible_down k, isClosed_down k⟩

private theorem eq_irrDown_of_irreducibleClosed (K : IrreducibleCloseds ChainThree) :
    ∃ k : ChainThree, K = irrDown k := by
  have hDown : ∀ i j : ChainThree, j ∈ (K : Set ChainThree) → i ≤ j → i ∈ (K : Set ChainThree) := by
    intro i j hj hij
    by_contra hiNot
    have hOpenCompl : IsOpen (K : Set ChainThree)ᶜ := K.isClosed.isOpen_compl
    exact hOpenCompl i j hiNot hij hj
  by_cases h2 : p2 ∈ (K : Set ChainThree)
  · refine ⟨p2, IrreducibleCloseds.ext ?_⟩
    ext i
    have hiLe : i ≤ p2 := Fin.is_le i.val
    exact ⟨fun _ ↦ hiLe, fun _ ↦ hDown i p2 h2 hiLe⟩
  · by_cases h1 : p1 ∈ (K : Set ChainThree)
    · refine ⟨p1, IrreducibleCloseds.ext ?_⟩
      ext i
      constructor
      · intro hi
        rcases eq_cases i with rfl | rfl | rfl
        · change (0 : Fin 3) ≤ 1; decide
        · exact le_refl p1
        · exact (h2 hi).elim
      · intro hi
        exact hDown i p1 h1 hi
    · refine ⟨p0, IrreducibleCloseds.ext ?_⟩
      obtain ⟨x, hx⟩ := K.isIrreducible.nonempty
      have h0 : p0 ∈ (K : Set ChainThree) := hDown p0 x hx (Fin.zero_le x.val)
      ext i
      constructor
      · intro hi
        rcases eq_cases i with rfl | rfl | rfl
        · exact le_refl p0
        · exact (h1 hi).elim
        · exact (h2 hi).elim
      · intro hi
        exact hDown i p0 h0 hi

private theorem irrDown_lt_iff (a b : ChainThree) : irrDown a < irrDown b ↔ a < b := by
  constructor
  · intro h
    have hLe : a ≤ b := h.le (le_rfl : a ≤ a)
    refine lt_of_le_of_ne hLe ?_
    rintro rfl
    exact h.ne rfl
  · intro h
    refine lt_of_le_of_ne (fun i hi ↦ hi.trans h.le) ?_
    intro hEq
    have hb : b ∈ (irrDown a : Set ChainThree) := by rw [hEq]; exact (le_rfl : b ≤ b)
    exact not_le.mpr h hb

private theorem krullRank_irrDown_p0 : krullRank (irrDown p0) = 0 := by
  apply le_antisymm _ zero_le
  rw [krullRank_le_iff]
  intro K' hK'
  obtain ⟨k, rfl⟩ := eq_irrDown_of_irreducibleClosed K'
  have hk : k < p0 := (irrDown_lt_iff k p0).1 hK'
  exact (Nat.not_lt_zero k.val.1 hk).elim

private theorem krullRank_irrDown_p1 : krullRank (irrDown p1) = 1 := by
  apply le_antisymm
  · rw [krullRank_le_iff]
    intro K' hK'
    obtain ⟨k, rfl⟩ := eq_irrDown_of_irreducibleClosed K'
    have hk : k < p1 := (irrDown_lt_iff k p1).1 hK'
    rcases eq_cases k with rfl | rfl | rfl
    · rw [krullRank_irrDown_p0]; exact zero_lt_one
    · exact (lt_irrefl _ hk).elim
    · exact (not_lt.mpr (show p1 ≤ p2 from by change (1 : Fin 3) ≤ 2; decide) hk).elim
  · have hLt : krullRank (irrDown p0) < krullRank (irrDown p1) :=
      krullRank_lt_of_lt ((irrDown_lt_iff p0 p1).2 (show (0 : Fin 3) < 1 from by decide))
    rw [krullRank_irrDown_p0] at hLt
    have hSucc : Order.succ (0 : Ordinal.{0}) ≤ krullRank (irrDown p1) := Order.succ_le_iff.mpr hLt
    simpa only [Order.succ_eq_add_one, zero_add] using hSucc

private theorem krullRank_irrDown_p2 : krullRank (irrDown p2) = 2 := by
  apply le_antisymm
  · rw [krullRank_le_iff]
    intro K' hK'
    obtain ⟨k, rfl⟩ := eq_irrDown_of_irreducibleClosed K'
    have hk : k < p2 := (irrDown_lt_iff k p2).1 hK'
    rcases eq_cases k with rfl | rfl | rfl
    · rw [krullRank_irrDown_p0]; exact zero_lt_two
    · rw [krullRank_irrDown_p1]; exact one_lt_two
    · exact (lt_irrefl _ hk).elim
  · have hLt : krullRank (irrDown p1) < krullRank (irrDown p2) :=
      krullRank_lt_of_lt ((irrDown_lt_iff p1 p2).2 (show (1 : Fin 3) < 2 from by decide))
    rw [krullRank_irrDown_p1] at hLt
    have hSucc : Order.succ (1 : Ordinal.{0}) ≤ krullRank (irrDown p2) := Order.succ_le_iff.mpr hLt
    simpa only [Order.succ_eq_add_one, one_add_one_eq_two] using hSucc

theorem krullDim_eq_two : krullDim ChainThree = ((2 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  apply le_antisymm
  · rw [krullDim_le_coe_iff]
    intro K
    obtain ⟨k, rfl⟩ := eq_irrDown_of_irreducibleClosed K
    rcases eq_cases k with rfl | rfl | rfl
    · rw [krullRank_irrDown_p0]; exact zero_le
    · rw [krullRank_irrDown_p1]; exact one_le_two
    · rw [krullRank_irrDown_p2]
  · rw [← krullRank_irrDown_p2]
    unfold krullDim
    split_ifs with hE
    · exact (hE.false (irrDown p2)).elim
    · exact WithBot.coe_le_coe.mpr (Ordinal.le_iSup (krullRank (X := ChainThree)) (irrDown p2))

theorem heytingDim_eq_two :
    heytingDim ChainThree = (((2 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) := by
  rw [heytingDim_eq_krullDim ChainThree, krullDim_eq_two]

end ChainThree

/-! ### Negative control 1 (Remark `7.2.4.4`): 2-point indiscrete space (`T0Space` is necessary) -/

/-- The 2-point indiscrete topological space: `IsHeytingSpace` and `HasHeytingDimLE _ 0`, yet
neither `T0Space` nor `T2Space`. -/
inductive IndiscreteTwo : Type
  | pt0
  | pt1
  deriving DecidableEq

namespace IndiscreteTwo

instance : TopologicalSpace IndiscreteTwo := ⊤

instance : Finite IndiscreteTwo :=
  Finite.of_equiv Bool
    ⟨fun b ↦ if b then pt1 else pt0, fun x ↦ match x with | pt0 => false | pt1 => true,
     fun b ↦ by cases b <;> rfl, fun x ↦ by cases x <;> rfl⟩

instance : NoetherianSpace IndiscreteTwo :=
  noetherianSpace_iff_isCompact.2 fun s ↦ s.toFinite.isCompact

theorem isHeytingSpace : IsHeytingSpace IndiscreteTwo :=
  IsHeytingSpace.of_noetherianSpace IndiscreteTwo

theorem hasHeytingDimLE_zero :
    HasHeytingDimLE IndiscreteTwo ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  rw [hasHeytingDimLE_zero_iff]
  intro U hUo _
  rw [TopologicalSpace.isOpen_top_iff] at hUo
  rcases hUo with rfl | rfl
  · exact isClopen_empty
  · exact isClopen_univ

theorem not_t0Space : ¬ T0Space IndiscreteTwo := by
  intro hT0
  have hInsep : Inseparable IndiscreteTwo.pt0 IndiscreteTwo.pt1 := by
    rw [inseparable_iff_forall_isOpen]
    intro U hUo
    rw [TopologicalSpace.isOpen_top_iff] at hUo
    rcases hUo with rfl | rfl <;> simp
  exact IndiscreteTwo.noConfusion (T0Space.t0 hInsep)

theorem not_t2Space : ¬ T2Space IndiscreteTwo :=
  fun _ ↦ not_t0Space inferInstance

end IndiscreteTwo

/-! ### Negative control 2 (Remark `7.2.4.6`): Sierpiński space locally closed union -/

example :
    IsHeytingSpace SierpinskiTwo.{0} ∧
      HasHeytingDimLE SierpinskiTwo.{0} ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      ¬ HasHeytingDimLE SierpinskiTwo.{0} ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      IsOpen ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{0}) ∧
      IsClosed ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{0}) ∧
      ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{0}) ∪ {SierpinskiTwo.closedPt} = Set.univ ∧
      HasHeytingDimLE ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{0}) ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      HasHeytingDimLE ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{0}) ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) :=
  SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample

/-! ### Negative control 3: Discrete `ℕ` is not a Heyting space -/

example : ¬ IsHeytingSpace ℕ := by
  intro hHeyt
  have hComp : CompactSpace ℕ := hHeyt.compactSpace
  have hFin : (Set.univ : Set ℕ).Finite := isCompact_univ.finite_of_discrete
  exact Set.infinite_univ hFin

end

end HigherToposTheory.Examples.HeytingDimension
