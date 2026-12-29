module

import HigherToposTheory.Chapter7.CoveringDimension

/-!
# Examples and Negative Controls for HTT §7.2.3 (Covering Dimension)

Exercises the public API of `HigherToposTheory.Chapter7.CoveringDimension` on concrete positive
witnesses and negative controls:

- **Positive witnesses**:
  1. `Empty`: `coveringDim Empty = ⊥`.
  2. Discrete `ℕ` and its Stone–Čech compactification `StoneCech ℕ`: both have covering dimension
     `0` (via `hasCoveringDimLE_zero_of_discrete` and Remark `7.2.3.2`
     `hasFiniteCoveringDimLE_iff_coveringDim_stoneCech`).
  3. `Ultrafilter ℕ`: compact totally disconnected Hausdorff space of covering dimension `0`.
  4. Concrete application of Lemma `7.2.3.5` (`exists_refinement_of_inter_covers_nonempty`) on the
     compact unit interval `Icc (0 : ℝ) 1` with an overlapping 2-set open cover.
- **Negative controls**:
  1. Connected interval `Icc (0 : ℝ) 1` does **not** have covering dimension `≤ 0`
     (`¬ HasCoveringDimLE (Set.Icc (0 : ℝ) 1) 0` and `¬ HasFiniteCoveringDimLE (Set.Icc (0 : ℝ) 1) 0`).
  2. Necessity of the empty-intersection disjunct in Lemma `7.2.3.5` when `B A₀` is allowed to be
     empty for an empty intersection `U_{A₀} = ∅`.
-/

open Set TopologicalSpace Topology HigherToposTheory

namespace HigherToposTheory.Examples.CoveringDimension

noncomputable section

/-! ### Positive witness 1: Empty space (`coveringDim = ⊥`) -/

example : coveringDim Empty = ⊥ :=
  (coveringDim_eq_bot_iff Empty).2 inferInstance

/-! ### Positive witness 2: Discrete `ℕ` and `StoneCech ℕ` (`coveringDim = 0`, Remark `7.2.3.2`) -/

example : HasCoveringDimLE ℕ 0 :=
  hasCoveringDimLE_zero_of_discrete ℕ

example : coveringDim ℕ = ((0 : ℕ∞) : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (coveringDim_le_nat_iff ℕ 0).2 (hasCoveringDimLE_zero_of_discrete ℕ)
  · refine le_sInf ?_
    rintro d (⟨rfl, hE⟩ | ⟨n, rfl, _⟩)
    · exact (hE.false 0).elim
    · exact WithBot.coe_le_coe.mpr (Nat.cast_nonneg n)

example : HasCoveringDimLE (StoneCech ℕ) 0 :=
  hasFiniteCoveringDimLE_iff_coveringDim_stoneCech.1 (hasCoveringDimLE_zero_of_discrete ℕ).toFinite

example : coveringDim (StoneCech ℕ) = ((0 : ℕ∞) : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (coveringDim_le_nat_iff (StoneCech ℕ) 0).2
      (hasFiniteCoveringDimLE_iff_coveringDim_stoneCech.1
        (hasCoveringDimLE_zero_of_discrete ℕ).toFinite)
  · refine le_sInf ?_
    rintro d (⟨rfl, hE⟩ | ⟨n, rfl, _⟩)
    · exact (hE.false (stoneCechUnit (0 : ℕ))).elim
    · exact WithBot.coe_le_coe.mpr (Nat.cast_nonneg n)

/-! ### Positive witness 3: `Ultrafilter ℕ` (compact totally disconnected Hausdorff, `dim = 0`) -/

example : HasCoveringDimLE (Ultrafilter ℕ) 0 :=
  hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected (Ultrafilter ℕ)

/-! ### Positive witness 4: Lemma `7.2.3.5` on `Icc (0 : ℝ) 1` -/

example :
    let X := Set.Icc (0 : ℝ) 1
    let U : Fin 2 → Set X := fun i ↦
      if i = 0 then { x | (x : ℝ) < 3 / 4 } else { x | 1 / 4 < (x : ℝ) }
    ∃ (W : X → Set X) (π : X → Fin 2),
      (∀ x, IsOpen (W x)) ∧ (⋃ x, W x) = Set.univ ∧
      (∀ x, W x ⊆ U (π x)) ∧
      (∀ x y : X, π x ≠ π y →
        W x ∩ W y ⊆ { z : X | (z : ℝ) < 2 / 3 } ∨
          W x ∩ W y ⊆ { z : X | 1 / 3 < (z : ℝ) }) := by
  intro X U
  have hUo : ∀ i : Fin 2, IsOpen (U i) := fun i ↦ by
    dsimp only [U]
    split_ifs
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
  have hUCover : (⋃ i : Fin 2, U i) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hx : (x : ℝ) < 3 / 4
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [U, ↓reduceIte]
      exact hx
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      simp only [U, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      show 1 / 4 < (x : ℝ)
      linarith
  let V : ∀ _ : { A₀ : Finset (Fin 2) // A₀.card = 2 }, Fin 2 → Set X := fun _ j ↦
    if j = 0 then { z | (z : ℝ) < 2 / 3 } else { z | 1 / 3 < (z : ℝ) }
  have hVo : ∀ A₀ j, IsOpen (V A₀ j) := fun _ j ↦ by
    dsimp only [V]
    split_ifs
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
  have hVCover : ∀ A₀ : { A₀ : Finset (Fin 2) // A₀.card = 2 },
      (⋂ a ∈ A₀.1, U a) ⊆ ⋃ j : Fin 2, V A₀ j := fun A₀ x _ ↦ by
    by_cases hx : (x : ℝ) < 2 / 3
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [V, ↓reduceIte]
      exact hx
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      simp only [V, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      show 1 / 3 < (x : ℝ)
      linarith
  obtain ⟨W, π, hWo, hWCover, hWSub, hInter⟩ :=
    exists_refinement_of_inter_covers_nonempty (k := 1) U hUo hUCover
      (fun _ ↦ Fin 2) (fun _ ↦ ⟨0⟩) V hVo hVCover
  refine ⟨W, π, hWo, hWCover, hWSub, fun x y hxy ↦ ?_⟩
  let f : Fin 2 → X := ![x, y]
  have hf : Function.Injective (π ∘ f) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy hij).elim
    · exact (hxy hij.symm).elim
    · rfl
  obtain ⟨β, hβ⟩ := hInter f hf
  have hInterEq : W x ∩ W y = ⋂ i : Fin 2, W (f i) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_two, f, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [hInterEq]
  fin_cases β
  · exact Or.inl (by simpa only [V, Fin.mk_zero, ↓reduceIte] using hβ)
  · exact Or.inr (by simpa only [V, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] using hβ)

/-! ### Negative control 1: `[0, 1]` does NOT have covering dimension `≤ 0` -/

theorem not_hasFiniteCoveringDimLE_zero_unitInterval :
    ¬ HasFiniteCoveringDimLE (Set.Icc (0 : ℝ) 1) 0 := by
  intro hDim
  let X := Set.Icc (0 : ℝ) 1
  let U : Fin 2 → Set X := fun i ↦
    if i = 0 then { x | (x : ℝ) < 3 / 4 } else { x | 1 / 4 < (x : ℝ) }
  have hUo : ∀ i : Fin 2, IsOpen (U i) := fun i ↦ by
    dsimp only [U]
    split_ifs
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
  have hUCover : (⋃ i : Fin 2, U i) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hx : (x : ℝ) < 3 / 4
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [U, ↓reduceIte]
      exact hx
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      simp only [U, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      show 1 / 4 < (x : ℝ)
      linarith
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ := hDim 2 U hUo hUCover
  have hDisj : Disjoint (V 0) (V 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    exact hasCoverOrderLE_iff_forall_notMem.1 hVOrder x id Function.injective_id fun i ↦ by
      fin_cases i
      · exact hx0
      · exact hx1
  have hUnion : V 0 ∪ V 1 = Set.univ := by
    rw [← hVCover]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]
  have h0Mem : (⟨0, by norm_num, by norm_num⟩ : X) ∈ V 0 := by
    have hMem : (⟨0, by norm_num, by norm_num⟩ : X) ∈ V 0 ∪ V 1 := by rw [hUnion]; trivial
    rcases hMem with h0 | h1
    · exact h0
    · have hLt : (1 / 4 : ℝ) < 0 := hVSub 1 h1
      linarith
  have h1Mem : (⟨1, by norm_num, by norm_num⟩ : X) ∈ V 1 := by
    have hMem : (⟨1, by norm_num, by norm_num⟩ : X) ∈ V 0 ∪ V 1 := by rw [hUnion]; trivial
    rcases hMem with h0 | h1
    · have hLt : (1 : ℝ) < 3 / 4 := hVSub 0 h0
      linarith
    · exact h1
  have hConn : IsPreconnected (Set.univ : Set X) :=
    isPreconnected_univ (α := X)
  have hInterNonempty := hConn (V 0) (V 1) (hVo 0) (hVo 1) hUnion.ge
    ⟨⟨0, by norm_num, by norm_num⟩, trivial, h0Mem⟩
    ⟨⟨1, by norm_num, by norm_num⟩, trivial, h1Mem⟩
  obtain ⟨x, _, hx0, hx1⟩ := hInterNonempty
  exact Set.disjoint_left.mp hDisj hx0 hx1

theorem not_hasCoveringDimLE_zero_unitInterval :
    ¬ HasCoveringDimLE (Set.Icc (0 : ℝ) 1) 0 :=
  fun h ↦ not_hasFiniteCoveringDimLE_zero_unitInterval h.toFinite

/-! ### Negative control 2: Necessity of nonempty `B A₀` (or empty disjunct) in Lemma `7.2.3.5` -/

/-- On discrete `Bool` with disjoint open cover `U false = {false}`, `U true = {true}`, the
intersection `U false ∩ U true = ∅` is covered by the empty family `B = Empty`; no refinement
`W` can satisfy `∃ β : Empty, W x ∩ W y ⊆ V β`, confirming that the empty-intersection disjunct
in `exists_refinement_of_inter_covers` (or `Nonempty (B A₀)` in
`exists_refinement_of_inter_covers_nonempty`) is necessary. -/
theorem exists_refinement_requires_empty_disjunct_or_nonempty_B :
    let U : Bool → Set Bool := fun b ↦ {b}
    ¬ ∃ (W : Bool → Set Bool) (π : Bool → Bool),
        (⋃ x, W x) = Set.univ ∧ (∀ x, W x ⊆ U (π x)) ∧
        ∀ x y : Bool, π x ≠ π y → ∃ _ : Empty, True := by
  intro U
  rintro ⟨W, π, hWCover, hWSub, hEmpty⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (by rw [hWCover]; trivial : false ∈ ⋃ x, W x)
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (by rw [hWCover]; trivial : true ∈ ⋃ x, W x)
  have hπx : π x = false := (hWSub x hx).symm
  have hπy : π y = true := (hWSub y hy).symm
  have hne : π x ≠ π y := by rw [hπx, hπy]; decide
  obtain ⟨e, _⟩ := hEmpty x y hne
  exact e.elim

end

end HigherToposTheory.Examples.CoveringDimension
