module

public import HigherToposTheory.Chapter7.CoveringDimension
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Inductive Dimension and Compact Inverse Limits of Covering Dimension (HTT Remarks 7.2.3.3 & 7.2.3.4)

Formalization of **HTT Remark 7.2.3.4** and the inverse-limit results of **HTT Remark 7.2.3.3**
(April 9, 2017,
[PDF p. 756](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756), printed p. 738):

1. **Swelling Lemma & Finite Closed Sum Theorem**:
   - `exists_isOpen_swelling_hasCoverOrderLE`: in any `NormalSpace X`, every finite family of closed
     sets `K i ⊆ U i` (`U i` open) of order `≤ n + 1` swells to open sets `G i` with
     `K i ⊆ G i ⊆ closure (G i) ⊆ U i` and `HasCoverOrderLE (fun i ↦ closure (G i)) n`.
   - `HasFiniteCoveringDimLE.union_isClosed`, `HasFiniteCoveringDimLE.iUnion_finset_isClosed`, and
     `HasCoveringDimLE.iUnion_finset_isClosed`: finite closed sum theorems for covering dimension.
2. **Small and Large Inductive Dimensions (HTT Remark `7.2.3.4`)**:
   - `HasSmallInductiveDimLE` / `smallInductiveDim` (`ind`) and `HasLargeInductiveDimLE` /
     `largeInductiveDim` (`Ind`), with monotonicity, homeomorphism invariance, and subspace
     heredity (`ind` to arbitrary subspaces, `Ind` to closed subspaces).
   - Exact comparison with Mathlib's `HasSmallInductiveDimensionLE` and `smallInductiveDimension`
     (`hasSmallInductiveDimLE_iff_mathlib`, `smallInductiveDim_eq_mathlib`).
   - `HasLargeInductiveDimLE.hasSmallInductiveDimLE` (`ind X ≤ Ind X` for `T1Space X`).
   - `HasLargeInductiveDimLE.hasFiniteCoveringDimLE` and `HasLargeInductiveDimLE.hasCoveringDimLE`
     (`dim X ≤ Ind X` for normal / paracompact normal spaces).
   - 0-dimensional coincidences: `hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero`
     (normal spaces), `hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof`
     (Lindelöf `T1` spaces), `hasCoveringDimLE_zero_tfae_separable_metrizable` (all separable
     metrizable spaces), and `hasCoveringDimLE_zero_tfae_compact_t2` (compact Hausdorff spaces,
     also equivalent to `TotallyDisconnectedSpace X`).
3. **Compact Hausdorff Cofiltered Inverse Limits (HTT Remark `7.2.3.3`)**:
   - `compactSpace_and_t2Space_of_isLimit`: any limit in `TopCat` of compact Hausdorff spaces is
     compact Hausdorff.
   - `hasCoveringDimLE_of_isCofilteredLimit_compactT2` and
     `coveringDim_le_of_isCofilteredLimit_compactT2`: every cofiltered inverse limit in `TopCat` of
     compact Hausdorff spaces of covering dimension `≤ n` has covering dimension `≤ n`.
   - `discreteQuotientDiagram`, `discreteQuotientCone`, `isLimit_discreteQuotientCone`, and
     `exists_cofilteredLimit_finiteDiscrete_of_hasCoveringDimLE_zero`: every 0-dimensional compact
     Hausdorff space is a cofiltered inverse limit in `TopCat` of finite discrete spaces.
   - Note: for general non-metrizable compact Hausdorff spaces of dimension `n ≥ 1`, the literal
     converse in HTT Remark `7.2.3.3` fails by Mardešić (1960, Theorem 4) and Pasynkov (1958).
-/

public section

open CategoryTheory Filter Set TopologicalSpace Topology
open scoped Topology

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Swelling Lemma and Finite Closed Sum Theorem for Covering Dimension -/

/-- Auxiliary finite swelling lemma on `Fin m`: in a normal space, any closed family
`K : Fin m → Set X` with `K i ⊆ U i` (`U i` open) and `HasCoverOrderLE K n` swells to open sets
`G : Fin m → Set X` with `K i ⊆ G i`, `closure (G i) ⊆ U i`, and
`HasCoverOrderLE (fun i ↦ closure (G i)) n`. -/
private theorem exists_isOpen_swelling_fin {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {m n : ℕ} (K U : Fin m → Set X) (hKc : ∀ i, IsClosed (K i)) (hUo : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hOrd : HasCoverOrderLE K n) :
    ∃ G : Fin m → Set X,
      (∀ i, IsOpen (G i)) ∧
      (∀ i, K i ⊆ G i) ∧
      (∀ i, closure (G i) ⊆ U i) ∧
      HasCoverOrderLE (fun i ↦ closure (G i)) n := by
  classical
  -- Inductively replace `K i` by `closure (G i)` for the first `k ≤ m` indices:
  have hStep : ∀ k : ℕ, k ≤ m →
      ∃ (G : Fin m → Set X) (L : Fin m → Set X),
        (∀ i : Fin m, i.1 < k → IsOpen (G i) ∧ K i ⊆ G i ∧ closure (G i) ⊆ U i ∧ L i = closure (G i)) ∧
        (∀ i : Fin m, k ≤ i.1 → L i = K i) ∧
        (∀ i : Fin m, IsClosed (L i)) ∧
        HasCoverOrderLE L n := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ ↦ ∅, K, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ ↦ rfl, hKc, hOrd⟩
    | succ k ih =>
      intro hkm
      obtain ⟨G, L, hLt, hGe, hLc, hLOrd⟩ := ih (Nat.le_of_succ_le hkm)
      let i₀ : Fin m := ⟨k, hkm⟩
      have hLi₀ : L i₀ = K i₀ := hGe i₀ le_rfl
      -- Union of all `(n + 1)`-fold intersections of `L` (excluding `i₀`) disjoint from `L i₀`:
      let badFinsets : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun s ↦ s.card = n + 1 ∧ i₀ ∉ s ∧ L i₀ ∩ (⋂ j ∈ s, L j) = ∅
      let B : Set X := ⋃ s ∈ badFinsets, ⋂ j ∈ s, L j
      have hBc : IsClosed B :=
        isClosed_biUnion_finset fun s _ ↦ isClosed_biInter fun j _ ↦ hLc j
      have hSub : L i₀ ⊆ U i₀ \ B := by
        intro x hx
        refine ⟨hKU i₀ (hLi₀ ▸ hx), ?_⟩
        simp only [B, Set.mem_iUnion, not_exists]
        intro s hs hxInter
        have hBad : L i₀ ∩ (⋂ j ∈ s, L j) = ∅ := (Finset.mem_filter.mp hs).2.2.2
        have : x ∈ (∅ : Set X) := hBad ▸ ⟨hx, hxInter⟩
        exact this
      obtain ⟨G₀, hG₀o, hLG₀, hG₀Cl⟩ :=
        normal_exists_closure_subset (hLc i₀) ((hUo i₀).sdiff hBc) hSub
      let G' : Fin m → Set X := fun i ↦ if i = i₀ then G₀ else G i
      let L' : Fin m → Set X := fun i ↦ if i = i₀ then closure G₀ else L i
      refine ⟨G', L', ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hEq : i = i₀
        · subst hEq
          refine ⟨by simpa [G'] using hG₀o, ?_, ?_, by simp [L', G']⟩
          · simpa [G', hLi₀] using hLG₀
          · simpa [G'] using hG₀Cl.trans Set.sdiff_subset
        · have hik : i.1 < k := by
            have hne : i.1 ≠ k := fun h ↦ hEq (Fin.ext h)
            omega
          obtain ⟨h1, h2, h3, h4⟩ := hLt i hik
          simpa [G', L', hEq] using ⟨h1, h2, h3, h4⟩
      · intro i hi
        have hne : i ≠ i₀ := fun h ↦ by subst h; dsimp [i₀] at hi; omega
        simp [L', hne, hGe i (Nat.le_of_succ_le hi)]
      · intro i
        by_cases hEq : i = i₀
        · simp [L', hEq, isClosed_closure]
        · simp [L', hEq, hLc i]
      · -- Verify `HasCoverOrderLE L' n`:
        rw [hasCoverOrderLE_iff_forall_notMem]
        intro x f hfInj hx
        by_cases hHit : ∃ r : Fin (n + 2), f r = i₀
        · obtain ⟨r₀, hr₀⟩ := hHit
          let s : Finset (Fin m) := (Finset.univ.erase r₀).image f
          have hsCard : s.card = n + 1 := by
            rw [Finset.card_image_of_injective _ hfInj, Finset.card_erase_of_mem (Finset.mem_univ r₀),
              Finset.card_fin]
            omega
          have hi₀NotMem : i₀ ∉ s := by
            simp only [s, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
            intro r ⟨hrNe, hfr⟩
            exact hrNe (hfInj (hfr.trans hr₀.symm))
          have hDisj : L i₀ ∩ (⋂ j ∈ s, L j) = ∅ := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
            intro hy0 hys
            have hAll : ∀ r : Fin (n + 2), y ∈ L (f r) := by
              intro r
              by_cases hr : r = r₀
              · rwa [hr, hr₀]
              · exact hys (f r) (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, rfl⟩)
            exact (hasCoverOrderLE_iff_forall_notMem.mp hLOrd y f hfInj) hAll
          have hsBad : s ∈ badFinsets :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsCard, hi₀NotMem, hDisj⟩
          have hxG₀ : x ∈ closure G₀ := by
            have := hx r₀
            simpa [L', hr₀] using this
          have hxInter : x ∈ ⋂ j ∈ s, L j := by
            simp only [Set.mem_iInter]
            intro j hj
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
            have hne : f r ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hr).1 (hfInj (h.trans hr₀.symm))
            have := hx r
            simpa [L', hne] using this
          have hxNotB : x ∉ B := (hG₀Cl hxG₀).2
          exact hxNotB (Set.mem_iUnion₂.mpr ⟨s, hsBad, hxInter⟩)
        · push Not at hHit
          have hAll : ∀ r : Fin (n + 2), x ∈ L (f r) := by
            intro r
            have := hx r
            simpa [L', hHit r] using this
          exact (hasCoverOrderLE_iff_forall_notMem.mp hLOrd x f hfInj) hAll
  obtain ⟨G, L, hLt, _, _, hLOrd⟩ := hStep m le_rfl
  have hLeq : L = fun i ↦ closure (G i) := funext fun i ↦ (hLt i i.isLt).2.2.2
  rw [hLeq] at hLOrd
  exact ⟨G, fun i ↦ (hLt i i.isLt).1, fun i ↦ (hLt i i.isLt).2.1, fun i ↦ (hLt i i.isLt).2.2.1, hLOrd⟩

/-- **Swelling lemma for finite closed families in normal spaces.** Given a finite family of closed
subsets `K i ⊆ U i` (`U i` open) of a normal space `X` with `HasCoverOrderLE K n`, there exist open
sets `G i` with `K i ⊆ G i`, `closure (G i) ⊆ U i`, and `HasCoverOrderLE (fun i ↦ closure (G i)) n`
(in particular `HasCoverOrderLE G n`). -/
theorem exists_isOpen_swelling_hasCoverOrderLE {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {ι : Type v} [Fintype ι] {n : ℕ} (K U : ι → Set X)
    (hKc : ∀ i, IsClosed (K i)) (hUo : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hOrd : HasCoverOrderLE K n) :
    ∃ G : ι → Set X,
      (∀ i, IsOpen (G i)) ∧
      (∀ i, K i ⊆ G i) ∧
      (∀ i, closure (G i) ⊆ U i) ∧
      HasCoverOrderLE (fun i ↦ closure (G i)) n := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hOrdFin : HasCoverOrderLE (fun k ↦ K (e.symm k)) n := by
    rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hfInj hx
    exact (hasCoverOrderLE_iff_forall_notMem.mp hOrd x (e.symm ∘ f) (e.symm.injective.comp hfInj)) hx
  obtain ⟨GFin, hGo, hKG, hGCl, hGOrd⟩ := exists_isOpen_swelling_fin
    (fun k ↦ K (e.symm k)) (fun k ↦ U (e.symm k))
    (fun k ↦ hKc (e.symm k)) (fun k ↦ hUo (e.symm k))
    (fun k ↦ hKU (e.symm k)) hOrdFin
  refine ⟨fun i ↦ GFin (e i), fun i ↦ hGo (e i),
    fun i ↦ by simpa using hKG (e i),
    fun i ↦ by simpa using hGCl (e i), ?_⟩
  rw [hasCoverOrderLE_iff_forall_notMem]
  intro x f hfInj hx
  exact (hasCoverOrderLE_iff_forall_notMem.mp hGOrd x (e ∘ f) (e.injective.comp hfInj)) hx

/-- **Binary closed sum theorem for `HasFiniteCoveringDimLE`.** In a normal space `X`, if `X = A ∪ B`
where `A` is closed (in particular when both `A` and `B` are closed) and both `A` and `B` have
finite covering dimension `≤ n`, then `X` has finite covering dimension `≤ n`. -/
theorem HasFiniteCoveringDimLE.union_isClosed {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {A B : Set X} (hA : IsClosed A) (hAB : A ∪ B = Set.univ)
    {n : ℕ} (hDimA : HasFiniteCoveringDimLE A n) (hDimB : HasFiniteCoveringDimLE B n) :
    HasFiniteCoveringDimLE X n := by
  rw [hasFiniteCoveringDimLE_iff_fintype.{u, 0}]
  intro ι _ U hUo hUCov
  -- Step 1: Refine `U` on the closed subspace `A`, shrink to closed sets `K i` in `X`, and swell:
  obtain ⟨VA, hVAo, hVACov, hVASub, hVAOrd⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.mp hDimA) ι
      (fun i ↦ (Subtype.val : A → X) ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_subtype_val)
      (by ext ⟨x, _⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          have : x ∈ ⋃ i, U i := by rw [hUCov]; trivial
          exact Set.mem_iUnion.mp this)
  have hNormA : NormalSpace A := hA.isClosedEmbedding_subtypeVal.normalSpace
  obtain ⟨KA, hKACov, hKAc, hKASub⟩ :=
    exists_iUnion_eq_closed_subset hVAo (fun x ↦ Set.toFinite _) hVACov
  let K : ι → Set X := fun i ↦ (Subtype.val : A → X) '' KA i
  have hKc (i : ι) : IsClosed (K i) := hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hKAc i)
  have hKU (i : ι) : K i ⊆ U i := by
    rintro x ⟨⟨y, hyA⟩, hyK, rfl⟩
    exact hVASub i (hKASub i hyK)
  have hKOrd : HasCoverOrderLE K n := by
    rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hfInj hx
    have hxA : x ∈ A := by
      obtain ⟨⟨y, hyA⟩, _, rfl⟩ := hx 0
      exact hyA
    refine (hasCoverOrderLE_iff_forall_notMem.mp hVAOrd ⟨x, hxA⟩ f hfInj) fun r ↦ ?_
    obtain ⟨⟨y, hyA'⟩, hyK, hEq⟩ := hx r
    have hSub : (⟨y, hyA'⟩ : A) = ⟨x, hxA⟩ := Subtype.ext hEq
    exact hKASub (f r) (hSub ▸ hyK)
  obtain ⟨G, hGo, hKG, hGCl, hGOrd⟩ :=
    exists_isOpen_swelling_hasCoverOrderLE K U hKc hUo hKU hKOrd
  have hGOrdOpen : HasCoverOrderLE G n := hGOrd.subset fun _ ↦ subset_closure
  -- Step 2: Choose open `O` with `A ⊆ O ⊆ closure O ⊆ ⋃ i, G i`:
  have hAG : A ⊆ ⋃ i, G i := by
    intro x hxA
    have hxK : (⟨x, hxA⟩ : A) ∈ ⋃ i, KA i := by rw [hKACov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxK
    exact Set.mem_iUnion.mpr ⟨i, hKG i ⟨⟨x, hxA⟩, hi, rfl⟩⟩
  obtain ⟨O, hOo, hAO, hOCl⟩ :=
    normal_exists_closure_subset hA (isOpen_iUnion hGo) hAG
  -- Step 3: Form the modified open cover `U' i := G i ∪ (U i \ closure O)` and refine on `B`:
  let U' : ι → Set X := fun i ↦ G i ∪ (U i \ closure O)
  have hU'o (i : ι) : IsOpen (U' i) := (hGo i).union ((hUo i).sdiff isClosed_closure)
  have hU'Sub (i : ι) : U' i ⊆ U i := Set.union_subset (subset_closure.trans (hGCl i)) Set.sdiff_subset
  have hU'Cov : (⋃ i, U' i) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hxCl : x ∈ closure O
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hOCl hxCl)
      exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · have hxU : x ∈ ⋃ i, U i := by rw [hUCov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨hi, hxCl⟩⟩
  obtain ⟨HB, hHBo, hHBCov, hHBSub, hHBOrd⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.mp hDimB) ι
      (fun i ↦ (Subtype.val : B → X) ⁻¹' U' i)
      (fun i ↦ (hU'o i).preimage continuous_subtype_val)
      (by ext ⟨x, _⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          have : x ∈ ⋃ i, U' i := by rw [hU'Cov]; trivial
          exact Set.mem_iUnion.mp this)
  -- Step 4: Patch `W i := (G i ∩ O) ∪ ((Subtype.val '' HB i) \ A)`:
  let W : ι → Set X := fun i ↦ (G i ∩ O) ∪ ((Subtype.val : B → X) '' HB i \ A)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i
    have hOpenB : IsOpen ((Subtype.val : B → X) '' HB i \ A) := by
      obtain ⟨Vi, hVio, hViEq⟩ := isOpen_induced_iff.mp (hHBo i)
      have hEq : (Subtype.val : B → X) '' HB i \ A = Vi ∩ Aᶜ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨⟨⟨y, hyB⟩, hyH, rfl⟩, hyNotA⟩
          have : (⟨y, hyB⟩ : B) ∈ (Subtype.val : B → X) ⁻¹' Vi := hViEq ▸ hyH
          exact ⟨this, hyNotA⟩
        · rintro ⟨hxV, hxNotA⟩
          have hxB : x ∈ B := by
            have : x ∈ A ∪ B := by rw [hAB]; trivial
            exact this.resolve_left hxNotA
          refine ⟨⟨⟨x, hxB⟩, ?_, rfl⟩, hxNotA⟩
          rw [← hViEq]
          exact hxV
      rw [hEq]
      exact hVio.inter hA.isOpen_compl
    exact ((hGo i).inter hOo).union hOpenB
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hxA : x ∈ A
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hAG hxA)
      exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨hi, hAO hxA⟩⟩
    · have hxB : x ∈ B := by
        have : x ∈ A ∪ B := by rw [hAB]; trivial
        exact this.resolve_left hxA
      have hxH : (⟨x, hxB⟩ : B) ∈ ⋃ i, HB i := by rw [hHBCov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxH
      exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨⟨⟨x, hxB⟩, hi, rfl⟩, hxA⟩⟩
  · intro i
    refine Set.union_subset (Set.inter_subset_left.trans (subset_closure.trans (hGCl i))) ?_
    rintro x ⟨⟨⟨y, hyB⟩, hyH, rfl⟩, _⟩
    exact hU'Sub i (hHBSub i hyH)
  · rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hfInj hx
    by_cases hxCl : x ∈ closure O
    · -- On `closure O`, every `W i` is contained in `G i`:
      refine (hasCoverOrderLE_iff_forall_notMem.mp hGOrdOpen x f hfInj) fun r ↦ ?_
      rcases hx r with ⟨hxG, _⟩ | ⟨⟨⟨y, hyB⟩, hyH, hEq⟩, _⟩
      · exact hxG
      · have hyU' : y ∈ U' (f r) := hHBSub (f r) hyH
        change y = x at hEq
        rw [hEq] at hyU'
        exact hyU'.resolve_right fun h ↦ h.2 hxCl
    · -- Outside `closure O`, `x ∉ O` and `x ∉ A`, so every `W i` witness comes from `HB i`:
      have hxNotO : x ∉ O := fun h ↦ hxCl (subset_closure h)
      have hxNotA : x ∉ A := fun h ↦ hxNotO (hAO h)
      have hxB : x ∈ B := by
        have : x ∈ A ∪ B := by rw [hAB]; trivial
        exact this.resolve_left hxNotA
      refine (hasCoverOrderLE_iff_forall_notMem.mp hHBOrd ⟨x, hxB⟩ f hfInj) fun r ↦ ?_
      rcases hx r with ⟨_, hxO⟩ | ⟨⟨⟨y, hyB'⟩, hyH, hEq⟩, _⟩
      · exact (hxNotO hxO).elim
      · have hSub : (⟨y, hyB'⟩ : B) = ⟨x, hxB⟩ := Subtype.ext hEq
        exact hSub ▸ hyH

/-- **Finite closed sum theorem for `HasFiniteCoveringDimLE`.** In a normal space `X`, a finite
union of closed subspaces of finite covering dimension `≤ n` has finite covering dimension `≤ n`. -/
theorem HasFiniteCoveringDimLE.iUnion_finset_isClosed {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {ι : Type v} (s : Finset ι) (K : ι → Set X)
    (hKc : ∀ i ∈ s, IsClosed (K i)) {n : ℕ}
    (hDim : ∀ i ∈ s, HasFiniteCoveringDimLE (K i) n) :
    HasFiniteCoveringDimLE (↑(⋃ i ∈ s, K i) : Type u) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hEmpty : IsEmpty (↑(⋃ i ∈ (∅ : Finset ι), K i) : Type u) := by
      refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      simp at hx
    rw [hasFiniteCoveringDimLE_iff_fintype.{u, 0}]
    intro α _ U hUo _
    exact ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty,
      by ext ⟨x, _⟩; exact hEmpty.elim ⟨x, ‹_›⟩,
      fun _ ↦ Set.empty_subset _,
      hasCoverOrderLE_iff_forall_notMem.mpr fun x _ _ _ ↦ hEmpty.elim x⟩
  | @insert a s ha ih =>
    let S : Set X := ⋃ i ∈ insert a s, K i
    let A : Set S := Subtype.val ⁻¹' K a
    let B : Set S := Subtype.val ⁻¹' (⋃ i ∈ s, K i)
    have hSClosed : IsClosed S := isClosed_biUnion_finset hKc
    have : NormalSpace S := hSClosed.isClosedEmbedding_subtypeVal.normalSpace
    have hAc : IsClosed A := (hKc a (Finset.mem_insert_self a s)).preimage continuous_subtype_val
    have hAB : A ∪ B = Set.univ := by
      ext ⟨x, hx⟩
      simp only [A, B, S, Set.mem_union, Set.mem_preimage, Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hxi
      · exact Or.inr ⟨i, his, hxi⟩
    -- Identify `A ≃ₜ K a` and `B ≃ₜ ⋃ i ∈ s, K i`:
    let eA : A ≃ₜ K a :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, z.2⟩⟩, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val (p := (· ∈ K a))).subtype_mk fun z ↦
            Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, z.2⟩).subtype_mk _ }
    let eB : B ≃ₜ ↑(⋃ i ∈ s, K i) :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦
          ⟨⟨z.1, by
            obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp z.2
            exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩⟩, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.subtype_mk fun z ↦ by
            obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp z.2
            exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩).subtype_mk _ }
    have hDimA : HasFiniteCoveringDimLE A n :=
      (hDim a (Finset.mem_insert_self a s)).of_homeomorph eA.symm
    have hDimB : HasFiniteCoveringDimLE B n :=
      (ih (fun i hi ↦ hKc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hDim i (Finset.mem_insert_of_mem hi))).of_homeomorph eB.symm
    exact HasFiniteCoveringDimLE.union_isClosed hAc hAB hDimA hDimB

/-- **Finite closed sum theorem for `HasCoveringDimLE`.** In a paracompact normal (in particular
paracompact Hausdorff) space `X`, if `X = ⋃ i ∈ s, K i` is a finite union of closed subspaces each
of covering dimension `≤ n`, then `X` has covering dimension `≤ n`. -/
theorem HasCoveringDimLE.iUnion_finset_isClosed {X : Type u} [TopologicalSpace X]
    [ParacompactSpace X] [NormalSpace X] {ι : Type v} (s : Finset ι) (K : ι → Set X)
    (hKc : ∀ i ∈ s, IsClosed (K i)) (hCov : (⋃ i ∈ s, K i) = Set.univ) {n : ℕ}
    (hDim : ∀ i ∈ s, HasCoveringDimLE (K i) n) :
    HasCoveringDimLE X n := by
  rw [hasCoveringDimLE_iff_hasFiniteCoveringDimLE]
  have hSub := HasFiniteCoveringDimLE.iUnion_finset_isClosed s K hKc (fun i hi ↦ (hDim i hi).toFinite)
  let e : (↑(⋃ i ∈ s, K i) : Type u) ≃ₜ X :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by rw [hCov]; trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk (fun x ↦ by rw [hCov]; trivial) }
  exact hSub.of_homeomorph e

/-! ### Section 2: Small and Large Inductive Dimensions (HTT Remark 7.2.3.4) -/

/-- **HTT Remark 7.2.3.4 (small inductive dimension `ind`).** A topological space `X` has small
inductive dimension `≤ n` (`HasSmallInductiveDimLE X n`) if every point `x : X` has arbitrarily
small open neighborhoods `V` whose frontier `frontier V` is empty (for `n = 0`) or has small
inductive dimension `≤ n - 1` (for `n ≥ 1`). -/
@[expose]
def HasSmallInductiveDimLE (X : Type u) [TopologicalSpace X] : ℕ → Prop
  | 0 =>
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ frontier V = ∅
  | n + 1 =>
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ HasSmallInductiveDimLE (frontier V) n

/-- **HTT Remark 7.2.3.4 (large inductive dimension `Ind`).** A topological space `X` has large
inductive dimension `≤ n` (`HasLargeInductiveDimLE X n`) if every closed subset `K ⊆ X` has
arbitrarily small open neighborhoods `V` whose frontier `frontier V` is empty (for `n = 0`) or has
large inductive dimension `≤ n - 1` (for `n ≥ 1`).

Note: In the April 9, 2017 PDF of HTT (p. 756 / printed p. 738), Remark `7.2.3.4` parenthetically
writes *"every point of `X` (every closed subset of `X`) has arbitrarily small open neighborhoods
`U` such that `∂ U` has small inductive dimension `≤ n - 1`"*, omitting *"(large)"* on the second
occurrence and leaving the `n = -1` empty-set base case implicit. This definition implements the
standard classical Brouwer–Čech large inductive dimension (`Ind(∂ V) ≤ n - 1`). -/
@[expose]
def HasLargeInductiveDimLE (X : Type u) [TopologicalSpace X] : ℕ → Prop
  | 0 =>
    ∀ (K U : Set X), IsClosed K → IsOpen U → K ⊆ U →
      ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ frontier V = ∅
  | n + 1 =>
    ∀ (K U : Set X), IsClosed K → IsOpen U → K ⊆ U →
      ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ HasLargeInductiveDimLE (frontier V) n

/-- Small inductive dimension `ind(X) : WithBot ℕ∞` (taking `⊥` on empty spaces, matching
`coveringDim`, `heytingDim`, and Mathlib's `smallInductiveDimension`). -/
@[expose]
def smallInductiveDim (X : Type u) [TopologicalSpace X] : WithBot ℕ∞ :=
  @ite _ (IsEmpty X) (Classical.propDecidable _) ⊥
    ((sInf (Set.ofPred fun d : ℕ∞ ↦ ∃ n : ℕ, (n : ℕ∞) = d ∧ HasSmallInductiveDimLE X n) : ℕ∞) :
      WithBot ℕ∞)

/-- Large inductive dimension `Ind(X) : WithBot ℕ∞` (taking `⊥` on empty spaces, matching
`coveringDim` and `heytingDim`). -/
@[expose]
def largeInductiveDim (X : Type u) [TopologicalSpace X] : WithBot ℕ∞ :=
  @ite _ (IsEmpty X) (Classical.propDecidable _) ⊥
    ((sInf (Set.ofPred fun d : ℕ∞ ↦ ∃ n : ℕ, (n : ℕ∞) = d ∧ HasLargeInductiveDimLE X n) : ℕ∞) :
      WithBot ℕ∞)

theorem HasSmallInductiveDimLE.of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    HasSmallInductiveDimLE X n := by
  cases n with
  | zero => intro x; exact IsEmpty.elim ‹IsEmpty X› x
  | succ n => intro x; exact IsEmpty.elim ‹IsEmpty X› x

theorem HasLargeInductiveDimLE.of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    HasLargeInductiveDimLE X n := by
  cases n with
  | zero =>
    intro K U _ _ _
    refine ⟨∅, isOpen_empty, ?_, Set.empty_subset _, by simp⟩
    intro x hx; exact IsEmpty.elim ‹IsEmpty X› x
  | succ n =>
    intro K U _ _ _
    refine ⟨∅, isOpen_empty, ?_, Set.empty_subset _, ?_⟩
    · intro x hx; exact IsEmpty.elim ‹IsEmpty X› x
    · have : IsEmpty (frontier (∅ : Set X)) := ⟨fun ⟨x, _⟩ ↦ IsEmpty.elim ‹IsEmpty X› x⟩
      exact HasLargeInductiveDimLE.of_isEmpty n

theorem HasSmallInductiveDimLE.succ {X : Type u} [TopologicalSpace X] {n : ℕ}
    (h : HasSmallInductiveDimLE X n) : HasSmallInductiveDimLE X (n + 1) := by
  induction n generalizing X with
  | zero =>
    intro x U hUo hxU
    obtain ⟨V, hVo, hxV, hVU, hFr⟩ := h x U hUo hxU
    refine ⟨V, hVo, hxV, hVU, ?_⟩
    have : IsEmpty (frontier V) := ⟨fun ⟨y, hy⟩ ↦ by rw [hFr] at hy; exact hy⟩
    exact HasSmallInductiveDimLE.of_isEmpty 0
  | succ n ih =>
    intro x U hUo hxU
    obtain ⟨V, hVo, hxV, hVU, hFr⟩ := h x U hUo hxU
    exact ⟨V, hVo, hxV, hVU, ih hFr⟩

theorem HasSmallInductiveDimLE.mono {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (hmn : m ≤ n) (h : HasSmallInductiveDimLE X m) : HasSmallInductiveDimLE X n := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem HasLargeInductiveDimLE.succ {X : Type u} [TopologicalSpace X] {n : ℕ}
    (h : HasLargeInductiveDimLE X n) : HasLargeInductiveDimLE X (n + 1) := by
  induction n generalizing X with
  | zero =>
    intro K U hKc hUo hKU
    obtain ⟨V, hVo, hKV, hVU, hFr⟩ := h K U hKc hUo hKU
    refine ⟨V, hVo, hKV, hVU, ?_⟩
    have : IsEmpty (frontier V) := ⟨fun ⟨y, hy⟩ ↦ by rw [hFr] at hy; exact hy⟩
    exact HasLargeInductiveDimLE.of_isEmpty 0
  | succ n ih =>
    intro K U hKc hUo hKU
    obtain ⟨V, hVo, hKV, hVU, hFr⟩ := h K U hKc hUo hKU
    exact ⟨V, hVo, hKV, hVU, ih hFr⟩

theorem HasLargeInductiveDimLE.mono {X : Type u} [TopologicalSpace X] {m n : ℕ}
    (hmn : m ≤ n) (h : HasLargeInductiveDimLE X m) : HasLargeInductiveDimLE X n := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Homeomorphism of frontiers induced by a homeomorphism `e : X ≃ₜ Y`. -/
private def frontierHomeomorph {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V : Set X) : frontier V ≃ₜ frontier (e '' V) where
  toFun z := ⟨e z.1, by
    rw [← e.image_frontier]
    exact ⟨z.1, z.2, rfl⟩⟩
  invFun w := by
    rcases w with ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    rw [← e.image_frontier] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem HasSmallInductiveDimLE.of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (h : HasSmallInductiveDimLE X n) (e : X ≃ₜ Y) :
    HasSmallInductiveDimLE Y n := by
  induction n generalizing X Y with
  | zero =>
    intro y U hUo hyU
    obtain ⟨V, hVo, hyV, hVU, hFr⟩ := h (e.symm y) (e ⁻¹' U) (hUo.preimage e.continuous)
      (by simpa using hyU)
    refine ⟨e '' V, e.isOpenMap V hVo, ⟨e.symm y, hyV, e.apply_symm_apply y⟩, ?_, ?_⟩
    · rintro _ ⟨x, hxV, rfl⟩; exact hVU hxV
    · rw [← e.image_frontier, hFr, Set.image_empty]
  | succ n ih =>
    intro y U hUo hyU
    obtain ⟨V, hVo, hyV, hVU, hFr⟩ := h (e.symm y) (e ⁻¹' U) (hUo.preimage e.continuous)
      (by simpa using hyU)
    refine ⟨e '' V, e.isOpenMap V hVo, ⟨e.symm y, hyV, e.apply_symm_apply y⟩, ?_,
      ih hFr (frontierHomeomorph e V)⟩
    rintro _ ⟨x, hxV, rfl⟩; exact hVU hxV

theorem HasLargeInductiveDimLE.of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (h : HasLargeInductiveDimLE X n) (e : X ≃ₜ Y) :
    HasLargeInductiveDimLE Y n := by
  induction n generalizing X Y with
  | zero =>
    intro K U hKc hUo hKU
    obtain ⟨V, hVo, hKV, hVU, hFr⟩ :=
      h (e ⁻¹' K) (e ⁻¹' U) (hKc.preimage e.continuous) (hUo.preimage e.continuous)
        (Set.preimage_mono hKU)
    refine ⟨e '' V, e.isOpenMap V hVo, ?_, ?_, ?_⟩
    · intro y hyK
      exact ⟨e.symm y, hKV (by simpa using hyK), e.apply_symm_apply y⟩
    · rintro _ ⟨x, hxV, rfl⟩; exact hVU hxV
    · rw [← e.image_frontier, hFr, Set.image_empty]
  | succ n ih =>
    intro K U hKc hUo hKU
    obtain ⟨V, hVo, hKV, hVU, hFr⟩ :=
      h (e ⁻¹' K) (e ⁻¹' U) (hKc.preimage e.continuous) (hUo.preimage e.continuous)
        (Set.preimage_mono hKU)
    refine ⟨e '' V, e.isOpenMap V hVo, ?_, ?_, ih hFr (frontierHomeomorph e V)⟩
    · intro y hyK
      exact ⟨e.symm y, hKV (by simpa using hyK), e.apply_symm_apply y⟩
    · rintro _ ⟨x, hxV, rfl⟩; exact hVU hxV

/-- Small inductive dimension is hereditary to arbitrary subspaces `S : Set X`. -/
theorem HasSmallInductiveDimLE.of_subtype {X : Type u} [TopologicalSpace X] {n : ℕ}
    (h : HasSmallInductiveDimLE X n) (S : Set X) :
    HasSmallInductiveDimLE S n := by
  induction n generalizing X with
  | zero =>
    intro x U hUo hxU
    obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hUo
    have hxW : x.1 ∈ W := by change x ∈ Subtype.val ⁻¹' W; rw [hWEq]; exact hxU
    obtain ⟨V, hVo, hxV, hVW, hFr⟩ := h x.1 W hWo hxW
    let V' : Set S := Subtype.val ⁻¹' V
    refine ⟨V', hVo.preimage continuous_subtype_val, hxV,
      fun y hy ↦ by rw [← hWEq]; exact hVW hy, ?_⟩
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hyFr
    have hValFr : y.1 ∈ frontier V := by
      refine ⟨continuous_subtype_val.closure_preimage_subset V hyFr.1, fun hyInt ↦ ?_⟩
      have : y ∈ interior V' := by
        rw [(hVo.preimage continuous_subtype_val).interior_eq]
        exact interior_subset (s := V) hyInt
      exact hyFr.2 this
    rw [hFr] at hValFr
    exact hValFr
  | succ n ih =>
    intro x U hUo hxU
    obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hUo
    have hxW : x.1 ∈ W := by change x ∈ Subtype.val ⁻¹' W; rw [hWEq]; exact hxU
    obtain ⟨V, hVo, hxV, hVW, hFr⟩ := h x.1 W hWo hxW
    let V' : Set S := Subtype.val ⁻¹' V
    refine ⟨V', hVo.preimage continuous_subtype_val, hxV,
      fun y hy ↦ by rw [← hWEq]; exact hVW hy, ?_⟩
    -- `frontier V'` embeds as a subspace of `frontier V`:
    have hFrSub : ∀ y ∈ frontier V', y.1 ∈ frontier V := by
      intro y hyFr
      refine ⟨continuous_subtype_val.closure_preimage_subset V hyFr.1, fun hyInt ↦ ?_⟩
      have : y ∈ interior V' := by
        rw [(hVo.preimage continuous_subtype_val).interior_eq]
        exact interior_subset (s := V) hyInt
      exact hyFr.2 this
    let T : Set (frontier V) := Set.ofPred fun z : frontier V ↦ ∃ y : frontier V', y.1.1 = z.1
    let e : frontier V' ≃ₜ T :=
      { toFun := fun y ↦ ⟨⟨y.1.1, hFrSub y.1 y.2⟩, ⟨y, rfl⟩⟩
        invFun := fun z ↦ z.2.choose
        left_inv := fun y ↦ by
          apply Subtype.ext; apply Subtype.ext
          exact (Exists.choose_spec (⟨y, rfl⟩ : ∃ y' : frontier V', y'.1.1 = y.1.1))
        right_inv := fun z ↦ Subtype.ext (Subtype.ext z.2.choose_spec)
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun := by
          rw [continuous_induced_rng, continuous_induced_rng]
          have hEq : (fun z : T ↦ (z.2.choose : frontier V').1.1) = fun z : T ↦ z.1.1 :=
            funext fun z ↦ z.2.choose_spec
          change Continuous (fun z : T ↦ (z.2.choose : frontier V').1.1)
          rw [hEq]
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact (ih hFr T).of_homeomorph e.symm

/-- Large inductive dimension is hereditary to closed subspaces `S : Set X`. -/
theorem HasLargeInductiveDimLE.of_isClosed {X : Type u} [TopologicalSpace X] {n : ℕ}
    (h : HasLargeInductiveDimLE X n) {S : Set X} (hSc : IsClosed S) :
    HasLargeInductiveDimLE S n := by
  induction n generalizing X with
  | zero =>
    intro K U hKc hUo hKU
    obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hUo
    let KX : Set X := Subtype.val '' K
    have hKXc : IsClosed KX := hSc.isClosedEmbedding_subtypeVal.isClosedMap _ hKc
    have hKXW : KX ⊆ W := by
      rintro _ ⟨y, hyK, rfl⟩
      have : y ∈ Subtype.val ⁻¹' W := hWEq ▸ hKU hyK
      exact this
    obtain ⟨V, hVo, hKXV, hVW, hFr⟩ := h KX W hKXc hWo hKXW
    let V' : Set S := Subtype.val ⁻¹' V
    refine ⟨V', hVo.preimage continuous_subtype_val,
      fun y hyK ↦ hKXV ⟨y, hyK, rfl⟩,
      fun y hyV ↦ by rw [← hWEq]; exact hVW hyV, ?_⟩
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hyFr
    have hValFr : y.1 ∈ frontier V :=
      ⟨continuous_subtype_val.closure_preimage_subset V hyFr.1, fun hyInt ↦
        hyFr.2 (by rw [(hVo.preimage continuous_subtype_val).interior_eq]; exact interior_subset (s := V) hyInt)⟩
    rw [hFr] at hValFr
    exact hValFr
  | succ n ih =>
    intro K U hKc hUo hKU
    obtain ⟨W, hWo, hWEq⟩ := isOpen_induced_iff.mp hUo
    let KX : Set X := Subtype.val '' K
    have hKXc : IsClosed KX := hSc.isClosedEmbedding_subtypeVal.isClosedMap _ hKc
    have hKXW : KX ⊆ W := by
      rintro _ ⟨y, hyK, rfl⟩
      have : y ∈ Subtype.val ⁻¹' W := hWEq ▸ hKU hyK
      exact this
    obtain ⟨V, hVo, hKXV, hVW, hFr⟩ := h KX W hKXc hWo hKXW
    let V' : Set S := Subtype.val ⁻¹' V
    refine ⟨V', hVo.preimage continuous_subtype_val,
      fun y hyK ↦ hKXV ⟨y, hyK, rfl⟩,
      fun y hyV ↦ by rw [← hWEq]; exact hVW hyV, ?_⟩
    have hFrSub : ∀ y ∈ frontier V', y.1 ∈ frontier V := fun y hyFr ↦
      ⟨continuous_subtype_val.closure_preimage_subset V hyFr.1, fun hyInt ↦
        hyFr.2 (by rw [(hVo.preimage continuous_subtype_val).interior_eq]; exact interior_subset (s := V) hyInt)⟩
    -- `frontier V'` embeds as a CLOSED subspace of `frontier V` because `S` is closed in `X`!
    let T : Set (frontier V) := Subtype.val ⁻¹' ((Subtype.val : S → X) '' frontier V')
    have hTc : IsClosed T :=
      (hSc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_frontier).preimage
        continuous_subtype_val
    let e : frontier V' ≃ₜ T :=
      { toFun := fun y ↦ ⟨⟨y.1.1, hFrSub y.1 y.2⟩, ⟨y.1, y.2, rfl⟩⟩
        invFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
        left_inv := fun y ↦ by
          apply Subtype.ext; apply Subtype.ext
          exact (Exists.choose_spec (⟨y.1, y.2, rfl⟩ : ∃ x : S, x ∈ frontier V' ∧ x.1 = y.1.1)).2
        right_inv := fun z ↦ Subtype.ext (Subtype.ext z.2.choose_spec.2)
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun := by
          rw [continuous_induced_rng, continuous_induced_rng]
          have hEq : (fun z : T ↦ (z.2.choose : S).1) = fun z : T ↦ z.1.1 :=
            funext fun z ↦ z.2.choose_spec.2
          change Continuous (fun z : T ↦ (z.2.choose : S).1)
          rw [hEq]
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact (ih hFr hTc).of_homeomorph e.symm

theorem smallInductiveDim_eq_bot_iff (X : Type u) [TopologicalSpace X] :
    smallInductiveDim X = ⊥ ↔ IsEmpty X := by
  unfold smallInductiveDim
  split_ifs with hE
  · simp [hE]
  · simp [hE]

theorem largeInductiveDim_eq_bot_iff (X : Type u) [TopologicalSpace X] :
    largeInductiveDim X = ⊥ ↔ IsEmpty X := by
  unfold largeInductiveDim
  split_ifs with hE
  · simp [hE]
  · simp [hE]

theorem smallInductiveDim_le_nat_iff (X : Type u) [TopologicalSpace X] (n : ℕ) :
    smallInductiveDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) ↔ HasSmallInductiveDimLE X n := by
  unfold smallInductiveDim
  split_ifs with hE
  · exact ⟨fun _ ↦ HasSmallInductiveDimLE.of_isEmpty n, fun _ ↦ bot_le⟩
  · rw [WithBot.coe_le_coe]
    constructor
    · intro hle
      by_contra hNot
      have hLB : ∀ d ∈ Set.ofPred (fun d : ℕ∞ ↦ ∃ k : ℕ, (k : ℕ∞) = d ∧ HasSmallInductiveDimLE X k),
          ((n + 1 : ℕ) : ℕ∞) ≤ d := by
        rintro d ⟨k, rfl, hk⟩
        have hlt : n < k := by
          by_contra hge
          exact hNot (hk.mono (Nat.le_of_not_lt hge))
        exact_mod_cast hlt
      have hGe : ((n + 1 : ℕ) : ℕ∞) ≤
          sInf (Set.ofPred fun d : ℕ∞ ↦ ∃ k : ℕ, (k : ℕ∞) = d ∧ HasSmallInductiveDimLE X k) :=
        le_sInf hLB
      have hContra : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hGe.trans hle
      have : n + 1 ≤ n := by exact_mod_cast hContra
      omega
    · intro h
      exact sInf_le ⟨n, rfl, h⟩

theorem largeInductiveDim_le_nat_iff (X : Type u) [TopologicalSpace X] (n : ℕ) :
    largeInductiveDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) ↔ HasLargeInductiveDimLE X n := by
  unfold largeInductiveDim
  split_ifs with hE
  · exact ⟨fun _ ↦ HasLargeInductiveDimLE.of_isEmpty n, fun _ ↦ bot_le⟩
  · rw [WithBot.coe_le_coe]
    constructor
    · intro hle
      by_contra hNot
      have hLB : ∀ d ∈ Set.ofPred (fun d : ℕ∞ ↦ ∃ k : ℕ, (k : ℕ∞) = d ∧ HasLargeInductiveDimLE X k),
          ((n + 1 : ℕ) : ℕ∞) ≤ d := by
        rintro d ⟨k, rfl, hk⟩
        have hlt : n < k := by
          by_contra hge
          exact hNot (hk.mono (Nat.le_of_not_lt hge))
        exact_mod_cast hlt
      have hGe : ((n + 1 : ℕ) : ℕ∞) ≤
          sInf (Set.ofPred fun d : ℕ∞ ↦ ∃ k : ℕ, (k : ℕ∞) = d ∧ HasLargeInductiveDimLE X k) :=
        le_sInf hLB
      have hContra : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hGe.trans hle
      have : n + 1 ≤ n := by exact_mod_cast hContra
      omega
    · intro h
      exact sInf_le ⟨n, rfl, h⟩

/-- Exact equivalence between `HasSmallInductiveDimLE` and Mathlib's `HasSmallInductiveDimensionLE`. -/
theorem hasSmallInductiveDimLE_iff_mathlib (X : Type u) [TopologicalSpace X] (n : ℕ) :
    HasSmallInductiveDimLE X n ↔ HasSmallInductiveDimensionLE X n := by
  induction n generalizing X with
  | zero =>
    constructor
    · intro h
      let s : Set (Set X) := Set.ofPred fun V : Set X ↦ IsOpen V ∧ frontier V = ∅
      have hs : IsTopologicalBasis s := isTopologicalBasis_of_isOpen_of_nhds
        (fun V hV ↦ hV.1)
        (fun x U hxU hUo ↦ by
          obtain ⟨V, hVo, hxV, hVU, hFr⟩ := h x U hUo hxU
          exact ⟨V, ⟨hVo, hFr⟩, hxV, hVU⟩)
      refine HasSmallInductiveDimensionLT.succ 0 s hs fun V hV ↦ ?_
      rw [hasSmallInductiveDimensionLT_zero_iff]
      exact ⟨fun ⟨y, hy⟩ ↦ by rw [hV.2] at hy; exact hy⟩
    · intro h x U hUo hxU
      cases h with
      | succ _ s hs hFr =>
        obtain ⟨V, hVs, hxV, hVU⟩ := hs.exists_subset_of_mem_open hxU hUo
        have hEmpty : IsEmpty (frontier V) := (hasSmallInductiveDimensionLT_zero_iff).mp (hFr V hVs)
        refine ⟨V, hs.isOpen hVs, hxV, hVU, Set.eq_empty_of_forall_notMem fun y hy ↦ hEmpty.elim ⟨y, hy⟩⟩
  | succ n ih =>
    constructor
    · intro h
      let s : Set (Set X) := Set.ofPred fun V : Set X ↦ IsOpen V ∧ HasSmallInductiveDimLE (frontier V) n
      have hs : IsTopologicalBasis s := isTopologicalBasis_of_isOpen_of_nhds
        (fun V hV ↦ hV.1)
        (fun x U hxU hUo ↦ by
          obtain ⟨V, hVo, hxV, hVU, hFr⟩ := h x U hUo hxU
          exact ⟨V, ⟨hVo, hFr⟩, hxV, hVU⟩)
      exact HasSmallInductiveDimensionLT.succ (n + 1) s hs fun V hV ↦ (ih (frontier V)).mp hV.2
    · intro h x U hUo hxU
      cases h with
      | succ _ s hs hFr =>
        obtain ⟨V, hVs, hxV, hVU⟩ := hs.exists_subset_of_mem_open hxU hUo
        exact ⟨V, hs.isOpen hVs, hxV, hVU, (ih (frontier V)).mpr (hFr V hVs)⟩

/-- Exact equality between `smallInductiveDim` and Mathlib's `smallInductiveDimension`. -/
theorem smallInductiveDim_eq_mathlib (X : Type u) [TopologicalSpace X] :
    smallInductiveDim X = smallInductiveDimension X := by
  have hLe (n : ℕ) :
      smallInductiveDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) ↔
      smallInductiveDimension X ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    rw [smallInductiveDim_le_nat_iff, hasSmallInductiveDimLE_iff_mathlib,
      ← smallInductiveDimension_le_iff]
    rfl
  have hBot : smallInductiveDim X = ⊥ ↔ smallInductiveDimension X = ⊥ := by
    rw [smallInductiveDim_eq_bot_iff, smallInductiveDimension_eq_bot]
  cases ha : smallInductiveDim X with
  | bot => exact (hBot.mp ha).symm
  | coe a =>
    cases hb : smallInductiveDimension X with
    | bot => exact absurd (hBot.mpr hb) (by rw [ha]; exact WithBot.coe_ne_bot)
    | coe b =>
      congr 1
      cases a with
      | top =>
        cases b with
        | top => rfl
        | coe m =>
          have hm : smallInductiveDim X ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
            (hLe m).mpr (by rw [hb])
          rw [ha, WithBot.coe_le_coe] at hm
          exact absurd hm (not_le_of_gt (WithTop.coe_lt_top m))
      | coe k =>
        cases b with
        | top =>
          have hk : smallInductiveDimension X ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
            (hLe k).mp (by rw [ha])
          rw [hb, WithBot.coe_le_coe] at hk
          exact absurd hk (not_le_of_gt (WithTop.coe_lt_top k))
        | coe m =>
          have hkm : k ≤ m := by
            have h1 : smallInductiveDim X ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
              (hLe m).mpr (by rw [hb])
            rw [ha, WithBot.coe_le_coe] at h1
            exact_mod_cast h1
          have hmk : m ≤ k := by
            have h2 : smallInductiveDimension X ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
              (hLe k).mp (by rw [ha])
            rw [hb, WithBot.coe_le_coe] at h2
            exact_mod_cast h2
          exact congrArg (Nat.cast : ℕ → ℕ∞) (le_antisymm hkm hmk)

/-- **HTT Remark 7.2.3.4 (`ind ≤ Ind`).** In every `T1Space X`, large inductive dimension bounds
small inductive dimension: `HasLargeInductiveDimLE X n → HasSmallInductiveDimLE X n`. -/
theorem HasLargeInductiveDimLE.hasSmallInductiveDimLE {X : Type u} [TopologicalSpace X]
    [T1Space X] {n : ℕ} (h : HasLargeInductiveDimLE X n) :
    HasSmallInductiveDimLE X n := by
  induction n generalizing X with
  | zero =>
    intro x U hUo hxU
    obtain ⟨V, hVo, hSub, hVU, hFr⟩ := h {x} U isClosed_singleton hUo (Set.singleton_subset_iff.mpr hxU)
    exact ⟨V, hVo, hSub rfl, hVU, hFr⟩
  | succ n ih =>
    intro x U hUo hxU
    obtain ⟨V, hVo, hSub, hVU, hFr⟩ := h {x} U isClosed_singleton hUo (Set.singleton_subset_iff.mpr hxU)
    exact ⟨V, hVo, hSub rfl, hVU, ih hFr⟩

theorem smallInductiveDim_le_largeInductiveDim (X : Type u) [TopologicalSpace X] [T1Space X] :
    smallInductiveDim X ≤ largeInductiveDim X := by
  by_cases hE : IsEmpty X
  · rw [(smallInductiveDim_eq_bot_iff X).mpr hE]; exact bot_le
  · unfold smallInductiveDim largeInductiveDim
    simp only [hE, ↓reduceIte, WithBot.coe_le_coe]
    refine le_sInf ?_
    rintro d ⟨n, rfl, hn⟩
    exact sInf_le ⟨n, rfl, hn.hasSmallInductiveDimLE⟩

/-- **HTT Remark 7.2.3.4 (`dim ≤ Ind`, normal spaces).** For every normal space `X`, large
inductive dimension bounds finite covering dimension:
`HasLargeInductiveDimLE X n → HasFiniteCoveringDimLE X n`. -/
theorem HasLargeInductiveDimLE.hasFiniteCoveringDimLE {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {n : ℕ} (h : HasLargeInductiveDimLE X n) :
    HasFiniteCoveringDimLE X n := by
  induction n generalizing X with
  | zero =>
    rw [hasFiniteCoveringDimLE_iff_fintype.{u, 0}]
    intro ι _ U hUo hUCov
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let UFin : Fin (Fintype.card ι) → Set X := fun k ↦ U (e.symm k)
    have hUFinO (k : Fin (Fintype.card ι)) : IsOpen (UFin k) := hUo (e.symm k)
    have hUFinCov : (⋃ k, UFin k) = Set.univ := by
      ext x; simp only [UFin, Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i, U i := by rw [hUCov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨e i, by simpa using hi⟩
    obtain ⟨F, hFCov, hFc, hFSub⟩ :=
      exists_iUnion_eq_closed_subset hUFinO (fun _ ↦ Set.toFinite _) hUFinCov
    have hClopen (k : Fin (Fintype.card ι)) :
        ∃ C : Set X, IsClopen C ∧ F k ⊆ C ∧ C ⊆ UFin k := by
      obtain ⟨C, hCo, hFC, hCU, hFr⟩ := h (F k) (UFin k) (hFc k) (hUFinO k) (hFSub k)
      have hCc : IsClosed C := by
        rw [← closure_subset_iff_isClosed]
        intro x hxCl
        by_contra hxC
        have hxNotInt : x ∉ interior C := fun hInt ↦ hxC (interior_subset hInt)
        have : x ∈ frontier C := ⟨hxCl, hxNotInt⟩
        rw [hFr] at this
        exact this
      exact ⟨C, ⟨hCc, hCo⟩, hFC, hCU⟩
    choose C hCClopen hFC hCU using hClopen
    -- Disjointify `VFin k := C k \ ⋃ j < k, C j`:
    let VFin (k : Fin (Fintype.card ι)) : Set X := C k \ ⋃ (j : Fin (Fintype.card ι)) (_ : j < k), C j
    refine ⟨fun i ↦ VFin (e i), ?_, ?_, ?_, ?_⟩
    · intro i
      exact (hCClopen (e i)).2.sdiff
        (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ (hCClopen j).1)
    · apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      have hEx : ∃ k : ℕ, ∃ hk : k < Fintype.card ι, x ∈ C ⟨k, hk⟩ := by
        have hx : x ∈ ⋃ k, F k := by rw [hFCov]; trivial
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        exact ⟨k.1, k.isLt, hFC k hk⟩
      classical
      let k₀ := Nat.find hEx
      obtain ⟨hk₀, hxC⟩ := Nat.find_spec hEx
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨k₀, hk₀⟩, ?_⟩
      simp only [Equiv.apply_symm_apply, VFin, Set.mem_sdiff, Set.mem_iUnion, not_exists]
      refine ⟨hxC, fun j hj hxCj ↦ ?_⟩
      exact Nat.find_min hEx hj ⟨j.isLt, hxCj⟩
    · intro i
      exact Set.sdiff_subset.trans (by simpa [UFin] using hCU (e i))
    · rw [hasCoverOrderLE_iff_forall_notMem]
      intro x f hfInj hx
      have h0 : x ∈ VFin (e (f 0)) := hx 0
      have h1 : x ∈ VFin (e (f 1)) := hx 1
      have hne : e (f 0) ≠ e (f 1) := fun hEq ↦ by
        have := hfInj (e.injective hEq)
        exact absurd this (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1.2 (Set.mem_iUnion₂.mpr ⟨e (f 0), hlt, h0.1⟩)
      · exact h0.2 (Set.mem_iUnion₂.mpr ⟨e (f 1), hgt, h1.1⟩)
  | succ n ih =>
    rw [hasFiniteCoveringDimLE_iff_fintype.{u, 0}]
    intro ι _ U hUo hUCov
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let UFin : Fin (Fintype.card ι) → Set X := fun k ↦ U (e.symm k)
    have hUFinO (k : Fin (Fintype.card ι)) : IsOpen (UFin k) := hUo (e.symm k)
    have hUFinCov : (⋃ k, UFin k) = Set.univ := by
      ext x; simp only [UFin, Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i, U i := by rw [hUCov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨e i, by simpa using hi⟩
    -- Step 1: Shrink `UFin` to closed `F k`, then pick open `W k` with `Ind (frontier (W k)) ≤ n`:
    obtain ⟨F, hFCov, hFc, hFSub⟩ :=
      exists_iUnion_eq_closed_subset hUFinO (fun _ ↦ Set.toFinite _) hUFinCov
    have hWEx (k : Fin (Fintype.card ι)) :
        ∃ W : Set X, IsOpen W ∧ F k ⊆ W ∧ W ⊆ UFin k ∧ HasLargeInductiveDimLE (frontier W) n :=
      h (F k) (UFin k) (hFc k) (hUFinO k) (hFSub k)
    choose W hWo hFW hWU hWFr using hWEx
    -- Step 2: By IH + finite closed sum theorem, `B := ⋃ k, frontier (W k)` has `dim ≤ n`:
    have hFrDim (k : Fin (Fintype.card ι)) : HasFiniteCoveringDimLE (frontier (W k)) n := by
      have : NormalSpace (frontier (W k)) := isClosed_frontier.isClosedEmbedding_subtypeVal.normalSpace
      exact ih (hWFr k)
    let B : Set X := ⋃ k ∈ (Finset.univ : Finset (Fin (Fintype.card ι))), frontier (W k)
    have hBc : IsClosed B := isClosed_biUnion_finset fun _ _ ↦ isClosed_frontier
    have hBDim : HasFiniteCoveringDimLE B n :=
      HasFiniteCoveringDimLE.iUnion_finset_isClosed Finset.univ (fun k ↦ frontier (W k))
        (fun _ _ ↦ isClosed_frontier) (fun k _ ↦ hFrDim k)
    -- Step 3: Refine `UFin` on `B`, shrink to closed sets in `X`, and swell to open `G k` of order `≤ n + 1`:
    obtain ⟨VB, hVBo, hVBCov, hVBSub, hVBOrd⟩ :=
      (hasFiniteCoveringDimLE_iff_fintype.mp hBDim) (Fin (Fintype.card ι))
        (fun k ↦ (Subtype.val : B → X) ⁻¹' UFin k)
        (fun k ↦ (hUFinO k).preimage continuous_subtype_val)
        (by ext ⟨x, _⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
            have : x ∈ ⋃ k, UFin k := by rw [hUFinCov]; trivial
            exact Set.mem_iUnion.mp this)
    have : NormalSpace B := hBc.isClosedEmbedding_subtypeVal.normalSpace
    obtain ⟨KB, hKBCov, hKBc, hKBSub⟩ :=
      exists_iUnion_eq_closed_subset hVBo (fun _ ↦ Set.toFinite _) hVBCov
    let K : Fin (Fintype.card ι) → Set X := fun k ↦ (Subtype.val : B → X) '' KB k
    have hKc (k : Fin (Fintype.card ι)) : IsClosed (K k) :=
      hBc.isClosedEmbedding_subtypeVal.isClosedMap _ (hKBc k)
    have hKU (k : Fin (Fintype.card ι)) : K k ⊆ UFin k := by
      rintro _ ⟨y, hyK, rfl⟩
      exact hVBSub k (hKBSub k hyK)
    have hKOrd : HasCoverOrderLE K n := by
      rw [hasCoverOrderLE_iff_forall_notMem]
      intro x f hfInj hx
      have hxB : x ∈ B := by obtain ⟨⟨y, hyB⟩, _, rfl⟩ := hx 0; exact hyB
      refine (hasCoverOrderLE_iff_forall_notMem.mp hVBOrd ⟨x, hxB⟩ f hfInj) fun r ↦ ?_
      obtain ⟨⟨y, hyB'⟩, hyK, hEq⟩ := hx r
      have hSub : (⟨y, hyB'⟩ : B) = ⟨x, hxB⟩ := Subtype.ext hEq
      exact hKBSub (f r) (hSub ▸ hyK)
    obtain ⟨G, hGo, hKG, hGCl, hGOrd⟩ :=
      exists_isOpen_swelling_hasCoverOrderLE K UFin hKc hUFinO hKU hKOrd
    have hGOrdOpen : HasCoverOrderLE G n := hGOrd.subset fun _ ↦ subset_closure
    have hBG : B ⊆ ⋃ k, G k := by
      intro x hxB
      have hxK : (⟨x, hxB⟩ : B) ∈ ⋃ k, KB k := by rw [hKBCov]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxK
      exact Set.mem_iUnion.mpr ⟨k, hKG k ⟨⟨x, hxB⟩, hk, rfl⟩⟩
    -- Step 4: Pairwise disjoint open `D k := W k \ ⋃ j < k, closure (W j)` cover `X \ B`:
    let D (k : Fin (Fintype.card ι)) : Set X :=
      W k \ ⋃ (j : Fin (Fintype.card ι)) (_ : j < k), closure (W j)
    have hDo (k : Fin (Fintype.card ι)) : IsOpen (D k) :=
      (hWo k).sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    have hDDisj : ∀ k₁ k₂ : Fin (Fintype.card ι), k₁ ≠ k₂ → Disjoint (D k₁) (D k₂) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx2.2 (Set.mem_iUnion₂.mpr ⟨k₁, hlt, subset_closure hx1.1⟩)
      · exact hx1.2 (Set.mem_iUnion₂.mpr ⟨k₂, hgt, subset_closure hx2.1⟩)
    -- Step 5: Combine `E k := D k ∪ G k`: at most 1 from `D` + at most `n + 1` from `G` = `n + 2`!
    let E (k : Fin (Fintype.card ι)) : Set X := D k ∪ G k
    refine ⟨fun i ↦ E (e i), fun i ↦ (hDo (e i)).union (hGo (e i)), ?_, ?_, ?_⟩
    · apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      by_cases hxB : x ∈ B
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hBG hxB)
        exact Set.mem_iUnion.mpr ⟨e.symm k, by simpa [E] using Or.inr hk⟩
      · have hEx : ∃ k : ℕ, ∃ hk : k < Fintype.card ι, x ∈ closure (W ⟨k, hk⟩) := by
          have hxF : x ∈ ⋃ k, F k := by rw [hFCov]; trivial
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxF
          exact ⟨k.1, k.isLt, subset_closure (hFW k hk)⟩
        classical
        let k₀ := Nat.find hEx
        obtain ⟨hk₀, hxCl⟩ := Nat.find_spec hEx
        have hxW : x ∈ W ⟨k₀, hk₀⟩ := by
          by_contra hxNotW
          have hxNotInt : x ∉ interior (W ⟨k₀, hk₀⟩) := fun hInt ↦ hxNotW (interior_subset hInt)
          exact hxB (Set.mem_iUnion₂.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_univ _, hxCl, hxNotInt⟩)
        have hxD : x ∈ D ⟨k₀, hk₀⟩ := by
          refine ⟨hxW, ?_⟩
          simp only [Set.mem_iUnion, not_exists]
          intro j hj hxCj
          exact Nat.find_min hEx hj ⟨j.isLt, hxCj⟩
        exact Set.mem_iUnion.mpr ⟨e.symm ⟨k₀, hk₀⟩, by simpa [E] using Or.inl hxD⟩
    · intro i
      exact Set.union_subset
        (Set.sdiff_subset.trans (by simpa [UFin] using hWU (e i)))
        (subset_closure.trans (by simpa [UFin] using hGCl (e i)))
    · rw [hasCoverOrderLE_iff_forall_notMem]
      intro x f hfInj hx
      -- At most one `r : Fin (n + 3)` can satisfy `x ∈ D (e (f r))`:
      by_cases hHitD : ∃ r₀ : Fin (n + 3), x ∈ D (e (f r₀))
      · obtain ⟨r₀, hr₀⟩ := hHitD
        let g : Fin (n + 2) → Fin (Fintype.card ι) := fun r ↦ e (f (r₀.succAbove r))
        have hgInj : Function.Injective g :=
          e.injective.comp (hfInj.comp (Fin.succAbove_right_injective))
        refine (hasCoverOrderLE_iff_forall_notMem.mp hGOrdOpen x g hgInj) fun r ↦ ?_
        rcases hx (r₀.succAbove r) with hxD | hxG
        · have hne : e (f (r₀.succAbove r)) ≠ e (f r₀) :=
            fun hEq ↦ Fin.succAbove_ne r₀ r (hfInj (e.injective hEq))
          exact (Set.disjoint_left.mp (hDDisj _ _ hne) hxD hr₀).elim
        · exact hxG
      · push Not at hHitD
        let g : Fin (n + 2) → Fin (Fintype.card ι) := fun r ↦ e (f r.castSucc)
        have hgInj : Function.Injective g :=
          e.injective.comp (hfInj.comp (Fin.castSucc_injective (n + 2)))
        refine (hasCoverOrderLE_iff_forall_notMem.mp hGOrdOpen x g hgInj) fun r ↦ ?_
        exact (hx r.castSucc).resolve_left (hHitD r.castSucc)

/-- **HTT Remark 7.2.3.4 (`dim ≤ Ind`, paracompact normal spaces).** For every paracompact normal
(in particular paracompact Hausdorff) space `X`, `HasLargeInductiveDimLE X n → HasCoveringDimLE X n`. -/
theorem HasLargeInductiveDimLE.hasCoveringDimLE {X : Type u} [TopologicalSpace X]
    [ParacompactSpace X] [NormalSpace X] {n : ℕ} (h : HasLargeInductiveDimLE X n) :
    HasCoveringDimLE X n :=
  (hasCoveringDimLE_iff_hasFiniteCoveringDimLE).2 h.hasFiniteCoveringDimLE

theorem coveringDim_le_largeInductiveDim (X : Type u) [TopologicalSpace X]
    [ParacompactSpace X] [NormalSpace X] :
    coveringDim X ≤ largeInductiveDim X := by
  by_cases hE : IsEmpty X
  · rw [(coveringDim_eq_bot_iff X).mpr hE]; exact bot_le
  · unfold largeInductiveDim
    simp only [hE, ↓reduceIte]
    cases hCov : coveringDim X with
    | bot => exact bot_le
    | coe d =>
      rw [WithBot.coe_le_coe]
      refine le_sInf ?_
      rintro d' ⟨n, rfl, hn⟩
      have hle : coveringDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
        (coveringDim_le_nat_iff X n).mpr hn.hasCoveringDimLE
      rw [hCov] at hle
      exact WithBot.coe_le_coe.mp hle

/-- **0-dimensional equivalence `dim = 0 ↔ Ind = 0` for all normal spaces.** In any `NormalSpace X`,
`HasFiniteCoveringDimLE X 0 ↔ HasLargeInductiveDimLE X 0`. -/
theorem hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero (X : Type u)
    [TopologicalSpace X] [NormalSpace X] :
    HasFiniteCoveringDimLE X 0 ↔ HasLargeInductiveDimLE X 0 := by
  refine ⟨fun hDim K U hKc hUo hKU ↦ ?_, fun hInd ↦ hInd.hasFiniteCoveringDimLE⟩
  -- Apply `HasFiniteCoveringDimLE X 0` to the 2-set open cover `{U, Kᶜ}`:
  let cov : Bool → Set X := fun b ↦ if b then U else Kᶜ
  have hCovOpen : ∀ b, IsOpen (cov b) := fun b ↦ by cases b <;> [exact hKc.isOpen_compl; exact hUo]
  have hCovUniv : (⋃ b, cov b) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hxK : x ∈ K
    · exact Set.mem_iUnion.mpr ⟨true, hKU hxK⟩
    · exact Set.mem_iUnion.mpr ⟨false, hxK⟩
  obtain ⟨V, hVo, hVCov, hVSub, hVOrd⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.{u, 0}.mp hDim) Bool cov hCovOpen hCovUniv
  have hDisj : Disjoint (V true) (V false) := by
    rw [Set.disjoint_left]
    intro x hxT hxF
    let f : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
    have hfInj : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
    refine (hasCoverOrderLE_iff_forall_notMem.mp hVOrd x f hfInj) fun r ↦ ?_
    fin_cases r <;> assumption
  have hClosedT : IsClosed (V true) := by
    have hEq : V true = (V false)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff]
      constructor
      · intro hxT hxF; exact Set.disjoint_left.mp hDisj hxT hxF
      · intro hxNotF
        have hx : x ∈ ⋃ b, V b := by rw [hVCov]; trivial
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
        cases b
        · exact (hxNotF hb).elim
        · exact hb
    rw [hEq]
    exact (hVo false).isClosed_compl
  refine ⟨V true, hVo true, fun x hxK ↦ ?_, hVSub true, ?_⟩
  · have hx : x ∈ ⋃ b, V b := by rw [hVCov]; trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    cases b
    · exact (hVSub false hb hxK).elim
    · exact hb
  · rw [frontier, hClosedT.closure_eq, (hVo true).interior_eq, Set.sdiff_self]

/-- **0-dimensional equivalence `ind = 0 ↔ Ind = 0` for Lindelöf `T1` spaces** (in particular for
every separable metrizable space). -/
theorem hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof (X : Type u)
    [TopologicalSpace X] [T1Space X] [LindelofSpace X] :
    HasSmallInductiveDimLE X 0 ↔ HasLargeInductiveDimLE X 0 := by
  refine ⟨fun hSmall K U hKc hUo hKU ↦ ?_, fun hLarge ↦ hLarge.hasSmallInductiveDimLE⟩
  -- For every `x : X`, pick a clopen neighborhood contained in `U` (if `x ∈ K`) or `Kᶜ` (if `x ∉ K`):
  have hEach (x : X) : ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ (C ⊆ U ∨ C ⊆ Kᶜ) := by
    by_cases hxK : x ∈ K
    · obtain ⟨C, hCo, hxC, hCU, hFr⟩ := hSmall x U hUo (hKU hxK)
      have hCc : IsClosed C := by
        rw [← closure_subset_iff_isClosed]
        intro y hyCl
        by_contra hyC
        have : y ∈ frontier C := ⟨hyCl, fun hInt ↦ hyC (interior_subset hInt)⟩
        rw [hFr] at this
        exact this
      exact ⟨C, ⟨hCc, hCo⟩, hxC, Or.inl hCU⟩
    · obtain ⟨C, hCo, hxC, hCK, hFr⟩ := hSmall x Kᶜ hKc.isOpen_compl hxK
      have hCc : IsClosed C := by
        rw [← closure_subset_iff_isClosed]
        intro y hyCl
        by_contra hyC
        have : y ∈ frontier C := ⟨hyCl, fun hInt ↦ hyC (interior_subset hInt)⟩
        rw [hFr] at this
        exact this
      exact ⟨C, ⟨hCc, hCo⟩, hxC, Or.inr hCK⟩
  choose C hCClopen hxC hCSub using hEach
  obtain ⟨s, hsCount, hsCov⟩ := isLindelof_univ.elim_countable_subcover C
    (fun x ↦ (hCClopen x).2) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxC x⟩)
  by_cases hsE : s = ∅
  · subst hsE
    have hXEmpty : IsEmpty X := ⟨fun x ↦ by have := hsCov (Set.mem_univ x); simp at this⟩
    exact HasLargeInductiveDimLE.of_isEmpty 0 K U hKc hUo hKU
  · obtain ⟨g, hgSurj⟩ := hsCount.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hsE)
    -- Disjointify `E m := C (g m) \ ⋃ j < m, C (g j)`:
    let E (m : ℕ) : Set X := C (g m) \ ⋃ (j : Fin m), C (g j.1)
    have hEClopen (m : ℕ) : IsClopen (E m) := by
      have hPrev : IsClopen (⋃ (j : Fin m), C (g j.1)) :=
        ⟨isClosed_iUnion_of_finite fun j ↦ (hCClopen (g j.1)).1,
         isOpen_iUnion fun j ↦ (hCClopen (g j.1)).2⟩
      exact (hCClopen (g m)).diff hPrev
    have hECov : (⋃ m : ℕ, E m) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      have hEx : ∃ m : ℕ, x ∈ C (g m) := by
        obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ x))
        rw [hgSurj] at hys
        obtain ⟨m, rfl⟩ := hys
        exact ⟨m, hxy⟩
      classical
      let m₀ := Nat.find hEx
      refine Set.mem_iUnion.mpr ⟨m₀, Nat.find_spec hEx, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j
      exact Nat.find_min hEx j.isLt
    have hEDisj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (E m₁) (E m₂) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx2.2 (Set.mem_iUnion.mpr ⟨⟨m₁, hlt⟩, hx1.1⟩)
      · exact hx1.2 (Set.mem_iUnion.mpr ⟨⟨m₂, hgt⟩, hx2.1⟩)
    classical
    let V : Set X := ⋃ (m : ℕ) (_ : E m ⊆ U), E m
    let W : Set X := ⋃ (m : ℕ) (_ : ¬ E m ⊆ U), E m
    have hVo : IsOpen V := isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (hEClopen m).2
    have hWo : IsOpen W := isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (hEClopen m).2
    have hVCompl : Vᶜ = W := by
      ext x
      simp only [V, W, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro hNotV
        have hx : x ∈ ⋃ m, E m := by rw [hECov]; trivial
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
        exact ⟨m, fun hSub ↦ hNotV m hSub hxm, hxm⟩
      · rintro ⟨m₁, hNotSub, hx1⟩ m₂ hSub hx2
        have hEq : m₁ = m₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hEDisj m₁ m₂ hne) hx1 hx2
        exact hNotSub (hEq ▸ hSub)
    have hVc : IsClosed V := by rw [← isOpen_compl_iff, hVCompl]; exact hWo
    refine ⟨V, hVo, fun x hxK ↦ ?_, Set.iUnion₂_subset fun _ h ↦ h, ?_⟩
    · have hx : x ∈ ⋃ m, E m := by rw [hECov]; trivial
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
      rcases hCSub (g m) with hSubU | hSubKc
      · exact Set.mem_iUnion₂.mpr ⟨m, Set.sdiff_subset.trans hSubU, hxm⟩
      · exact (hSubKc hxm.1 hxK).elim
    · rw [frontier, hVc.closure_eq, hVo.interior_eq, Set.sdiff_self]

/-- **HTT Remark 7.2.3.4 (0-dimensional coincidence for all separable metrizable spaces).** For
every separable metrizable space `X` (not necessarily compact), `HasCoveringDimLE X 0`,
`HasSmallInductiveDimLE X 0`, and `HasLargeInductiveDimLE X 0` are all equivalent. -/
theorem hasCoveringDimLE_zero_tfae_separable_metrizable (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X] :
    List.TFAE
      [ HasCoveringDimLE X 0
      , HasSmallInductiveDimLE X 0
      , HasLargeInductiveDimLE X 0 ] := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  tfae_have 1 ↔ 3 := by
    rw [hasCoveringDimLE_iff_hasFiniteCoveringDimLE,
      hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero]
  tfae_have 2 ↔ 3 := hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof X
  tfae_finish

/-- **HTT Remark 7.2.3.4 (0-dimensional coincidence for compact Hausdorff spaces).** For every
compact Hausdorff space `X`, the following four conditions are equivalent:
1. `HasCoveringDimLE X 0`,
2. `HasSmallInductiveDimLE X 0`,
3. `HasLargeInductiveDimLE X 0`,
4. `TotallyDisconnectedSpace X`. -/
theorem hasCoveringDimLE_zero_tfae_compact_t2 (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    List.TFAE
      [ HasCoveringDimLE X 0
      , HasSmallInductiveDimLE X 0
      , HasLargeInductiveDimLE X 0
      , TotallyDisconnectedSpace X ] := by
  tfae_have 1 → 4 := by
    intro hDim
    refine ⟨fun s hs hConn x hx y hy ↦ ?_⟩
    by_contra hne
    -- 2-set open cover `{ {y}ᶜ, {x}ᶜ }` of `X`:
    let U : Bool → Set X := fun b ↦ if b then ({y} : Set X)ᶜ else ({x} : Set X)ᶜ
    have hUo : ∀ b, IsOpen (U b) := fun b ↦ by
      cases b <;> exact isClosed_singleton.isOpen_compl
    have hUCov : (⋃ b, U b) = Set.univ := by
      ext z
      simp only [U, Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hzy : z = y
      · exact ⟨false, by simpa [hzy] using Ne.symm hne⟩
      · exact ⟨true, by simpa using hzy⟩
    obtain ⟨V, hVo, hVCov, hVSub, hVOrd⟩ :=
      (hasFiniteCoveringDimLE_iff_fintype.{u, 0}.mp hDim.toFinite) Bool U hUo hUCov
    have hDisj : Disjoint (V true) (V false) := by
      rw [Set.disjoint_left]
      intro z hzT hzF
      let f : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
      have hfInj : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
      refine (hasCoverOrderLE_iff_forall_notMem.mp hVOrd z f hfInj) fun r ↦ ?_
      fin_cases r
      · exact hzT
      · exact hzF
    have hCov2 : s ⊆ V true ∪ V false := fun z _ ↦ by
      have : z ∈ ⋃ b, V b := by rw [hVCov]; trivial
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp this
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    have hxT : x ∈ V true := by
      rcases hCov2 hx with h1 | h2
      · exact h1
      · exact absurd rfl (hVSub false h2)
    have hyF : y ∈ V false := by
      rcases hCov2 hy with h1 | h2
      · exact absurd rfl (hVSub true h1)
      · exact h2
    have hPre := hConn (V true) (V false) (hVo true) (hVo false) hCov2
      ⟨x, hx, hxT⟩ ⟨y, hy, hyF⟩
    obtain ⟨z, _, hzT, hzF⟩ := hPre
    exact Set.disjoint_left.mp hDisj hzT hzF
  tfae_have 4 → 3 := by
    intro _ K U hKc hUo hKU
    obtain ⟨V, hVClopen, hKV, hVU⟩ := exists_clopen_of_closed_subset_open hKc hUo hKU
    refine ⟨V, hVClopen.2, hKV, hVU, ?_⟩
    rw [frontier, hVClopen.1.closure_eq, hVClopen.2.interior_eq, Set.sdiff_self]
  tfae_have 3 → 2 := fun h ↦ h.hasSmallInductiveDimLE
  tfae_have 2 → 4 := by
    intro hInd
    refine ⟨fun s hs hConn x hx y hy ↦ ?_⟩
    by_contra hne
    obtain ⟨V, hVo, hxV, hVNotY, hFr⟩ := hInd x ({y}ᶜ) isClosed_singleton.isOpen_compl hne
    have hVc : IsClosed V := by
      rw [← closure_subset_iff_isClosed]
      intro z hzCl
      by_contra hzV
      have : z ∈ frontier V := ⟨hzCl, fun hInt ↦ hzV (interior_subset hInt)⟩
      rw [hFr] at this
      exact this
    have hPre := hConn V Vᶜ hVo hVc.isOpen_compl (fun z _ ↦ em (z ∈ V))
      ⟨x, hx, hxV⟩ ⟨y, hy, fun hyV ↦ hVNotY hyV rfl⟩
    obtain ⟨z, _, hzV, hzNotV⟩ := hPre
    exact hzNotV hzV
  tfae_have 4 → 1 := fun _ ↦ hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected X
  tfae_finish

/-! ### Section 3: Compact Hausdorff Cofiltered Inverse Limits (HTT Remark 7.2.3.3) -/

/-- Any limit in `TopCat` of compact Hausdorff spaces is compact Hausdorff. -/
theorem compactSpace_and_t2Space_of_isLimit {J : Type v} [Category.{w} J]
    (D : J ⥤ TopCat.{max v u})
    (hComp : ∀ j, CompactSpace (D.obj j))
    (hT2 : ∀ j, T2Space (D.obj j))
    {c : Limits.Cone D} (hc : Limits.IsLimit c) :
    CompactSpace c.pt ∧ T2Space c.pt := by
  let L := (TopCat.limitCone.{v, u} D).pt
  let e : c.pt ≃ₜ L := TopCat.homeoOfIso (Limits.IsLimit.conePointUniqueUpToIso hc (TopCat.limitConeIsLimit.{v, u} D))
  let : ∀ j, CompactSpace (D.obj j) := hComp
  let : ∀ j, T2Space (D.obj j) := hT2
  let S : Set (∀ j : J, D.obj j) :=
    Set.ofPred fun f ↦ ∀ {i j : J} (φ : i ⟶ j), D.map φ (f i) = f j
  have hSClosed : IsClosed S := by
    have hEq : S = ⋂ (i : J) (j : J) (φ : i ⟶ j),
        Set.ofPred fun f : ∀ k : J, D.obj k ↦ D.map φ (f i) = f j := by
      ext f
      simp [S]
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun φ ↦
      isClosed_eq ((D.map φ).hom.continuous.comp (continuous_apply i)) (continuous_apply j)
  have hCompL : CompactSpace L := isCompact_iff_compactSpace.mp hSClosed.isCompact
  have hT2L : T2Space L := inferInstanceAs (T2Space { f : ∀ j : J, D.obj j // _ })
  exact ⟨e.symm.compactSpace, e.isEmbedding.t2Space⟩

/-- **HTT Remark 7.2.3.3 (forward direction).** Let `X` be the cofiltered inverse limit in
`TopCat.{max v u}` of a cofiltered diagram `D : J ⥤ TopCat.{max v u}` of compact Hausdorff spaces,
each having covering dimension `≤ n`. Then `X` is compact Hausdorff and has covering dimension
`≤ n`. -/
theorem hasCoveringDimLE_of_isCofilteredLimit_compactT2 {J : Type v} [Category.{w} J]
    [IsCofiltered J] (D : J ⥤ TopCat.{max v u})
    (hComp : ∀ j, CompactSpace (D.obj j))
    (hT2 : ∀ j, T2Space (D.obj j))
    {n : ℕ} (hDim : ∀ j, HasCoveringDimLE (D.obj j) n)
    {c : Limits.Cone D} (hc : Limits.IsLimit c) :
    HasCoveringDimLE c.pt n := by
  classical
  let : ∀ j, CompactSpace (D.obj j) := hComp
  let : ∀ j, T2Space (D.obj j) := hT2
  let L := (TopCat.limitCone.{v, u} D).pt
  let e : c.pt ≃ₜ L :=
    TopCat.homeoOfIso (Limits.IsLimit.conePointUniqueUpToIso hc (TopCat.limitConeIsLimit.{v, u} D))
  -- Transfer the goal to the canonical limit cone `L`:
  suffices hDimL : HasCoveringDimLE L n from hDimL.of_homeomorph e.symm
  have hCompT2L : CompactSpace L ∧ T2Space L :=
    compactSpace_and_t2Space_of_isLimit D hComp hT2 (TopCat.limitConeIsLimit.{v, u} D)
  let : CompactSpace L := hCompT2L.1
  let : T2Space L := hCompT2L.2
  rw [hasCoveringDimLE_iff_hasFiniteCoveringDimLE_t2, hasFiniteCoveringDimLE_iff_fintype.{max v u, 0}]
  intro α _ U hUo hUCov
  let π (j : J) : L → D.obj j := fun u ↦ u.1 j
  have hπCont (j : J) : Continuous (π j) := (continuous_apply j).comp continuous_subtype_val
  -- Step 1: Cofiltered basic neighborhoods: every `x ∈ W` (`W` open in `L`) has `j : J` and open
  -- `O ⊆ D.obj j` with `x ∈ (π j) ⁻¹' O ⊆ W`.
  have hBasis (x : L) (W : Set L) (hWo : IsOpen W) (hxW : x ∈ W) :
      ∃ (j : J) (O : Set (D.obj j)), IsOpen O ∧ x.1 j ∈ O ∧ (π j) ⁻¹' O ⊆ W := by
    obtain ⟨W', hW'o, hW'Eq⟩ := isOpen_induced_iff.mp hWo
    have hxW' : x.1 ∈ W' := by rw [← hW'Eq] at hxW; exact hxW
    obtain ⟨s, Oi, hOio, hPiSub⟩ := isOpen_pi_iff.mp hW'o x.1 hxW'
    obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists s
    let f (i : s) : j ⟶ i.1 := (hj i.2).some
    let O : Set (D.obj j) := ⋂ i : s, D.map (f i) ⁻¹' Oi i.1
    refine ⟨j, O, isOpen_iInter_of_finite fun i : s ↦ (hOio i.1 i.2).1.preimage (D.map (f i)).hom.continuous,
      ?_, ?_⟩
    · simp only [O, Set.mem_iInter, Set.mem_preimage]
      intro i
      rw [x.2 (f i)]
      exact (hOio i.1 i.2).2
    · intro y hyO
      rw [← hW'Eq]
      apply hPiSub
      intro i hi
      have := Set.mem_iInter.mp hyO ⟨i, hi⟩
      simpa [π, y.2 (f ⟨i, hi⟩)] using this
  -- Step 2: By compactness of `L`, pull a finite refinement of `U` back to a single stage `j₀ : J`:
  have hEach (x : L) : ∃ (a : α) (j : J) (O : Set (D.obj j)),
      IsOpen O ∧ x.1 j ∈ O ∧ (π j) ⁻¹' O ⊆ U a := by
    have hx : x ∈ ⋃ a, U a := by rw [hUCov]; trivial
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, O, hOo, hxO, hSub⟩ := hBasis x (U a) (hUo a) hxa
    exact ⟨a, j, O, hOo, hxO, hSub⟩
  choose aX jX OX hOXo hxOX hOXSub using hEach
  obtain ⟨t, htCov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : L ↦ (π (jX x)) ⁻¹' OX x)
    (fun x ↦ (hOXo x).preimage (hπCont (jX x)))
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxOX x⟩)
  obtain ⟨j₀, hj₀⟩ := IsCofiltered.inf_objs_exists (t.image jX)
  let g (x : L) (hx : x ∈ t) : j₀ ⟶ jX x := (hj₀ (Finset.mem_image_of_mem jX hx)).some
  let V₀ (a : α) : Set (D.obj j₀) :=
    ⋃ (x : L) (hx : x ∈ t) (_ : aX x = a), D.map (g x hx) ⁻¹' OX x
  have hV₀o (a : α) : IsOpen (V₀ a) :=
    isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ isOpen_iUnion fun _ ↦
      (hOXo x).preimage (D.map (g x hx)).hom.continuous
  have hV₀Sub (a : α) : (π j₀) ⁻¹' V₀ a ⊆ U a := by
    intro y hy
    simp only [V₀, Set.mem_preimage, Set.mem_iUnion] at hy
    obtain ⟨x, hx, rfl, hyO⟩ := hy
    apply hOXSub x
    change y.1 (jX x) ∈ OX x
    rw [← y.2 (g x hx)]
    exact hyO
  have hV₀CovL : ∀ y : L, y.1 j₀ ∈ ⋃ a, V₀ a := by
    intro y
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (htCov (Set.mem_univ y))
    refine Set.mem_iUnion.mpr ⟨aX x, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxt,
      Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩⟩⟩
    change D.map (g x hxt) (y.1 j₀) ∈ OX x
    rw [y.2 (g x hxt)]
    exact hyx
  -- Step 3: Compact-Hausdorff cofiltered empty-intersection lemma:
  -- There exists `k : J` and `φ : k ⟶ j₀` such that `⋃ a, D.map φ ⁻¹' V₀ a = Set.univ`.
  let K : Set (D.obj j₀) := (⋃ a, V₀ a)ᶜ
  have hKc : IsClosed K := (isOpen_iUnion hV₀o).isClosed_compl
  have hExistsStage : ∃ (k : J) (φ : k ⟶ j₀), D.map φ ⁻¹' K = ∅ := by
    by_contra hAllNE
    push Not at hAllNE
    have hAllNonempty (k : J) (φ : k ⟶ j₀) : (D.map φ ⁻¹' K).Nonempty := hAllNE k φ
    -- Every `D.obj j` is nonempty (by `IsCofiltered.min j j₀`):
    have hNE (j : J) : Nonempty (D.obj j) := by
      let m := IsCofiltered.min j j₀
      obtain ⟨w, _⟩ := hAllNonempty m (IsCofiltered.minToRight j j₀)
      exact ⟨D.map (IsCofiltered.minToLeft j j₀) w⟩
    -- Closed family on the compact Tychonoff product `P := ∀ j, D.obj j`:
    let P := ∀ j : J, D.obj j
    let Edge := Σ (i : J) (j : J), (i ⟶ j)
    let C (e : Option Edge) : Set P :=
      match e with
      | none => Set.ofPred fun f : P ↦ f j₀ ∈ K
      | some ⟨i, j, φ⟩ => Set.ofPred fun f : P ↦ D.map φ (f i) = f j
    have hCc (e : Option Edge) : IsClosed (C e) := by
      cases e with
      | none => exact hKc.preimage (continuous_apply j₀)
      | some e' =>
        rcases e' with ⟨i, j, φ⟩
        exact isClosed_eq ((D.map φ).hom.continuous.comp (continuous_apply i)) (continuous_apply j)
    -- Every finite subfamily of `C` has nonempty intersection (by `IsCofiltered.inf_exists`):
    have hFIP (F : Finset (Option Edge)) : (⋂ e ∈ F, C e).Nonempty := by
      let objs : Finset J := insert j₀ (F.biUnion fun e ↦
        match e with
        | none => ∅
        | some ⟨i, j, _⟩ => {i, j})
      have hj₀Mem : j₀ ∈ objs := Finset.mem_insert_self j₀ _
      let homs : Finset (Σ' (X Y : J) (_ : X ∈ objs) (_ : Y ∈ objs), X ⟶ Y) :=
        F.attach.biUnion fun ⟨e, heF⟩ ↦
          match e, heF with
          | none, _ => ∅
          | some ⟨i, j, φ⟩, heF =>
            have hi : i ∈ objs := Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨some ⟨i, j, φ⟩, heF, by simp⟩)
            have hj : j ∈ objs := Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨some ⟨i, j, φ⟩, heF, by simp⟩)
            {⟨i, j, hi, hj, φ⟩}
      obtain ⟨k, T, hT⟩ := IsCofiltered.inf_exists objs homs
      obtain ⟨z, hzK⟩ := hAllNonempty k (T hj₀Mem)
      let f : P := fun j ↦
        if hj : j ∈ objs then D.map (T hj) z else Classical.choice (hNE j)
      refine ⟨f, Set.mem_iInter₂.mpr fun e heF ↦ ?_⟩
      cases e with
      | none =>
        change f j₀ ∈ K
        simpa [f, hj₀Mem] using hzK
      | some e' =>
        rcases e' with ⟨i, j, φ⟩
        have hi : i ∈ objs := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨some ⟨i, j, φ⟩, heF, by simp⟩)
        have hj : j ∈ objs := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨some ⟨i, j, φ⟩, heF, by simp⟩)
        have hMem : (⟨i, j, hi, hj, φ⟩ : Σ' (X Y : J) (_ : X ∈ objs) (_ : Y ∈ objs), X ⟶ Y) ∈ homs :=
          Finset.mem_biUnion.mpr ⟨⟨some ⟨i, j, φ⟩, heF⟩, Finset.mem_attach _ _, Finset.mem_singleton_self _⟩
        have hComm : T hi ≫ φ = T hj := hT hi hj hMem
        change D.map φ (f i) = f j
        simp only [f, hi, hj, ↓reduceDIte]
        have hMap := ConcreteCategory.congr_hom (D.map_comp (T hi) φ) z
        change D.map (T hi ≫ φ) z = D.map φ (D.map (T hi) z) at hMap
        rw [← hMap, hComm]
    -- Apply compactness of `P` via `elim_finite_subfamily_closed`:
    have hInterNE : (⋂ e : Option Edge, C e).Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hDisj : Disjoint (Set.univ : Set P) (⋂ e : Option Edge, C e) := by
        rw [hEmpty]
        exact Set.disjoint_empty _
      obtain ⟨F, hFDisj⟩ := isCompact_univ.elim_finite_subfamily_closed C hCc hDisj
      obtain ⟨f, hf⟩ := hFIP F
      exact Set.disjoint_left.mp hFDisj (Set.mem_univ f) hf
    obtain ⟨f, hf⟩ := hInterNE
    have hfCompat : ∀ {i j : J} (φ : i ⟶ j), D.map φ (f i) = f j := fun {i j} φ ↦
      Set.mem_iInter.mp hf (some ⟨i, j, φ⟩)
    have hfK : f j₀ ∈ K := Set.mem_iInter.mp hf none
    exact hfK (hV₀CovL ⟨f, hfCompat⟩)
  -- Step 4: Refine `{D.map φ ⁻¹' V₀ a}` on `D.obj k` using `hDim k` and pull back along `π k`:
  obtain ⟨k, φ, hφEmpty⟩ := hExistsStage
  have hCovK : (⋃ a, D.map φ ⁻¹' V₀ a) = Set.univ := by
    rw [← Set.preimage_iUnion]
    have hCompl : (D.map φ ⁻¹' ⋃ a, V₀ a)ᶜ = ∅ := by
      rw [← Set.preimage_compl]
      exact hφEmpty
    exact Set.compl_empty_iff.mp hCompl
  obtain ⟨Wk, hWko, hWkCov, hWkSub, hWkOrd⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.mp (hDim k).toFinite) α
      (fun a ↦ D.map φ ⁻¹' V₀ a)
      (fun a ↦ (hV₀o a).preimage (D.map φ).hom.continuous) hCovK
  refine ⟨fun a ↦ (π k) ⁻¹' Wk a,
    fun a ↦ (hWko a).preimage (hπCont k),
    by rw [← Set.preimage_iUnion, hWkCov, Set.preimage_univ],
    fun a ↦ ?_,
    hWkOrd.preimage (π k)⟩
  intro y hy
  apply hV₀Sub a
  change y.1 j₀ ∈ V₀ a
  rw [← y.2 φ]
  exact hWkSub a hy

/-- **HTT Remark 7.2.3.3 (`coveringDim` bound for cofiltered inverse limits).** -/
theorem coveringDim_le_of_isCofilteredLimit_compactT2 {J : Type v} [Category.{w} J]
    [IsCofiltered J] (D : J ⥤ TopCat.{max v u})
    (hComp : ∀ j, CompactSpace (D.obj j))
    (hT2 : ∀ j, T2Space (D.obj j))
    {n : ℕ} (hDim : ∀ j, coveringDim (D.obj j) ≤ ((n : ℕ∞) : WithBot ℕ∞))
    {c : Limits.Cone D} (hc : Limits.IsLimit c) :
    coveringDim c.pt ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
  rw [coveringDim_le_nat_iff]
  exact hasCoveringDimLE_of_isCofilteredLimit_compactT2 D hComp hT2
    (fun j ↦ (coveringDim_le_nat_iff (D.obj j) n).mp (hDim j)) hc

/-- The cofiltered diagram `DiscreteQuotient X ⥤ TopCat.{u}` of all discrete (hence finite when
`X` is compact) quotients of a topological space `X`. -/
@[expose]
def discreteQuotientDiagram (X : Type u) [TopologicalSpace X] :
    DiscreteQuotient X ⥤ TopCat.{u} where
  obj S := TopCat.of S
  map f := TopCat.ofHom ⟨DiscreteQuotient.ofLE f.le, continuous_of_discreteTopology⟩
  map_id S := by
    ext x
    exact Quotient.inductionOn' x fun _ ↦ rfl
  map_comp _ _ := by
    ext x
    exact Quotient.inductionOn' x fun _ ↦ rfl

/-- The canonical cone over `discreteQuotientDiagram X` with apex `TopCat.of X`. -/
@[expose]
def discreteQuotientCone (X : Type u) [TopologicalSpace X] :
    Limits.Cone (discreteQuotientDiagram X) where
  pt := TopCat.of X
  π :=
    { app S := TopCat.ofHom ⟨S.proj, S.proj_isLocallyConstant.continuous⟩
      naturality _ _ _ := by ext _; rfl }

/-- For every compact Hausdorff totally disconnected space `X`, `discreteQuotientCone X` is a
limit cone in `TopCat.{u}`. -/
def isLimit_discreteQuotientCone (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    Limits.IsLimit (discreteQuotientCone X) := by
  let L := TopCat.limitCone.{u, u} (discreteQuotientDiagram X)
  let hL := TopCat.limitConeIsLimit.{u, u} (discreteQuotientDiagram X)
  have hComp : ∀ S : DiscreteQuotient X, CompactSpace ((discreteQuotientDiagram X).obj S) :=
    fun S ↦ inferInstanceAs (CompactSpace S)
  have hT2 : ∀ S : DiscreteQuotient X, T2Space ((discreteQuotientDiagram X).obj S) :=
    fun S ↦ inferInstanceAs (T2Space S)
  have hT2L : T2Space L.pt := (compactSpace_and_t2Space_of_isLimit _ hComp hT2 hL).2
  let f : TopCat.of X ⟶ L.pt := hL.lift (discreteQuotientCone X)
  have hfBij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
    · refine DiscreteQuotient.eq_of_forall_proj_eq fun S ↦ ?_
      exact congrArg (fun v : L.pt ↦ v.1 S) hxy
    · obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat (fun S ↦ u.1 S)
        (fun _ _ hle ↦ u.2 (homOfLE hle))
      refine ⟨x, Subtype.ext (funext fun S ↦ hx S)⟩
  let e : X ≃ₜ L.pt :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfBij) f.hom.continuous
  have hConeIso : discreteQuotientCone X ≅ L :=
    Limits.Cone.ext (TopCat.isoOfHomeo e) fun S ↦ by ext x; rfl
  exact Limits.IsLimit.ofIsoLimit hL hConeIso.symm

/-- **HTT Remark 7.2.3.3 (0-dimensional converse / Stone–profinite theorem).** Every compact
Hausdorff space `X` of covering dimension `≤ 0` is a cofiltered inverse limit in `TopCat.{u}` of
finite discrete spaces (0-dimensional finite simplicial complexes). -/
theorem exists_cofilteredLimit_finiteDiscrete_of_hasCoveringDimLE_zero
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hDim : HasCoveringDimLE X 0) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
      (D : J ⥤ TopCat.{u}) (c : Limits.Cone D),
      c.pt = TopCat.of X ∧
      Nonempty (Limits.IsLimit c) ∧
      (∀ j, Finite (D.obj j) ∧ DiscreteTopology (D.obj j) ∧ HasCoveringDimLE (D.obj j) 0) := by
  have : TotallyDisconnectedSpace X :=
    (hasCoveringDimLE_zero_tfae_compact_t2 X).out 1 4 |>.mp hDim
  have hCofiltered : IsCofiltered (DiscreteQuotient X) :=
    { cone_objs := fun S T ↦ ⟨S ⊓ T, homOfLE inf_le_left, homOfLE inf_le_right, trivial⟩
      cone_maps := fun _ _ f g ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨⊤⟩ }
  refine ⟨DiscreteQuotient X, inferInstance, hCofiltered,
    discreteQuotientDiagram X, discreteQuotientCone X, rfl,
    ⟨isLimit_discreteQuotientCone X⟩, fun S ↦ ?_⟩
  have hFin : Finite ((discreteQuotientDiagram X).obj S) := inferInstanceAs (Finite S)
  have hDisc : DiscreteTopology ((discreteQuotientDiagram X).obj S) :=
    inferInstanceAs (DiscreteTopology S)
  exact ⟨hFin, hDisc, hasCoveringDimLE_zero_of_discrete ((discreteQuotientDiagram X).obj S)⟩

end

end HigherToposTheory
