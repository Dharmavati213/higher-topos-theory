module

import HigherToposTheory.Chapter7.CoveringDimension

/-!
Import regression test verifying that `HigherToposTheory.Chapter7.CoveringDimension`
exports all expected public declarations and exposes its defining predicates/constructions
across modern-`module` boundaries with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/CoveringDimensionImports.lean` after building the Book.
-/

open HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.HasCoverOrderLE
  , ``HigherToposTheory.hasCoverOrderLE_iff_forall_notMem
  , ``HigherToposTheory.HasCoverOrderLE.mono
  , ``HigherToposTheory.HasCoverOrderLE.subset
  , ``HigherToposTheory.HasCoverOrderLE.preimage
  , ``HigherToposTheory.hasCoverOrderLE_collapse
  , ``HigherToposTheory.HasCoveringDimLE
  , ``HigherToposTheory.HasFiniteCoveringDimLE
  , ``HigherToposTheory.HasCoveringDimLE.exists_refinement
  , ``HigherToposTheory.hasCoveringDimLE_iff_exists_refinement
  , ``HigherToposTheory.HasCoveringDimLE.sameIndex_univ_poly
  , ``HigherToposTheory.hasFiniteCoveringDimLE_iff_fintype
  , ``HigherToposTheory.HasCoveringDimLE.toFinite
  , ``HigherToposTheory.HasCoveringDimLE.mono
  , ``HigherToposTheory.HasFiniteCoveringDimLE.mono
  , ``HigherToposTheory.HasCoveringDimLE.of_homeomorph
  , ``HigherToposTheory.HasFiniteCoveringDimLE.of_homeomorph
  , ``HigherToposTheory.HasFiniteCoveringDimLE.of_isClosed
  , ``HigherToposTheory.HasCoveringDimLE.of_isClosed
  , ``HigherToposTheory.HasCoveringDimLE.of_compactSpace
  , ``HigherToposTheory.coveringDim
  , ``HigherToposTheory.coveringDim_eq_bot_iff
  , ``HigherToposTheory.coveringDim_le_nat_iff
  , ``HigherToposTheory.hasCoveringDimLE_zero_of_discrete
  , ``HigherToposTheory.hasCoveringDimLE_zero_of_subsingleton
  , ``HigherToposTheory.hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected
  , ``HigherToposTheory.hasCoveringDimLE_iff_hasFiniteCoveringDimLE
  , ``HigherToposTheory.hasCoveringDimLE_iff_hasFiniteCoveringDimLE_t2
  , ``HigherToposTheory.hasFiniteCoveringDimLE_iff_stoneCech
  , ``HigherToposTheory.hasFiniteCoveringDimLE_iff_coveringDim_stoneCech
  , ``HigherToposTheory.exists_refinement_of_inter_covers
  , ``HigherToposTheory.exists_refinement_of_inter_covers_nonempty
  ]

/-! ### Modern-`module` unfolding checks (`@[expose]`) -/

example {X : Type*} {β : Type*} (V : β → Set X) (n : ℕ) :
    HasCoverOrderLE V n ↔
      ∀ f : Fin (n + 2) → β, Function.Injective f → (⋂ i : Fin (n + 2), V (f i)) = ∅ :=
  Iff.rfl

example {X : Type u} [TopologicalSpace X] (n : ℕ) :
    HasCoveringDimLE X n ↔
      ∀ (α : Type u), ∀ U : α → Set X, (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
        ∃ V : α → Set X, (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
          (∀ a, V a ⊆ U a) ∧ HasCoverOrderLE V n :=
  Iff.rfl

example {X : Type*} [TopologicalSpace X] (n : ℕ) :
    HasFiniteCoveringDimLE X n ↔
      ∀ (m : ℕ) (U : Fin m → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
        ∃ V : Fin m → Set X, (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
          (∀ a, V a ⊆ U a) ∧ HasCoverOrderLE V n :=
  Iff.rfl

example {X : Type*} [TopologicalSpace X] :
    coveringDim X =
      sInf ({ d : WithBot ℕ∞ | (d = ⊥ ∧ IsEmpty X) ∨
        ∃ n : ℕ, d = ((n : ℕ∞) : WithBot ℕ∞) ∧ HasCoveringDimLE X n }) :=
  rfl
