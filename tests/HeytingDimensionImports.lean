module

import HigherToposTheory.Chapter7.HeytingDimension

/-!
Import regression test verifying that `HigherToposTheory.Chapter7.HeytingDimension`
exports all expected public declarations and exposes its defining predicates/constructions
across modern-`module` boundaries with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/HeytingDimensionImports.lean` after building the Book.
-/

open HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.IsHeytingSpace
  , ``HigherToposTheory.IsCocompactClosed
  , ``HigherToposTheory.IsCocompactClosed.isClosed
  , ``HigherToposTheory.IsCocompactClosed.isCompact_compl
  , ``HigherToposTheory.isCocompactClosed_compl_iff
  , ``HigherToposTheory.isCocompactClosed_empty
  , ``HigherToposTheory.isCocompactClosed_univ
  , ``HigherToposTheory.IsHeytingSpace.of_homeomorph
  , ``HigherToposTheory.IsHeytingSpace.prespectralSpace
  , ``HigherToposTheory.IsHeytingSpace.quasiSeparatedSpace
  , ``HigherToposTheory.CompactOpens
  , ``HigherToposTheory.CompactOpens.ext
  , ``HigherToposTheory.CompactOpens.isOpen
  , ``HigherToposTheory.CompactOpens.isCompact
  , ``HigherToposTheory.HeytingSpectrum
  , ``HigherToposTheory.HeytingSpectrum.exists_primeFilter_disjoint
  , ``HigherToposTheory.HeytingSpectrum.exists_primeFilter_separating
  , ``HigherToposTheory.HeytingSpectrum.basicOpen
  , ``HigherToposTheory.HeytingSpectrum.mem_basicOpen
  , ``HigherToposTheory.HeytingSpectrum.basicOpen_top
  , ``HigherToposTheory.HeytingSpectrum.basicOpen_bot
  , ``HigherToposTheory.HeytingSpectrum.basicOpen_inter
  , ``HigherToposTheory.HeytingSpectrum.basicOpen_union
  , ``HigherToposTheory.HeytingSpectrum.basicOpen_subset_iff
  , ``HigherToposTheory.HeytingSpectrum.basicOpen_injective
  , ``HigherToposTheory.HeytingSpectrum.isTopologicalBasis_basicOpen
  , ``HigherToposTheory.HeytingSpectrum.isOpen_basicOpen
  , ``HigherToposTheory.HeytingSpectrum.isCompact_basicOpen
  , ``HigherToposTheory.HeytingSpectrum.exists_eq_basicOpen_of_isOpen_isCompact
  , ``HigherToposTheory.HeytingSpectrum.interior_basicOpen_union_compl
  , ``HigherToposTheory.HeytingSpectrum.isHeytingSpace_heytingSpectrum
  , ``HigherToposTheory.HeytingSpectrum.compactOpensOrderIso
  , ``HigherToposTheory.HeytingSpectrum.nhdsFilter
  , ``HigherToposTheory.HeytingSpectrum.soberHeytingHomeoSpectrum
  , ``HigherToposTheory.IsHeytingSpace.of_noetherianSpace
  , ``HigherToposTheory.IsHeytingSpace.of_compactOpen
  , ``HigherToposTheory.exists_compactOpen_preimage_eq
  , ``HigherToposTheory.IsHeytingSpace.of_cocompactClosed
  , ``HigherToposTheory.isCocompactClosed_frontier_of_isOpen_isCompact
  , ``HigherToposTheory.IsHeytingSpace.of_frontier_compactOpen
  , ``HigherToposTheory.HasHeytingDimLE
  , ``HigherToposTheory.hasHeytingDimLE_bot_iff
  , ``HigherToposTheory.hasHeytingDimLE_coe_iff
  , ``HigherToposTheory.hasHeytingDimLE_zero_iff
  , ``HigherToposTheory.HasHeytingDimLE.mono
  , ``HigherToposTheory.hasHeytingDimLE_of_isEmpty
  , ``HigherToposTheory.HasHeytingDimLE.of_homeomorph
  , ``HigherToposTheory.heytingDim
  , ``HigherToposTheory.heytingDim_le_iff
  , ``HigherToposTheory.hasHeytingDimLE_zero_iff_t2Space
  , ``HigherToposTheory.isHeytingSpace_t0_dimZero_iff_compact_t2_totallyDisconnected
  , ``HigherToposTheory.paracompact_and_coveringDim_zero_of_compact_t2_totallyDisconnected
  , ``HigherToposTheory.HasHeytingDimLE.of_compactOpen
  , ``HigherToposTheory.HasHeytingDimLE.of_cocompactClosed
  , ``HigherToposTheory.HasHeytingDimLE.of_finite_iUnion_compactOpen
  , ``HigherToposTheory.HasHeytingDimLE.of_finite_iUnion_cocompactClosed
  , ``HigherToposTheory.SierpinskiTwo
  , ``HigherToposTheory.SierpinskiTwo.closedPt
  , ``HigherToposTheory.SierpinskiTwo.openPt
  , ``HigherToposTheory.SierpinskiTwo.openPt_ne_closedPt
  , ``HigherToposTheory.SierpinskiTwo.eq_openPt_or_closedPt
  , ``HigherToposTheory.SierpinskiTwo.isHeytingSpace
  , ``HigherToposTheory.SierpinskiTwo.frontier_openPt
  , ``HigherToposTheory.SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample
  , ``HigherToposTheory.wellFoundedLT_irreducibleCloseds
  , ``HigherToposTheory.krullRank
  , ``HigherToposTheory.krullRank_eq
  , ``HigherToposTheory.krullRank_lt_of_lt
  , ``HigherToposTheory.krullRank_le_iff
  , ``HigherToposTheory.krullDim
  , ``HigherToposTheory.krullDim_le_bot_iff
  , ``HigherToposTheory.krullDim_le_coe_iff
  , ``HigherToposTheory.krullDim_irreducibleClosed
  , ``HigherToposTheory.hasHeytingDimLE_iff_krullDim_le
  , ``HigherToposTheory.heytingDim_eq_krullDim
  ]

/-! ### Modern-`module` unfolding checks (`@[expose]`) -/

example {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsCocompactClosed K ↔ IsOpen Kᶜ ∧ IsCompact Kᶜ :=
  Iff.rfl

example {L : Type*} [HeytingAlgebra L] (a : L) (F : HeytingSpectrum L) :
    F ∈ HeytingSpectrum.basicOpen a ↔ a ∈ F :=
  Iff.rfl

example {L : Type*} [HeytingAlgebra L] (a : L) :
    (HeytingSpectrum.compactOpensOrderIso L a : Set (HeytingSpectrum L)) =
      HeytingSpectrum.basicOpen a :=
  rfl

example {X : Type*} [TopologicalSpace X] [IsHeytingSpace X] (x : X) (U : CompactOpens X) :
    U ∈ HeytingSpectrum.nhdsFilter x ↔ x ∈ U :=
  Iff.rfl

example : (SierpinskiTwo.closedPt : SierpinskiTwo.{0}) = ULift.up false :=
  rfl

example : (SierpinskiTwo.openPt : SierpinskiTwo.{0}) = ULift.up true :=
  rfl

example {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    (K : TopologicalSpace.IrreducibleCloseds X) :
    krullRank K = WellFounded.rank (α := TopologicalSpace.IrreducibleCloseds X) (· < ·) K :=
  rfl

example {X : Type*} [TopologicalSpace X] (α : WithBot Ordinal) :
    HasHeytingDimLE X α =
      WellFounded.fix (r := (· < · : WithBot Ordinal → WithBot Ordinal → Prop))
        wellFounded_lt
        (fun α ih ↦ fun (Y : Type _) (_ : TopologicalSpace Y) ↦
          match α with
          | ⊥ => IsEmpty Y
          | (β : Ordinal) =>
              ∀ U : Set Y, IsOpen U → IsCompact U →
                ∃ γ : WithBot Ordinal, ∃ hγ : γ < (β : WithBot Ordinal),
                  ih γ hγ (frontier U) inferInstance)
        α X inferInstance :=
  rfl
