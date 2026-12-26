module

import all Examples.ProOpenInverseImage
import Mathlib.RingTheory.Spectrum.Prime.Topology
import HigherToposTheory.Chapter7.ProOpenCollapseUnit

/-! The collapse unit at two lifted prime opens of `Spec ℤ`. -/

open CategoryTheory Opposite SSet TopologicalSpace PrimeSpectrum
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.CollapseUnitExamples

open InverseImageExamples MonotoneCollage

private def primeOpen (n : ℕ) : CompactOpen SpecZ :=
  ⟨⟨liftedBasicOpen n, isOpen_liftedBasicOpen n⟩, isCompact_liftedBasicOpen n⟩

private theorem trace_primeOpen_eq_top (p q : ℕ) [Fact p.Prime]
    (hq : q.Prime) (hqp : q ≠ p) :
    ((liftedSpecZFilter p).trace (primeOpen q)).1 = ⊤ := by
  apply top_unique
  intro x _
  exact (liftedSpecZFilter p).core_subset (basicOpen_mem_of_ne p hq hqp) x.2

private theorem trace_primeOpen_ne_top (p : ℕ) [Fact p.Prime] :
    ((liftedSpecZFilter p).trace (primeOpen p)).1 ≠ ⊤ := by
  intro h
  have hx : (⟨liftedPrimePoint p, liftedPrimePoint_mem_core p⟩ : (liftedSpecZFilter p).core) ∈
      ((liftedSpecZFilter p).trace (primeOpen p)).1 :=
    h.symm ▸ Set.mem_univ _
  exact (mem_basicOpen _ _).1 hx (Ideal.mem_span_singleton_self _)

set_option backward.isDefEq.respectTransparency false in
example [Fact (Nat.Prime 2)]
    (G : nerve (MonotoneCollage (liftedSpecZFilter 2).trace)ᵒᵖ ⟶ spaces.{0}) :
    let 𝓕 := liftedSpecZFilter 2
    (𝓕.trace (primeOpen 3)).1 = ⊤ ∧ (𝓕.trace (primeOpen 2)).1 ≠ ⊤ ∧
      ∀ n : ℕ, n = 2 ∨ n = 3 →
        ((𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{0} G)).map
          (evalAtVertex (posetOpVertex (source (primeOpen n))) spaces.{0})).edge =
        (posetRestrictionEdge G (target_le_source.2 (le_refl (𝓕.trace (primeOpen n))))).edge := by
  exact ⟨trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide), trace_primeOpen_ne_top 2,
    fun n _ ↦ (liftedSpecZFilter 2).collapsePrecompositionUnit_evalSource G (primeOpen n)⟩

end HigherToposTheory.ProOpenSheafRestriction.CollapseUnitExamples
