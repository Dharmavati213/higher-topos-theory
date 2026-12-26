module

import HigherToposTheory.Chapter7.ProOpenSmallerCoreComparison
import all Examples.ProOpenCollapseUnit
import all Examples.ProOpenInverseImage

/-! The actual neighbourhood trace on the prime core of the lifted `Spec ℤ`. -/

open CategoryTheory Opposite Set SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.SmallerCoreExamples

open CollapseUnitExamples InverseImageExamples

noncomputable section

private abbrev outer := liftedSpecZFilter 2
private abbrev genericOpen := outer.trace (primeOpen 2)

private def inner : CompactOpenFilter outer.core where
  carrier := {V | IsOpen V ∧ IsCompact V ∧ (genericOpen.1 : Set outer.core) ⊆ V}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨_, genericOpen.1.isOpen, genericOpen.2, subset_rfl⟩
  inter_mem U hU V hV :=
    ⟨hU.1.inter hV.1, QuasiSeparatedSpace.inter_isCompact U V hU.1 hU.2.1 hV.1 hV.2.1,
      subset_inter hU.2.2 hV.2.2⟩
  mem_of_subset _ hU _ hVo hVc hUV := ⟨hVo, hVc, hU.2.2.trans hUV⟩

private theorem inner_core : inner.core = (genericOpen.1 : Set outer.core) :=
  subset_antisymm (inner.core_subset ⟨genericOpen.1.isOpen, genericOpen.2, subset_rfl⟩)
    fun _ hx ↦ inner.mem_core.2 fun _ hV ↦ hV.2.2 hx

private theorem whole_le_trace (V : CompactOpen outer.core)
    (hV : genericOpen ≤ V) : (⊤ : CompactOpen inner.core) ≤ inner.trace V := by
  intro x _
  have hx := (congrArg (fun S : Set outer.core ↦ x.val ∈ S) inner_core).mp x.property
  exact hV hx

/-- The smaller core is nonempty and proper. Its two original ambient stages have different
images in the intermediate neighbourhood index, and that actual map is cofinal. -/
example :
    inner.core.Nonempty ∧ inner.core ≠ univ ∧
      ∃ U V : outer.ambientNbhds inner ⊤,
        U.1 = primeOpen 2 ∧ V.1 = primeOpen 3 ∧
        outer.traceNbhds inner ⊤ U ≠ outer.traceNbhds inner ⊤ V ∧
        IsCofinal (nerveMap (outer.traceNbhds inner ⊤).monotone.functor.op) := by
  have h₂ := trace_primeOpen_ne_top 2
  have h₃ := trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide)
  have htop : outer.trace (primeOpen 3) = ⊤ := Subtype.ext h₃
  refine ⟨?_, ?_,
    ⟨primeOpen 2, whole_le_trace _ le_rfl⟩,
    ⟨primeOpen 3, whole_le_trace _ (htop.symm ▸ le_top)⟩, rfl, rfl, ?_,
    outer.isCofinal_traceNbhds inner ⊤⟩
  · rw [inner_core]
    exact trace_primeOpen_has_generic 2
  · intro h
    exact h₂ (SetLike.coe_injective (inner_core.symm.trans h))
  · intro h
    exact h₂ ((congrArg (fun x : outer.coreNbhds inner ⊤ ↦ x.1.1) h).trans h₃)

end

end HigherToposTheory.ProOpenSheafRestriction.SmallerCoreExamples
