module

public import HigherToposTheory.Chapter7.ProOpenCollapseUnit
public import HigherToposTheory.Chapter7.PosetConeCofinality

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Restriction to a smaller pro-open core

This is the nested-core comparison for the compact-neighbourhood formula of Hub #4676,
toward HTT Remark 7.3.6.12. The trace sends each original ambient neighbourhood to its
intersection with the intermediate core, with the original shrinking order.
-/

public section

open CategoryTheory Opposite Set SSet TopologicalSpace Topology
open scoped Simplicial

universe u

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)

/-- The direct inclusion of the nested core into the ambient space. -/
@[expose] def nestedInclusion : C(𝓖.core, X) := 𝓕.inclusion.comp 𝓖.inclusion

/-- The compact-open filter of ambient neighbourhoods of the nested core. -/
def nestedFilter : CompactOpenFilter X where
  carrier := {U | IsOpen U ∧ IsCompact U ∧ Set.range (𝓕.nestedInclusion 𝓖) ⊆ U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨univ, isOpen_univ, isCompact_univ, subset_univ _⟩
  inter_mem _ hU _ hV := ⟨hU.1.inter hV.1, hU.2.1.inter_of_isOpen hV.2.1 hU.1 hV.1,
    subset_inter hU.2.2 hV.2.2⟩
  mem_of_subset _ hU _ hVo hVc hUV := ⟨hVo, hVc, hU.2.2.trans hUV⟩

/-- The ambient core is the image of the original nested core. -/
theorem core_nestedFilter : (𝓕.nestedFilter 𝓖).core = Set.range (𝓕.nestedInclusion 𝓖) := by
  refine subset_antisymm (fun x hx ↦ ?_) fun x hx ↦ (𝓕.nestedFilter 𝓖).mem_core.2
    fun _ hU ↦ hU.2.2 hx
  have hx' := (𝓕.nestedFilter 𝓖).mem_core.1 hx
  have hxF : x ∈ 𝓕.core := 𝓕.mem_core.2 fun U hU ↦ hx' U
    ⟨𝓕.isOpen_of_mem U hU, 𝓕.isCompact_of_mem U hU,
      fun _ ⟨y, hy⟩ ↦ hy ▸ 𝓕.core_subset hU y.1.2⟩
  refine ⟨⟨⟨x, hxF⟩, 𝓖.mem_core.2 fun V hV ↦ ?_⟩, rfl⟩
  obtain ⟨U, hUo, hUc, -, hUV⟩ := 𝓕.exists_trace_subset
    (𝓖.isOpen_of_mem V hV) (𝓖.isCompact_of_mem V hV) isOpen_univ (subset_univ _)
  have hmem : Set.range (𝓕.nestedInclusion 𝓖) ⊆ U := by
    rintro _ ⟨y, rfl⟩
    change y.1 ∈ (↑) ⁻¹' U
    rw [hUV]
    exact 𝓖.core_subset hV y.2
  have h : (⟨x, hxF⟩ : 𝓕.core) ∈ (↑) ⁻¹' U := hx' U ⟨hUo, hUc, hmem⟩
  exact hUV ▸ h

/-- The nested subtype has the same topology as its ambient image. -/
noncomputable def nestedCoreHomeomorph : 𝓖.core ≃ₜ (𝓕.nestedFilter 𝓖).core :=
  ((IsEmbedding.subtypeVal (p := fun x ↦ x ∈ 𝓕.core)).comp
    (IsEmbedding.subtypeVal (p := fun x ↦ x ∈ 𝓖.core))).toHomeomorph.trans
      (Homeomorph.setCongr (𝓕.core_nestedFilter 𝓖).symm)

/-- The ambient core inclusion composed with the homeomorphism is the direct nested inclusion. -/
theorem inclusion_comp_nestedCoreHomeomorph :
    (𝓕.nestedFilter 𝓖).inclusion.comp ⟨𝓕.nestedCoreHomeomorph 𝓖, (𝓕.nestedCoreHomeomorph 𝓖).continuous⟩ =
      𝓕.nestedInclusion 𝓖 := by
  ext x
  rfl

/-- The neighbourhoods of `K` in the ambient compact-open poset. -/
abbrev ambientNbhds (K : CompactOpen 𝓖.core) :=
  posetSub (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))

/-- The neighbourhoods of `K` in the intermediate compact-open poset. -/
abbrev coreNbhds (K : CompactOpen 𝓖.core) :=
  posetSub (fun V : CompactOpen 𝓕.core ↦ K ≤ 𝓖.trace V)

/-- Trace on the intermediate core, with the actual compact-open neighbourhood predicates. -/
@[expose] def traceNbhds (K : CompactOpen 𝓖.core) :
    𝓕.ambientNbhds 𝓖 K →o coreNbhds 𝓕 𝓖 K where
  toFun U := ⟨𝓕.trace U.1, U.2⟩
  monotone' _ _ h := 𝓕.trace.monotone h

/-- Taking the intermediate trace is cofinal for the actual shrinking index. -/
theorem isCofinal_traceNbhds (K : CompactOpen 𝓖.core) :
    IsCofinal (nerveMap (𝓕.traceNbhds 𝓖 K).monotone.functor.op) := by
  refine isCofinal_nerveMap_op_of_directedOn _ fun V ↦ ⟨?_, .inr ?_⟩
  · obtain ⟨U, hUo, hUc, -, hUV⟩ := 𝓕.exists_trace_subset
      V.1.1.isOpen V.1.2 isOpen_univ (subset_univ _)
    let U' : CompactOpen X := ⟨⟨U, hUo⟩, hUc⟩
    have he : 𝓕.trace U' = V.1 := Subtype.ext (SetLike.coe_injective hUV)
    have hK : K ≤ 𝓖.trace (𝓕.trace U') := by rw [he]; exact V.2
    refine ⟨⟨U', hK⟩, ?_⟩
    exact he.le
  · intro U hU U' hU'
    have h : K ≤ 𝓖.trace (𝓕.trace (U.1 ⊓ U'.1)) := by
      rw [𝓕.trace_inf, 𝓖.trace_inf]
      exact le_inf U.2 U'.2
    refine ⟨⟨U.1 ⊓ U'.1, h⟩, ?_, show U.1 ≥ U.1 ⊓ U'.1 from inf_le_left,
      show U'.1 ≥ U.1 ⊓ U'.1 from inf_le_right⟩
    exact (𝓕.trace.monotone inf_le_left).trans hU

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
