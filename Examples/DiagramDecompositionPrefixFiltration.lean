module

import HigherToposTheory.Chapter4.DiagramDecompositionPrefixFiltration

open CategoryTheory HigherToposTheory.DiagramDecomposition Opposite SimplexCategory SSet
open scoped Simplicial

namespace DiagramDecompositionPrefixFiltrationExamples

noncomputable section

private abbrev base : SSet.{0} := Δ[0]

private abbrev diagram := pointDiagram base

private def baseVertex : base _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private def mixedEdge : (decompositionSSet diagram) _⦋1⦌ :=
  ⟨.mixed 0 0, rfl, ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩, baseVertex⟩⟩

private theorem mixedEdge_nondegenerate : mixedEdge ∈ (decompositionSSet diagram).nonDegenerate 1 := by
  have hProjection : (projection diagram).app (op ⦋1⦌) mixedEdge = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  intro h
  have hp := SSet.degenerate_app_apply h (projection diagram)
  rw [hProjection] at hp
  exact (stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1) hp

private def vertexFamily (n : ℕ) : Set (base _⦋n⦌) := if n = 0 then Set.univ else ∅

private theorem vertexFamily_faceClosed : PrefixFaceClosed vertexFamily := by
  intro m n f hf x hx
  have hn : n = 0 := by
    by_contra h
    simp [vertexFamily, h] at hx
  subst n
  have hCard : m + 1 ≤ 0 + 1 := by
    simpa using Fintype.card_le_of_injective f.toOrderHom ((SimplexCategory.mono_iff_injective).1 hf)
  have hm : m = 0 := by omega
  simp [vertexFamily, hm]

-- The family omits the degenerate base edge, but its stage contains the mixed
-- edge with an admitted vertex prefix and the degeneracy of that mixed edge.
example :
    base.σ 0 baseVertex ∉ vertexFamily 1 ∧
    mixedEdge ∈ (prefixFiltration diagram vertexFamily).obj (op ⦋1⦌) ∧
    (decompositionSSet diagram).σ 0 mixedEdge ∈ (prefixFiltration diagram vertexFamily).obj (op ⦋2⦌) := by
  have hMixed := (nonDegenerate_mem_prefixFiltration_iff diagram vertexFamily_faceClosed
    ⟨mixedEdge, mixedEdge_nondegenerate⟩).2 (by simp [PrefixAdmitted, mixedEdge, vertexFamily])
  exact ⟨by simp [vertexFamily], hMixed, (prefixFiltration diagram vertexFamily).map (σ 0).op hMixed⟩

end

end DiagramDecompositionPrefixFiltrationExamples
