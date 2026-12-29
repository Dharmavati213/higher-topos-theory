import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences

open CategoryTheory Limits SSet
open HigherToposTheory
open scoped Simplicial

namespace CofinalCategoricalEquivalencesExamples

noncomputable section

private abbrev collapse : coherentIso.{0} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

-- A categorical equivalence may identify vertices and still be cofinal.
example : IsCofinal collapse ∧ ¬ Mono collapse := by
  have hc : SimplicialMap.IsCategoricalEquivalence collapse :=
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{0}) .zero).1
  refine ⟨isCofinal_of_isCategoricalEquivalence hc, fun hMono ↦ ?_⟩
  have h : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0}) =
      SSet.const coherentIso.x₁ :=
    (cancel_mono collapse).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact coherentIso_x₀_ne_x₁ (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h)

-- Changing the presentation of the walking arrow does not make its initial
-- endpoint cofinal.
example : ¬ IsCofinal (stdSimplex.{0}.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv) := by
  intro h
  exact not_isCofinal_initialEndpoint
    ((isCofinal_comp_iff_of_isCategoricalEquivalence _
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1 h)

end

end CofinalCategoricalEquivalencesExamples
