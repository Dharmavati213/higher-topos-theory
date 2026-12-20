module

import HigherToposTheory.Chapter4.CofinalContravariantEquivalence

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

namespace Examples.CofinalContravariantEquivalence

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev collapse : interval ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
private abbrev first : (Δ[0] : SSet.{0}) ⟶ interval := stdSimplex.δ 1

/-- The nonmonic interval collapse gives a contravariant equivalence when
placed over the initial vertex of another interval. -/
example : ¬ Mono collapse ∧
    contravariantHEquivalences interval
      (Over.homMk collapse rfl : Over.mk (collapse ≫ first) ⟶ Over.mk first) := by
  refine ⟨?_, (isCofinal_iff_contravariantHEquivalence_over_every_base collapse).1
    (isCofinal_stdSimplexOne_toPoint collapse) interval first⟩
  intro h
  let : Mono collapse := h
  have he : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ interval) = stdSimplex.δ 1 :=
    (cancel_mono collapse).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (by decide : SimplexCategory.δ (0 : Fin 2) ≠ SimplexCategory.δ 1)
    (stdSimplex.map_injective he)

/-- The initial vertex inclusion fails the contravariant test over its
actual target. -/
example : ¬ contravariantHEquivalences interval
    (Over.homMk first (Category.comp_id first) : Over.mk first ⟶ Over.mk (𝟙 interval)) :=
  fun h => not_isCofinal_initialEndpoint
    ((isCofinal_iff_contravariantHEquivalence_over_target first).2 h)

end Examples.CofinalContravariantEquivalence
