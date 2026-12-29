import HigherToposTheory.Chapter2.CartesianFiberSequences

open CategoryTheory HomotopicalAlgebra Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace CartesianFiberSequencesImportTests

noncomputable section

example : IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  isLeftAnodyne_stdSimplex_δ_one

example : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      joinPointEdgeCollapse = (simplicialJoinStdIso 0 0).hom ∧
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      joinPointEdgeCollapse = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) :=
  ⟨joinPointEdgeCollapse_target, joinPointEdgeCollapse_source⟩

end

end CartesianFiberSequencesImportTests
