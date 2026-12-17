import HigherToposTheory.Chapter1.SimplicialJoinStructure

/-! Examples for HTT Definition 1.2.8.1 and Proposition 1.2.8.3. -/

open CategoryTheory Limits MonoidalCategory HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

-- Insert a left block while taking an inner coface on the surviving block.
example :
    simplicialJoinBifunctor.{u}.map (initial.to (Δ[1] : SSet.{u}) ×ₘ
        SSet.stdSimplex.δ (1 : Fin 3)) ≫ (simplicialJoinStdIso 1 2).hom =
      (simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[1]).inv ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3) ≫
          AugmentedSimplexCategory.inr' ⦋1⦌ ⦋2⦌) := by
  rw [← simplicialJoinAugmentedStdNatIso_of_of, ← simplicialJoinAugmentedStdNatIso_empty_left]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality_empty_left
    1 (SimplexCategory.δ (1 : Fin 3))

-- Insert a right block while taking a non-injective map on the surviving block.
example :
    simplicialJoinBifunctor.{u}.map (SSet.stdSimplex.σ (1 : Fin 2) ×ₘ
        initial.to (Δ[3] : SSet.{u})) ≫ (simplicialJoinStdIso 1 3).hom =
      (simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[2]).inv ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2) ≫
          AugmentedSimplexCategory.inl' ⦋1⦌ ⦋3⦌) := by
  rw [← simplicialJoinAugmentedStdNatIso_of_of, ← simplicialJoinAugmentedStdNatIso_empty_right]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality_empty_right
    (SimplexCategory.σ (1 : Fin 2)) 3
