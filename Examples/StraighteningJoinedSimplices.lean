import HigherToposTheory.Chapter3.StraighteningJoinedSimplices

/-! The first edge of the nonterminal base `Δ²` gives a joined triangle, and the two
faces containing its apex are the joined diagrams of distinct original vertices. -/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open scoped Simplicial

universe u

namespace StraighteningJoinedSimplicesExamples

private abbrev edge : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ 2

private theorem joinedCoface (i : Fin 2) :
    tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

-- The joined triangle over Δ² has the prescribed edge as its old face.
example :
    coherentRealization.map (stdSimplex.map (SimplexCategory.δ (2 : Fin 3))) ≫
        straighteningJoinedSimplex edge (𝟙 _) (𝟙 (Δ[1] : SSet.{u})) =
      coherentRealization.map edge ≫ coherentRelativeConeBase edge (𝟙 _) := by
  have h : inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hFace := straighteningJoinedSimplex_oldFace edge (𝟙 _) (𝟙 (Δ[1] : SSet.{u}))
  rw [h] at hFace
  simpa only [Category.id_comp] using hFace

-- Its remaining faces are the joins of the two original vertices with the apex.
example (i : Fin 2) :
    coherentRealization.map (stdSimplex.δ i.castSucc) ≫
        straighteningJoinedSimplex edge (𝟙 _) (𝟙 (Δ[1] : SSet.{u})) =
      straighteningJoinedSimplex edge (𝟙 _) (stdSimplex.δ i) := by
  have h := straighteningJoinedSimplex_restrict edge (𝟙 _) (SimplexCategory.δ i)
    (𝟙 (Δ[1] : SSet.{u}))
  rw [joinedCoface, Category.comp_id] at h
  exact h

example :
    (straighteningJoinedSimplex edge (𝟙 _) (𝟙 (Δ[1] : SSet.{u}))).obj
        (vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (stdSimplex.map (inr' ⦋1⦌ ⦋0⦌)))) =
      coherentRelativeConeApex edge (𝟙 _) :=
  straighteningJoinedSimplex_apex edge (𝟙 _) (𝟙 (Δ[1] : SSet.{u}))

-- The slice map from the edge to the base transports the literal joined diagram.
example :
    straighteningJoinedSimplex edge (𝟙 _) (𝟙 (Δ[1] : SSet.{u})) ≫
        coherentRelativeConeMap (q := 𝟙 (Δ[2] : SSet.{u})) edge (Category.comp_id edge) (𝟙 _) =
      straighteningJoinedSimplex (𝟙 _) (𝟙 _) edge := by
  simpa only [Category.id_comp] using
    straighteningJoinedSimplex_naturality (q := 𝟙 (Δ[2] : SSet.{u})) (𝟙 _)
      (𝟙 (Δ[1] : SSet.{u})) edge (Category.comp_id edge)

end StraighteningJoinedSimplicesExamples
