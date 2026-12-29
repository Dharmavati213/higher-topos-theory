module

import HigherToposTheory.Chapter5.ProductJoinPushout

/-!
With `K = Δ¹` and `A = B = Δ⁰`, the two vertices over the right join point
are distinct in `K × (A ⋆ B)`. The original collapse sends both to the right
join point, and the map out of the actual pushout has that same value.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open HigherToposTheory
open scoped Simplicial

namespace ProductJoinPushoutExample

noncomputable section

local instance : ModelCategory SSet.{0} := joyalModelCategory

private abbrev K : SSet := Δ[1]
private abbrev P : SSet := Δ[0]

private def rightVertex (i : Fin 2) : P ⟶ K ⊗ P :=
  lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (𝟙 P)

private def beforeCollapse (i : Fin 2) : P ⟶ K ⊗ simplicialJoin P P :=
  rightVertex i ≫ (K ◁ simplicialJoinInr P P)

example : beforeCollapse 0 ≠ beforeCollapse 1 := by
  intro h
  have h' := congrArg (· ≫ fst K (simplicialJoin P P)) h
  simp only [beforeCollapse, Category.assoc, whiskerLeft_fst, rightVertex, lift_fst] at h'
  have he := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0)
    (SSet.stdSimplex.map_injective h')
  exact (by decide : (0 : Fin 2) ≠ 1) he

private theorem collapse_rightVertex (i : Fin 2) :
    beforeCollapse i ≫ productJoinCollapse K P P = simplicialJoinInr (K ⊗ P) P := by
  rw [beforeCollapse, Category.assoc, productJoinCollapse_inr, rightVertex, lift_snd_assoc,
    Category.id_comp]

example (i : Fin 2) :
    beforeCollapse i ≫ productJoinCollapse K P P = simplicialJoinInr (K ⊗ P) P :=
  collapse_rightVertex i

example (i : Fin 2) :
    beforeCollapse i ≫ pushout.inl (K ◁ simplicialJoinInr P P) (snd K P) ≫
      productJoinPushoutComparison K P P = simplicialJoinInr (K ⊗ P) P := by
  rw [inl_productJoinPushoutComparison, collapse_rightVertex]

example :
    SSet.categoricalEquivalences (productJoinPushoutComparison K P P) :=
  categoricalEquivalences_productJoinPushoutComparison K P P

-- A resolved representative of either distinct right vertex has the same image under
-- the actual weak-equivalence comparison in the Joyal model structure.
example (i : Fin 2) (R : CofibrantSpanResolution (K ◁ simplicialJoinInr P P) (snd K P))
    (v : P ⟶ R.left) (hv : v ≫ R.π₀ = beforeCollapse i) :
    WeakEquivalence (R.comparison (productJoinSquare K P P)) ∧
      v ≫ pushout.inl R.i R.j ≫ R.comparison (productJoinSquare K P P) =
        simplicialJoinInr (K ⊗ P) P := by
  refine ⟨(isHomotopyPushout_iff _ R).1 (isHomotopyPushout_productJoinSquare K P P), ?_⟩
  rw [CofibrantSpanResolution.inl_comparison, ← Category.assoc, hv]
  exact collapse_rightVertex i

end

end ProductJoinPushoutExample
