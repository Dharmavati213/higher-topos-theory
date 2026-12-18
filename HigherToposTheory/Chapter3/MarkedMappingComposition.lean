module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces

/-!
# Composition of marked mapping objects in a slice

Composition is obtained by applying the first family, keeping the parameter
of the second family, and then applying the second. This is the composition
used with strong homotopies over a base in
[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory CartesianMonoidalCategory
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

/-- Compose the two marked families over the base using the actual slice mapping objects. -/
noncomputable def markedMapOverComp {S : SSet.{u}} (X Y Z : MarkedSSetOver S) :
    markedMapOver X Y ⊗ markedMapOver Y Z ⟶ markedMapOver X Z := by
  let A := markedMapOver X Y
  let B := markedMapOver Y Z
  let ev₁ := markedMapOverEquiv X Y A (𝟙 A)
  let ev₂ := markedMapOverEquiv Y Z B (𝟙 B)
  refine (markedMapOverEquiv X Z (A ⊗ B)).symm
    ⟨lift (lift (fst X.left (A ⊗ B)) (snd X.left (A ⊗ B) ≫ fst A B) ≫ ev₁.1)
      (snd X.left (A ⊗ B) ≫ snd A B) ≫ ev₂.1, ?_⟩
  rw [Category.assoc, ev₂.2, lift_fst_assoc, Category.assoc, ev₁.2, lift_fst_assoc]

/-- For a common parameter, the transpose of the composed families applies the first
family, pairs its value with the original parameter, and applies the second family. -/
theorem markedMapOverEquiv_comp_families {S : SSet.{u}} (X Y Z : MarkedSSetOver S)
    {K : MarkedSSet.{u}} (a : K ⟶ markedMapOver X Y) (b : K ⟶ markedMapOver Y Z) :
    (markedMapOverEquiv X Z K (lift a b ≫ markedMapOverComp X Y Z)).1 =
      lift (markedMapOverEquiv X Y K a).1 (snd X.left K) ≫ (markedMapOverEquiv Y Z K b).1 := by
  let A := markedMapOver X Y
  let B := markedMapOver Y Z
  let ev₁ := markedMapOverEquiv X Y A (𝟙 A)
  let ev₂ := markedMapOverEquiv Y Z B (𝟙 B)
  rw [markedMapOverEquiv_comp, markedMapOverComp, Equiv.apply_symm_apply]
  dsimp only
  have hparam :
      (X.left ◁ lift a b) ≫ lift (fst X.left (A ⊗ B)) (snd X.left (A ⊗ B) ≫ fst A B) =
        X.left ◁ a := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, whiskerLeft_fst, whiskerLeft_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
        lift_fst, whiskerLeft_snd]
  have ha : X.left ◁ a ≫ ev₁.1 = (markedMapOverEquiv X Y K a).1 := by
    rw [← markedMapOverEquiv_comp, Category.comp_id]
  have hb : Y.left ◁ b ≫ ev₂.1 = (markedMapOverEquiv Y Z K b).1 := by
    rw [← markedMapOverEquiv_comp, Category.comp_id]
  have hpair :
      (X.left ◁ lift a b) ≫ lift
        (lift (fst X.left (A ⊗ B)) (snd X.left (A ⊗ B) ≫ fst A B) ≫ ev₁.1)
        (snd X.left (A ⊗ B) ≫ snd A B) =
      lift (markedMapOverEquiv X Y K a).1 (snd X.left K) ≫ Y.left ◁ b := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, hparam, ha, Category.assoc,
        whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
        lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
  exact (Category.assoc _ _ _).symm.trans (by rw [hpair, Category.assoc, hb])

end HigherToposTheory.MarkedSSet
