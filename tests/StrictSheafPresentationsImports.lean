module

import HigherToposTheory.Chapter7.StrictSheafPresentations

/-!
Import and exposure check for `HigherToposTheory.Chapter7.StrictSheafPresentations`.
-/

open CategoryTheory HigherToposTheory Opposite SSet

universe u

example : List Lean.Name := [
  ``exists_strictPresheafDiagram_areHomotopic]

-- The strict diagram can replace the given one in a question which is invariant under equivalence.
example {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B] (φ : P ≃o B)
    (Q : (nerve Pᵒᵖ ⟶ spaces.{u}) → Prop) (hQ : ∀ F F', AreHomotopic F F' → Q F' → Q F)
    (h : ∀ (G : Bᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex),
      Q (strictPresheafDiagram φ G hG)) (F : nerve Pᵒᵖ ⟶ spaces.{u}) : Q F := by
  obtain ⟨G, hG, e⟩ := exists_strictPresheafDiagram_areHomotopic φ F
  exact hQ _ _ e (h G hG)
