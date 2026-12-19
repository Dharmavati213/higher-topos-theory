module

import HigherToposTheory

/-! The usual root import supplies boundary lifting from the higher-horn criterion. -/

open CategoryTheory Opposite SSet MorphismProperty HigherToposTheory
open scoped Simplicial

universe u

example {X Y : SSet.{u}} [Y.KanComplex] (f : X ⟶ Y)
    (hv : Function.Bijective (f.app (op ⦋0⦌)))
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), HasLiftingProperty (horn (n + 2) i).ι f)
    (hf : simplicialGeometricWeakEquivalences f)
    {a : (∂Δ[1] : SSet) ⟶ X} {b : (Δ[1] : SSet) ⟶ Y}
    (sq : CommSq a (boundary 1).ι f b) :
    ∃ e : (Δ[1] : SSet) ⟶ X, (boundary 1).ι ≫ e = a ∧ e ≫ f = b := by
  have htriv := trivialKanFibrations_of_bijective_vertices_of_higher_horn_lifts f hv h hf
  let : HasLiftingProperty (boundary.{u} 1).ι f := (trivialKanFibrations_iff f).1 htriv 1
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
