module

import HigherToposTheory

/-!
Root-import checks for the edges of functor simplicial sets. The two simp
lemmas compute the homotopy of an edge and the edge of a homotopy.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``functorSimplicialSetEdgeEquiv,
  ``functorSimplicialSetEdgeEquiv_apply_h,
  ``functorSimplicialSetEdgeEquiv_symm_apply_edge
]

/-- A unit transformation of HTT Definition 5.2.2.7 is an edge of the functor
simplicial set from the identity to the composite, and its homotopy is the
product map of that edge. -/
example {C D : SSet.{u}} (f : C ⟶ D) (g : D ⟶ C) (η : AdjunctionUnitTransformation f g) :
    ((functorSimplicialSetEdgeEquiv (𝟙 C) (f ≫ g)).symm η).edge =
      (functorSimplicialSetSimplexEquiv C C ⦋1⦌).symm η.h := by
  simp
