module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Simplices of linearly ordered sets

[HTT Notation A.2.7.2, p. 828](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=846) identifies the simplices of Δ^J with monotone maps into J.
The standard simplices and their Yoneda equivalence use the existing Mathlib
constructions.
-/

@[expose] public section

open CategoryTheory Opposite

open scoped Simplicial

namespace HigherToposTheory

universe u

/-- The ordered simplex Δ^J of HTT Notation A.2.7.2. -/
abbrev orderedSimplex (J : Type u) [LinearOrder J] : SSet.{u} := nerve J

variable {J : Type u} [LinearOrder J]

/-- The simplices of Δ^J are monotone maps from the finite ordinal into J. -/
def orderedSimplexEquiv (n : SimplexCategory) :
    (orderedSimplex J).obj (op n) ≃ (Fin (n.len + 1) →o J) :=
  OrderHom.equivFunctor.symm

/-- Restriction in Δ^J precomposes the corresponding monotone map. -/
theorem orderedSimplexEquiv_map {m n : SimplexCategory} (f : m ⟶ n)
    (x : (orderedSimplex J).obj (op n)) :
    orderedSimplexEquiv m ((orderedSimplex J).map f.op x) =
      (orderedSimplexEquiv n x).comp f.toOrderHom :=
  rfl

/-- The standard-simplex nerve isomorphism sends a simplex to the same monotone
map with its values lifted to the target universe. -/
theorem orderedSimplexEquiv_isoNerve_hom_apply {n m : ℕ}
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)) :
    (orderedSimplexEquiv (J := ULift.{u} (Fin (n + 1))) ⦋m⦌
      ((SSet.stdSimplex.isoNerve n).hom.app (op ⦋m⦌) x) i).down = x i :=
  rfl

end HigherToposTheory
