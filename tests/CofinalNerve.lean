import HigherToposTheory

/-!
Root-import regressions for HTT Proposition 4.2.3.14 (unit G-U3 of hub tracker #1940). Run with
`lake env lean -DwarningAsError=true tests/CofinalNerve.lean` after building the Book.

* The base case at `Δ[0]` and `Δ[2]`, with the negative control that the first-vertex inclusion
  `Δ[0] ⟶ Δ[1]` is not cofinal.
* The horn `Λ[2, 1]` and the boundary `∂Δ[2]`, which are not standard simplices, through the
  general theorem and through the existence statement.
* The weak homotopy equivalence of `HigherToposTheory.Chapter4.LastVertexMap` recovered from
  cofinality by HTT Proposition 4.1.1.3(3).
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace CofinalNerveTests

-- The base case at `Δ[0]` and `Δ[2]`.
example : IsCofinal (categoryOfSimplicesLastVertex (Δ[0] : SSet.{u})) :=
  isCofinal_categoryOfSimplicesLastVertex_stdSimplex 0

example : IsCofinal (categoryOfSimplicesLastVertex (Δ[2] : SSet.{u})) :=
  isCofinal_categoryOfSimplicesLastVertex_stdSimplex 2

-- Negative control: the first-vertex inclusion `Δ[0] ⟶ Δ[1]` is not cofinal, so the base case
-- depends on using the last vertex.
example : ¬ IsCofinal (stdSimplex.{u}.δ (1 : Fin 2)) :=
  not_isCofinal_initialEndpoint

-- The general theorem at a horn and at a boundary.
example : IsCofinal (categoryOfSimplicesLastVertex (Λ[2, 1] : SSet.{u})) :=
  isCofinal_categoryOfSimplicesLastVertex _

example : IsCofinal (categoryOfSimplicesLastVertex (∂Δ[2] : SSet.{u})) :=
  isCofinal_categoryOfSimplicesLastVertex _

-- HTT Proposition 4.2.3.14 at the horn, with a small category in the universe of the horn.
example : ∃ (I : Type u) (_ : SmallCategory I) (f : nerve I ⟶ (Λ[2, 1] : SSet.{u})),
    IsCofinal f :=
  exists_isCofinal_nerve _

-- The cofinal map of the existence statement is a weak homotopy equivalence.
example (K : SSet.{u}) : ∃ (I : Type u) (_ : SmallCategory I) (f : nerve I ⟶ K),
    simplicialGeometricWeakEquivalences f := by
  obtain ⟨I, _, f, hf⟩ := exists_isCofinal_nerve K
  exact ⟨I, inferInstance, f, simplicialGeometricWeakEquivalences_of_isCofinal hf⟩

-- The weak homotopy equivalence of the last-vertex map also follows from cofinality.
example (K : SSet.{u}) : simplicialGeometricWeakEquivalences (categoryOfSimplicesLastVertex K) :=
  simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_categoryOfSimplicesLastVertex K)

end CofinalNerveTests
