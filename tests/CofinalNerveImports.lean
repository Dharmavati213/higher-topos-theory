module

import HigherToposTheory.Chapter4.CofinalNerve

/-!
Narrow-import witnesses for HTT Proposition 4.2.3.14. Run with
`lake env lean -DwarningAsError=true tests/CofinalNerveImports.lean` after building the Book.

The module alone supplies the cofinality of the last-vertex map `N(Δ/K) ⟶ K`, on standard
simplices and in general, and the existence of a cofinal map from the nerve of a small category.
This file is itself a module, so it sees only what the module exports.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace CofinalNerveImportTests

example (n : ℕ) : IsCofinal (categoryOfSimplicesLastVertex (Δ[n] : SSet.{u})) :=
  isCofinal_categoryOfSimplicesLastVertex_stdSimplex n

example (K : SSet.{u}) : IsCofinal (categoryOfSimplicesLastVertex K) :=
  isCofinal_categoryOfSimplicesLastVertex K

example (K : SSet.{u}) : ∃ (I : Type u) (_ : SmallCategory I) (f : nerve I ⟶ K), IsCofinal f :=
  exists_isCofinal_nerve K

-- The category of simplices is a witness.
example (K : SSet.{u}) : ∃ f : nerve (CategoryOfSimplices K) ⟶ K, IsCofinal f :=
  ⟨_, isCofinal_categoryOfSimplicesLastVertex K⟩

end CofinalNerveImportTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_categoryOfSimplicesLastVertex_stdSimplex,
  ``HigherToposTheory.isCofinal_categoryOfSimplicesLastVertex,
  ``HigherToposTheory.exists_isCofinal_nerve]
