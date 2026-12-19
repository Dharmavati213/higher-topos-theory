module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra HigherToposTheory

universe v u w w'

-- The Book constructor keeps the caller's three morphism classes.
example {C : Type u} [Category.{v} C] [cof : CategoryWithCofibrations C]
    [fib : CategoryWithFibrations C] [we : CategoryWithWeakEquivalences C]
    (h : ModelCategoryAxioms.{v, u, w, w'} C) :
    h.toModelCategory.categoryWithCofibrations = cof ∧
      h.toModelCategory.categoryWithFibrations = fib ∧
      h.toModelCategory.categoryWithWeakEquivalences = we :=
  ⟨rfl, rfl, rfl⟩

example : List Lean.Name := [
  ``HigherToposTheory.modelCategoryAxioms_of_modelCategory,
  ``HomotopicalAlgebra.mem_trivialCofibrations_iff,
  ``HomotopicalAlgebra.mem_trivialFibrations_iff,
  ``HomotopicalAlgebra.isCofibrant_iff,
  ``HomotopicalAlgebra.isFibrant_iff]
