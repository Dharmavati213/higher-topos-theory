module

import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence

/-!
Narrow-import witnesses for the implication from (1) to (2) of HTT Proposition 4.1.1.8, with (2)
in the sense of Definition 1.1.5.14. Run with
`lake env lean -DwarningAsError=true tests/CofinalUndercategoryEquivalenceImports.lean` after
building the Book.

The module alone supplies cofinality, the Book undercategories, their restriction and the
predicate of Definition 1.1.5.14. This file is itself a module, so it sees only what the module
exports.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CofinalUndercategoryEquivalenceImportTests

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

private theorem isCofinal_point_one : IsCofinal (point.{u} 1) := by
  rw [show point.{u} 1 = stdSimplex.δ 0 from stdSimplex.δ_zero_eq_const.symm]
  exact isCofinal_terminalEndpoint

-- The endpoint {1} ⊆ Δ[1] and an edge of a quasicategory.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)) :=
  isCofinal_point_one.isCategoricalEquivalence_simplicialUndercategoryRestrict p

example {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) :=
  hv.isCategoricalEquivalence_simplicialUndercategoryRestrict p

end CofinalUndercategoryEquivalenceImportTests

/-! ### Axiom audit -/

-- HTT Proposition 4.1.1.8, (1) ⇒ (2), for Definition 1.1.5.14.
#print axioms IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict
