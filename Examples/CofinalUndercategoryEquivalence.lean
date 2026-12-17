module

import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence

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

-- (1) ⇒ (3) for the endpoint {1} ⊆ Δ[1]: a cocone on an edge of a quasicategory is initial in
-- the printed sense exactly when its restriction to the target is.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)).app _ c) :=
  isCofinal_point_one.isHInitial_simplicialUndercategoryRestrict_iff p c

end CofinalUndercategoryEquivalenceImportTests
