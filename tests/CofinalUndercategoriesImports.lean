import HigherToposTheory.Chapter4.CofinalUndercategories

/-! Narrow-import regressions for HTT Proposition 4.1.1.7 and the implications
(1) ⇒ (2) and (1) ⇒ (3) of Proposition 4.1.1.8. -/

open CategoryTheory Limits HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial)
open scoped Simplicial

universe u

namespace CofinalUndercategoriesImportTests

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

private theorem isCofinal_point_one : IsCofinal (point.{u} 1) := by
  rw [show point.{u} 1 = stdSimplex.δ 0 from stdSimplex.δ_zero_eq_const.symm]
  exact isCofinal_terminalEndpoint

-- Proposition 4.1.1.7 for the endpoint {1} ⊆ Δ[1] and an edge of a quasicategory.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict p (point 1) (SSet.const x)) :=
  isCofinal_point_one.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict p _

-- Proposition 4.1.1.7 for the collapse of Δ[1] to a point.
example {C : SSet.{u}} [C.Quasicategory] (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (a x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict (SSet.const a) c (SSet.const x)) :=
  IsCofinal.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict
    (isCofinal_stdSimplexOne_toPoint c) _ _

-- Proposition 4.1.1.8, (1) ⇒ (2), in the shared categorical-equivalence test.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)) :=
  isCofinal_point_one.categoricalEquivalences_simplicialUndercategoryRestrict p

-- Proposition 4.1.1.8, (1) ⇒ (2), for Definition 1.1.5.14.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)) :=
  isCofinal_point_one.isCategoricalEquivalence_simplicialUndercategoryRestrict p

-- Proposition 4.1.1.8, (1) ⇒ (3).
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInitial (simplicialUndercategory p) c) :
    IsInitial (simplicialUndercategory (point 1 ≫ p))
      ((simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)).app _ c) :=
  (isCofinal_point_one.isInitial_simplicialUndercategoryRestrict_iff p c).1 hc

-- Restriction along a trivial Kan fibration, a public step of both proofs.
example {Y K C : SSet.{u}} [C.Quasicategory] {g : Y ⟶ K} (hg : trivialKanFibrations g)
    (p : K ⟶ C) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict p g (SSet.const x)) :=
  hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict_of_trivialKanFibrations hg p _

example {Y K C : SSet.{u}} [C.Quasicategory] {g : Y ⟶ K} (hg : trivialKanFibrations g)
    (p : K ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := g ≫ p) p g (𝟙 C) (by simp)) :=
  categoricalEquivalences_simplicialUndercategoryRestrict_of_trivialKanFibrations hg p

end CofinalUndercategoriesImportTests

-- HTT Proposition 4.1.1.8, (1) ⇒ (2).
#print axioms HigherToposTheory.IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict
#print axioms HigherToposTheory.IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict
