import HigherToposTheory

/-! Root-import regressions for HTT Proposition 4.1.1.7 and the implications
(1) ⇒ (2) and (1) ⇒ (3) of Proposition 4.1.1.8. -/

open CategoryTheory Limits HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial IsColimitCocone
  joinExtensionsRestrict)
open scoped Simplicial

universe u

namespace CofinalUndercategoriesTests

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

private theorem isCofinal_point_one : IsCofinal (point.{u} 1) := by
  rw [show point.{u} 1 = stdSimplex.δ 0 from stdSimplex.δ_zero_eq_const.symm]
  exact isCofinal_terminalEndpoint

-- The collapse of Δ[1] onto its final vertex is cofinal. It is not a
-- monomorphism, so 4.1.1.3(4) does not apply, and it is not an epimorphism.
private theorem isCofinal_collapse (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    IsCofinal (c ≫ point.{u} 1) :=
  (isCofinal_stdSimplexOne_toPoint c).comp isCofinal_point_one

/-! ### Proposition 4.1.1.7 -/

-- The endpoint {1} ⊆ Δ[1], an edge of a quasicategory and any vertex.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict p (point 1) (SSet.const x)) :=
  isCofinal_point_one.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict p _

-- Both strict fibers are Kan complexes.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) (x : C _⦋0⦌) :
    (simplicialUndercategoryFiber p (SSet.const x)).KanComplex ∧
      (simplicialUndercategoryFiber (point 1 ≫ p) (SSet.const x)).KanComplex :=
  ⟨kanComplex_simplicialUndercategoryFiber _ _, kanComplex_simplicialUndercategoryFiber _ _⟩

-- A concrete instance: the identity diagram of the quasicategory Δ[1], over
-- either of its vertices.
example (i : Fin 2) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict (𝟙 (Δ[1] : SSet.{u})) (point 1) (point i)) :=
  isCofinal_point_one.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict _ _

-- The collapse to a point, which is cofinal and not a monomorphism, restricts
-- the fibers of the undercategory of a vertex.
example {C : SSet.{u}} [C.Quasicategory] (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (a x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict (SSet.const a) c (SSet.const x)) :=
  IsCofinal.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict
    (isCofinal_stdSimplexOne_toPoint c) _ _

-- The collapse of Δ[1] onto its final vertex.
example {C : SSet.{u}} [C.Quasicategory] (c : (Δ[1] : SSet.{u}) ⟶ Δ[0])
    (p : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict p (c ≫ point 1) x) :=
  (isCofinal_collapse c).hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict p x

/-! ### Proposition 4.1.1.8, (1) ⇒ (2) in the shared test -/

example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)) :=
  isCofinal_point_one.categoricalEquivalences_simplicialUndercategoryRestrict p

example {C : SSet.{u}} [C.Quasicategory] (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (a : C _⦋0⦌) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := c ≫ SSet.const a) (SSet.const a) c (𝟙 C) (by simp)) :=
  (isCofinal_stdSimplexOne_toPoint c).categoricalEquivalences_simplicialUndercategoryRestrict _

/-! ### Proposition 4.1.1.8, (1) ⇒ (2) for Definition 1.1.5.14 -/

example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)) :=
  isCofinal_point_one.isCategoricalEquivalence_simplicialUndercategoryRestrict p

example {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) :=
  hv.isCategoricalEquivalence_simplicialUndercategoryRestrict p

/-! ### Proposition 4.1.1.8, (1) ⇒ (3) -/

-- A cocone on an edge is a colimit exactly when its restriction to the final
-- vertex is a colimit of that vertex.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[1] : SSet.{u}) ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInitial (simplicialUndercategory p) c ↔
      IsInitial (simplicialUndercategory (point 1 ≫ p))
        ((simplicialUndercategoryChange (r := point 1 ≫ p) p (point 1) (𝟙 C) (by simp)).app _ c) :=
  isCofinal_point_one.isInitial_simplicialUndercategoryRestrict_iff p c

-- Only the forward implication (3) is asserted in the source.
example {C : SSet.{u}} [C.Quasicategory] (c₀ : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (a : C _⦋0⦌)
    (c : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hc : IsInitial (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) c) :
    IsInitial (simplicialUndercategory (c₀ ≫ SSet.const a))
      ((simplicialUndercategoryChange (r := c₀ ≫ SSet.const a) (SSet.const a) c₀ (𝟙 C)
        (by simp)).app _ c) :=
  ((isCofinal_stdSimplexOne_toPoint c₀).isInitial_simplicialUndercategoryRestrict_iff _ c).1 hc

-- The Book statement is the shared colimit-cocone statement: the Book
-- undercategory is the shared simplicial set of cocones.
example {K C : SSet.{u}} (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsColimitCocone p c ↔ IsInitial (simplicialUndercategory p) c :=
  Iff.rfl

example {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsColimitCocone p c ↔ IsColimitCocone (v ≫ p) ((joinExtensionsRestrict v p).app _ c) :=
  ((isCofinal_iff_isRightCofinal v).1 hv).isColimitCocone_iff p c

end CofinalUndercategoriesTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict,
  ``HigherToposTheory.IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict]
