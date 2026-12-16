import HigherToposTheory

/-!
Root-import regressions for HTT Theorem 4.1.3.1 and Proposition 4.1.1.3(3).
Run with `lake env lean -DwarningAsError=true tests/QuillenTheoremA.lean`
after building the Book.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace QuillenTheoremATests
noncomputable section

-- Weak contractibility asks that the realization of `X ⟶ Δ[0]` is a weak
-- homotopy equivalence of topological spaces.
example (X : SSet.{u}) :
    HigherToposTheory.IsWeaklyContractible X ↔
      IsWeakHomotopyEquivalence (toTop.map (stdSimplex.isTerminalObj₀.from X)).hom :=
  Iff.rfl

example (X : SSet.{u}) :
    HigherToposTheory.IsWeaklyContractible X ↔
      LeanFormalizations.Quasicategories.IsWeaklyContractible X :=
  isWeaklyContractible_iff_shared X

-- The undercategory of a vertex is the Book undercategory at that simplex, and
-- its projection is the shared join-extension projection.
example {D : SSet.{u}} (d : D _⦋0⦌) :
    simplicialUndercategoryAtSimplex d = simplicialUndercategory (SSet.const d : Δ[0] ⟶ D) := by
  rw [simplicialUndercategoryAtSimplex, yonedaEquiv_symm_zero]

example {D : SSet.{u}} (d : D _⦋0⦌) :
    (simplicialUndercategoryIsoShared (SSet.const d : Δ[0] ⟶ D)).hom ≫
        LeanFormalizations.Quasicategories.joinExtensionsProjection (SSet.const d) =
      simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ D) :=
  simplicialUndercategoryIsoShared_projection _

-- Theorem 4.1.3.1 with the comma object written as an explicit pullback.
example {C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) :
    IsCofinal f ↔ ∀ d : D _⦋0⦌, HigherToposTheory.IsWeaklyContractible
      (pullback f (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ D))) :=
  isCofinal_iff_isWeaklyContractible_pullback f

-- Over a cofinal map every comma object is weakly contractible.
example {C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) (hf : IsCofinal f) (d : D _⦋0⦌) :
    HigherToposTheory.IsWeaklyContractible
      (pullback f (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ D))) :=
  (isCofinal_iff_isWeaklyContractible_pullback f).1 hf d

-- The dual statement for the shared left cofinality test and the overcategory.
example {C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) :
    LeanFormalizations.Quasicategories.IsLeftCofinal f ↔
      ∀ d : D _⦋0⦌, HigherToposTheory.IsWeaklyContractible
        (pullback f (simplicialOvercategoryProjection (SSet.const d : Δ[0] ⟶ D))) :=
  isLeftCofinal_iff_isWeaklyContractible_pullback f

-- Proposition 4.1.1.3(3) for the Book cofinal maps of §4.1.1.
example : simplicialGeometricWeakEquivalences (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  simplicialGeometricWeakEquivalences_of_isCofinal isCofinal_terminalEndpoint

example (g : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : simplicialGeometricWeakEquivalences g :=
  simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_stdSimplexOne_toPoint g)

-- Weak homotopy equivalences are inverted by Kan replacement.
example {S T : SSet.{u}} (f : S ⟶ T) (hf : IsCofinal f) :
    IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f) :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f
    (simplicialGeometricWeakEquivalences_of_isCofinal hf)

-- A cofinal map transfers weak contractibility in both directions.
example {S T : SSet.{u}} (f : S ⟶ T) (hf : IsCofinal f) :
    HigherToposTheory.IsWeaklyContractible S ↔ HigherToposTheory.IsWeaklyContractible T :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal hf)

-- The simplicial form of Corollary 4.1.3.3.
example {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (h : ∀ d : (nerve D) _⦋0⦌, HigherToposTheory.IsWeaklyContractible
      (pullback (nerveMap F) (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ nerve D)))) :
    simplicialGeometricWeakEquivalences (nerveMap F) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible F h

end
end QuillenTheoremATests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
  ``HigherToposTheory.isWeaklyContractible_iff_shared,
  ``HigherToposTheory.isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences,
  ``HigherToposTheory.isWeaklyContractible_iff_of_iso,
  ``HigherToposTheory.isCofinal_iff_isWeaklyContractible_pullback,
  ``HigherToposTheory.isLeftCofinal_iff_isWeaklyContractible_pullback,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isRightAnodyne,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isCofinal,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible]
