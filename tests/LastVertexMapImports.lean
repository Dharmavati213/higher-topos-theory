module
import HigherToposTheory.Chapter4.LastVertexMap

/-!
Narrow-import witnesses for the last-vertex map `N(Δ/K) ⟶ K`.
Run with `lake env lean -DwarningAsError=true tests/LastVertexMapImports.lean`
after building the Book.

The module alone supplies the last-vertex map, its naturality, the description of `N(Δ/K)` as
the realization of `⦋n⦌ ↦ N(Δ/Δ[n])` with its colimit preservation, the weak homotopy
equivalence, and the resulting criterion for `N(Δ/K)` to be weakly contractible. This file is
itself a module, so the checks by `rfl` use only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace LastVertexMapImportTests
noncomputable section

variable {K L : SSet.{u}} {n : ℕ}

/-! ### Exported descriptions -/

example (c : ComposableArrows (CategoryOfSimplices K) n) :
    (categoryOfSimplicesLastVertex K).app (op ⦋n⦌) c =
      yonedaEquiv (CategoryOfSimplices.lastVertexSimplex c) :=
  rfl

example (c : ComposableArrows (CategoryOfSimplices K) n) :
    CategoryOfSimplices.lastVertexSimplex c =
      stdSimplex.map (SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c)) ≫
        c.right.simplex :=
  rfl

example (c : ComposableArrows (CategoryOfSimplices K) n) (i : Fin (n + 1)) :
    CategoryOfSimplices.chainLastVertices c i =
      CategoryOfSimplices.lastVertexImage (c.map (homOfLE (Fin.le_last i))).hom.left :=
  rfl

example {m d : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[d]) :
    CategoryOfSimplices.lastVertexImage f =
      (stdSimplex.fullyFaithful.preimage f).toOrderHom (Fin.last m) :=
  rfl

example (c : ComposableArrows (CategoryOfSimplices K) n) (i : Fin (n + 1)) :
    (CategoryOfSimplices.overLast c).obj i =
      CategoryOfSimplices.mk (c.map (homOfLE (Fin.le_last i))).hom.left :=
  rfl

example {i j : Fin (n + 1)} (c : ComposableArrows (CategoryOfSimplices K) n) (f : i ⟶ j) :
    ((CategoryOfSimplices.overLast c).map f).hom.left = (c.map f).hom.left :=
  rfl

-- Composing with a simplex does not change the chain over the last object.
example {d : ℕ} (σ : (Δ[d] : SSet.{u}) ⟶ K)
    (c : ComposableArrows (CategoryOfSimplices (Δ[d] : SSet.{u})) n) :
    CategoryOfSimplices.overLast (((CategoryOfSimplices.map σ).mapComposableArrows n).obj c) =
      CategoryOfSimplices.overLast c :=
  rfl

example : categoryOfSimplicesNerve.{u}.obj K = nerve (CategoryOfSimplices K) := rfl

example (f : K ⟶ L) : categoryOfSimplicesNerve.map f = nerveMap (CategoryOfSimplices.map f) :=
  rfl

example : categoryOfSimplicesLastVertexNatTrans.{u}.app K = categoryOfSimplicesLastVertex K :=
  rfl

example (d : SimplexCategory) :
    categoryOfSimplicesWeightsLastVertex.{u}.app d =
      categoryOfSimplicesLastVertex (stdSimplex.obj d) :=
  rfl

/-! ### Exported theorems -/

example (d : SimplexCategory) :
    (stdSimplex.leftKanExtensionUnit categoryOfSimplicesWeights.{u}).app d ≫
      categoryOfSimplicesNerveIso.hom.app (stdSimplex.obj d) = 𝟙 _ :=
  leftKanExtensionUnit_comp_categoryOfSimplicesNerveIso_hom d

-- A simplex `Δ[n]` is weakly contractible, so the nerve of `Δ/Δ[n]` is too, through the
-- general criterion rather than the terminal object.
example (n : ℕ) : IsWeaklyContractible (nerve (CategoryOfSimplices (Δ[n] : SSet.{u}))) :=
  (isWeaklyContractible_nerve_categoryOfSimplices_iff _).2 (isWeaklyContractible_stdSimplex _)

/-! ### Exported instances -/

example : categoryOfSimplicesNerve.{u}.IsLeftKanExtension (𝟙 categoryOfSimplicesWeights.{u}) :=
  inferInstance

example : PreservesColimits categoryOfSimplicesNerve.{u} := inferInstance

example : categoryOfSimplicesNerve.{u}.PreservesMonomorphisms := inferInstance

end
end LastVertexMapImportTests

example : List Lean.Name := [
  ``HigherToposTheory.categoryOfSimplicesLastVertex_app_vertex,
  ``HigherToposTheory.CategoryOfSimplices.lastVertexSimplex_map,
  ``HigherToposTheory.CategoryOfSimplices.overLast_comp_map,
  ``HigherToposTheory.categoryOfSimplicesLastVertex_naturality,
  ``HigherToposTheory.categoryOfSimplicesNerveIso_hom_comp_lastVertex,
  ``HigherToposTheory.isWeaklyContractible_nerve_categoryOfSimplices_stdSimplex,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex,
  ``HigherToposTheory.isWeaklyContractible_nerve_categoryOfSimplices_iff,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isWeaklyContractible]
