import HigherToposTheory

/-!
Root-import regressions for the last-vertex map `N(Δ/K) ⟶ K`, the identification of
`K ↦ N(Δ/K)` with the realization of `⦋n⦌ ↦ N(Δ/Δ[n])`, and the weak homotopy equivalence.
Run with `lake env lean -DwarningAsError=true tests/LastVertexMap.lean` after building the Book.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace LastVertexMapTests
noncomputable section

/-! ### A chain of length one in `Δ/Δ[2]` -/

/-- The face `d² : Δ[1] ⟶ Δ[2]`, spanned by the vertices `0` and `1`, as a morphism of
`Δ/Δ[2]` to the top simplex. -/
abbrev face :
    CategoryOfSimplices.mk (stdSimplex.{u}.map (SimplexCategory.δ (2 : Fin 3))) ⟶
      CategoryOfSimplices.mk (𝟙 (Δ[2] : SSet.{u})) :=
  CategoryOfSimplices.homMk (stdSimplex.map (SimplexCategory.δ 2)) (Category.comp_id _)

/-- The chain `d² ⟶ 𝟙` of `Δ/Δ[2]`. -/
abbrev chain : ComposableArrows (CategoryOfSimplices (Δ[2] : SSet.{u})) 1 :=
  ComposableArrows.mk₁ face

-- The last vertex of the face is `1` and that of the top simplex is `2`, so the chain goes to
-- the edge from `1` to `2`.
example : (categoryOfSimplicesLastVertex (Δ[2] : SSet.{u})).app (op ⦋1⦌) chain 0 = 1 := by
  decide

example : (categoryOfSimplicesLastVertex (Δ[2] : SSet.{u})).app (op ⦋1⦌) chain 1 = 2 := by
  decide

-- The same vertices through the general description of vertices.
example (i : Fin 2) :
    (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
        ((categoryOfSimplicesLastVertex (Δ[2] : SSet.{u})).app (op ⦋1⦌) chain) =
      (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋(chain.obj i).dim⦌ (Fin.last _)).op
        (yonedaEquiv (chain.obj i).simplex) :=
  categoryOfSimplicesLastVertex_app_vertex _ 1 chain i

-- The chain over its last object is the chain itself, since the last object is the identity.
example : (CategoryOfSimplices.overLast chain.{u}).obj 0 =
    CategoryOfSimplices.mk (stdSimplex.{u}.map (SimplexCategory.δ (2 : Fin 3))) :=
  rfl

/-! ### Chains over their last object -/

section Chains

variable {K : SSet.{u}} {n : ℕ} (c : ComposableArrows (CategoryOfSimplices K) n)

-- A chain is recovered from its last simplex and the chain over it.
example : CategoryOfSimplices.overLast c ⋙ CategoryOfSimplices.map c.right.simplex = c :=
  CategoryOfSimplices.overLast_comp_map c

-- The last-vertex map on `n`-simplices.
example : (categoryOfSimplicesLastVertex K).app (op ⦋n⦌) c =
    yonedaEquiv (stdSimplex.map (SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c)) ≫
      c.right.simplex) :=
  rfl

end Chains

/-! ### Naturality and the functor `K ↦ N(Δ/K)` -/

section Functor

variable {K L : SSet.{u}} (f : K ⟶ L)

example : nerveMap (CategoryOfSimplices.map f) ≫ categoryOfSimplicesLastVertex L =
    categoryOfSimplicesLastVertex K ≫ f :=
  categoryOfSimplicesLastVertex_naturality f

example : categoryOfSimplicesNerve.{u}.obj K = nerve (CategoryOfSimplices K) := rfl

example : categoryOfSimplicesNerve.map f = nerveMap (CategoryOfSimplices.map f) := rfl

example : categoryOfSimplicesLastVertexNatTrans.{u}.app K = categoryOfSimplicesLastVertex K := rfl

example : categoryOfSimplicesWeights.{u}.obj ⦋2⦌ = nerve (CategoryOfSimplices (Δ[2] : SSet.{u})) :=
  rfl

end Functor

/-! ### The realization and colimits -/

example : categoryOfSimplicesNerve.{u}.IsLeftKanExtension (𝟙 categoryOfSimplicesWeights.{u}) :=
  inferInstance

-- The explicit identification, naturally in `K`.
example (K : SSet.{u}) :
    (stdSimplex.{u}.leftKanExtension categoryOfSimplicesWeights.{u}).obj K ≅
      nerve (CategoryOfSimplices K) :=
  categoryOfSimplicesNerveIso.app K

example : PreservesColimits categoryOfSimplicesNerve.{u} := inferInstance

example : PreservesColimitsOfShape WalkingSpan categoryOfSimplicesNerve.{u} := inferInstance

example : categoryOfSimplicesNerve.{u}.PreservesMonomorphisms := inferInstance

example : categoryOfSimplicesNerve.{u}.IsLeftAdjoint :=
  categoryOfSimplicesNerveAdjunction.isLeftAdjoint

-- A monomorphism of simplicial sets induces a monomorphism of nerves of categories of
-- simplices.
example (n : ℕ) : Mono (nerveMap (CategoryOfSimplices.map (boundary.{u} n).ι)) :=
  categoryOfSimplicesNerve.map_mono (boundary.{u} n).ι

/-! ### The weak homotopy equivalence -/

example (K : SSet.{u}) : simplicialGeometricWeakEquivalences (categoryOfSimplicesLastVertex K) :=
  simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K

example (K : SSet.{u}) : IsIso (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex K)) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K)

-- `Δ/K` has a weakly contractible nerve exactly when `K` is weakly contractible.
example (K : SSet.{u}) :
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) ↔ IsWeaklyContractible K :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K)

-- The boundary of `Δ[2]` is not a simplex, and its category of simplices has no terminal object.
example : simplicialGeometricWeakEquivalences (categoryOfSimplicesLastVertex (∂Δ[2] : SSet.{u})) :=
  simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex _

example (n : ℕ) : IsTerminal (CategoryOfSimplices.mk (𝟙 (Δ[n] : SSet.{u}))) :=
  CategoryOfSimplices.isTerminalMkId n

end
end LastVertexMapTests
