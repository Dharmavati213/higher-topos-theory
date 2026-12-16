import HigherToposTheory

/-!
Root-import regressions for the category of simplices of a diagram, its comparison functor to
the category of simplices of the vertex of a cocone, and the zigzag `N(𝒜) ⟵ N(El F) ⟶ Z`.
Run with `lake env lean -DwarningAsError=true tests/GrothendieckSimplices.lean` after building
the Book.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace GrothendieckSimplicesTests
noncomputable section

/-! ### The API on a general cocone -/

section General

variable {𝒜 : Type u} [Category.{u} 𝒜] {F : 𝒜 ⥤ SSet.{u}} {Z : SSet.{u}}
  (ι : F ⟶ (Functor.const 𝒜).obj Z) {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ Z)

example : categoryOfSimplicesFunctor.{u}.obj Z = Cat.of (CategoryOfSimplices Z) := rfl

example (a : 𝒜) (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) :
    (diagramSimplicesComparison ι).obj (DiagramSimplices.mk a x) =
      CategoryOfSimplices.mk (x ≫ ι.app a) :=
  rfl

-- The comparison functor keeps the maps of standard simplices.
example {X Y : DiagramSimplices F} (g : X ⟶ Y) :
    ((diagramSimplicesComparison ι).map g).hom.left = DiagramSimplices.homLeft g :=
  rfl

-- Restriction to the strict fibre precomposes with the structure map.
example (X : StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι)) :
    ((comparisonFiberRestriction ι z).obj X).val.1 = X.hom.hom.left ≫ X.right.simplex :=
  rfl

-- The inclusion of the strict fibre uses the identity of `z`.
example (e : ComparisonFiber ι z) :
    ((comparisonFiberInclusion ι z).obj e).hom.hom.left = 𝟙 _ :=
  rfl

example : comparisonFiberInclusion ι z ⊣ comparisonFiberRestriction ι z :=
  comparisonFiberAdjunction ι z

-- The strict fibre is equivalent to Mathlib's strict fibre.
example : (comparisonFiberToFiber ι z).IsEquivalence := inferInstance

example (h : ∀ w : CategoryOfSimplices Z,
      IsWeaklyContractible (nerve ((diagramSimplicesComparison ι).Fiber w))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesComparison ι)) :=
  simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison_of_fiber ι h

example {Z' : SSet.{u}} (g : Z ⟶ Z') :
    diagramSimplicesLastVertex (ι ≫ (Functor.const 𝒜).map g) =
      diagramSimplicesLastVertex ι ≫ g :=
  diagramSimplicesLastVertex_comp_const_map ι g

example {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F) :
    nerveMap (diagramSimplicesMap α) ≫ diagramSimplicesLastVertex ι =
      diagramSimplicesLastVertex (α ≫ ι) :=
  nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex ι α

end General

/-! ### Diagrams over a category with a terminal object -/

section Terminal

variable {𝒜 : Type u} [Category.{u} 𝒜] {t : 𝒜} (ht : IsTerminal t) (F : 𝒜 ⥤ SSet.{u})

/-- The cocone of `F` with vertex `F(t)` at a terminal object `t`. -/
def terminalCocone : F ⟶ (Functor.const 𝒜).obj (F.obj t) where
  app a := F.map (ht.from a)
  naturality a b f := by
    rw [← F.map_comp, ht.hom_ext (f ≫ ht.from b) (ht.from a)]
    simp

/-- Over a terminal object, `(t, z)` is terminal in the strict fibre over `z`. -/
def isTerminalComparisonFiber {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ F.obj t) :
    IsTerminal ((comparisonFiberFunctor (terminalCocone ht F) z).elementsMk t
      ⟨z, by simp [terminalCocone]⟩) :=
  IsTerminal.ofUniqueHom (fun e ↦ ⟨ht.from e.obj, Subtype.ext e.val.2⟩)
    (fun _ _ ↦ Functor.Elements.Hom.ext (ht.hom_ext _ _))

/-- Every strict fibre is weakly contractible for the cocone at a terminal object. -/
theorem isWeaklyContractible_comparisonFiber {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ F.obj t) :
    IsWeaklyContractible (nerve (ComparisonFiber (terminalCocone ht F) z)) :=
  isWeaklyContractible_nerve_of_isTerminal (isTerminalComparisonFiber ht F z)

end Terminal

/-! ### A two-object diagram: the vertex `Δ[0] ⟶ Δ[1]` -/

/-- The diagram `Δ[0] ⟶ Δ[1]` picking the vertex `0`, indexed by the poset `0 < 1`. -/
abbrev vertexDiagram : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))

theorem isWeaklyContractible_vertexDiagram (a : Fin 2) :
    IsWeaklyContractible (vertexDiagram.obj a) := by
  fin_cases a
  · exact isWeaklyContractible_stdSimplex _
  · exact isWeaklyContractible_stdSimplex _

-- The cocone with vertex `Δ[1]` has weakly contractible strict fibres, so the zigzag
-- `N(0 < 1) ⟵ N(El F) ⟶ Δ[1]` consists of weak homotopy equivalences.
example :
    simplicialGeometricWeakEquivalences
        (nerveMap (Grothendieck.forget (vertexDiagram ⋙ categoryOfSimplicesFunctor))) ∧
      simplicialGeometricWeakEquivalences
        (diagramSimplicesLastVertex (terminalCocone isTerminalTop vertexDiagram)) :=
  simplicialGeometricWeakEquivalences_diagramSimplices_zigzag _
    isWeaklyContractible_vertexDiagram
    fun _ z ↦ isWeaklyContractible_comparisonFiber isTerminalTop vertexDiagram z

example : (vertexDiagram.obj ⊤ : SSet.{0}) = Δ[1] := rfl

example :
    toKanHomotopyCategory.obj (nerve (Fin 2)) ≅ toKanHomotopyCategory.obj (vertexDiagram.obj ⊤) :=
  diagramSimplicesZigzagIso (terminalCocone isTerminalTop vertexDiagram)
    isWeaklyContractible_vertexDiagram
    fun _ z ↦ isWeaklyContractible_comparisonFiber isTerminalTop vertexDiagram z

/-! ### The strict fibre is not the comma category

Over the point, with `F = Z = Δ[0]` and the identity cocone, the degenerate edge `s` of `Δ[0]`
has a non-identity endomorphism in `Δ/Δ[0]`, while its strict fibre has a single morphism. -/

/-- The constant diagram at `Δ[0]` over the point. -/
abbrev pointDiagram : Discrete PUnit.{1} ⥤ SSet.{0} :=
  (Functor.const _).obj Δ[0]

/-- The degenerate edge of `Δ[0]`. -/
abbrev degenerateEdge : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.map (SimplexCategory.σ 0)

/-- The endomorphism of the degenerate edge in `Δ/Δ[0]` collapsing `Δ[1]` onto its vertex `0`. -/
abbrev collapse :
    CategoryOfSimplices.mk degenerateEdge ⟶ CategoryOfSimplices.mk degenerateEdge :=
  CategoryOfSimplices.homMk (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

example : collapse ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun φ ↦ (stdSimplex.fullyFaithful.preimage φ.hom.left).toOrderHom 1) h
  simp at h'

example (e : ComparisonFiber (𝟙 pointDiagram) degenerateEdge) : Subsingleton (e ⟶ e) :=
  ⟨fun _ _ ↦ Functor.Elements.Hom.ext (Subsingleton.elim _ _)⟩

end
end GrothendieckSimplicesTests
