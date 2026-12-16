module
import HigherToposTheory.Chapter4.GrothendieckSimplices

/-!
Narrow-import witnesses for the category of simplices of a diagram and its comparison functor.
Run with `lake env lean -DwarningAsError=true tests/GrothendieckSimplicesImports.lean`
after building the Book.

The module alone supplies the functor `K ↦ Δ/K`, the category `DiagramSimplices F`, the comparison
functor of a cocone, its strict fibres with their coreflection into the comma categories, the
comparison with Mathlib's strict fibres, the three weak homotopy equivalences and their
naturality. This file is itself a module, so the checks by `rfl` use only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace GrothendieckSimplicesImportTests
noncomputable section

variable {𝒜 : Type u} [Category.{u} 𝒜] {F : 𝒜 ⥤ SSet.{u}} {Z : SSet.{u}}
  (ι : F ⟶ (Functor.const 𝒜).obj Z) {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ Z)

/-! ### Exported descriptions -/

example {K L : SSet.{u}} (f : K ⟶ L) :
    (categoryOfSimplicesFunctor.map f).toFunctor = CategoryOfSimplices.map f :=
  rfl

example : categoryOfSimplicesFunctor.{u} ⋙ nerveFunctor = categoryOfSimplicesNerve :=
  rfl

example : diagramSimplicesForget F = Grothendieck.forget (F ⋙ categoryOfSimplicesFunctor) :=
  rfl

example (a : 𝒜) (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) :
    (DiagramSimplices.mk a x).simplex = x :=
  rfl

example (a : 𝒜) (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) :
    (diagramSimplicesComparison ι).obj (DiagramSimplices.mk a x) =
      CategoryOfSimplices.mk (x ≫ ι.app a) :=
  rfl

example {X Y : DiagramSimplices F} (g : X ⟶ Y) :
    ((diagramSimplicesComparison ι).map g).hom.left = DiagramSimplices.homLeft g :=
  rfl

example {X Y : DiagramSimplices F} (f : X.base ⟶ Y.base)
    (θ : (Δ[X.dim] : SSet.{u}) ⟶ Δ[Y.dim]) (w : θ ≫ Y.simplex = X.simplex ≫ F.map f) :
    DiagramSimplices.homLeft (DiagramSimplices.homMk f θ w) = θ :=
  rfl

example {a b : 𝒜} (f : a ⟶ b) (x : (comparisonFiberFunctor ι z).obj a) :
    ((comparisonFiberFunctor ι z).map f x).1 = x.1 ≫ F.map f :=
  rfl

example (X : StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι)) :
    ((comparisonFiberRestriction ι z).obj X).val.1 = X.hom.hom.left ≫ X.right.simplex :=
  rfl

example (e : ComparisonFiber ι z) :
    ((comparisonFiberInclusion ι z).obj e).right = DiagramSimplices.mk e.obj e.val.1 :=
  rfl

example (e : ComparisonFiber ι z) :
    Functor.Fiber.fiberInclusion.obj ((comparisonFiberToFiber ι z).obj e) =
      DiagramSimplices.mk e.obj e.val.1 :=
  rfl

example : diagramSimplicesLastVertex ι =
    nerveMap (diagramSimplicesComparison ι) ≫ categoryOfSimplicesLastVertex Z :=
  rfl

/-! ### Exported theorems -/

example {X Y W : DiagramSimplices F} (g : X ⟶ Y) (h : Y ⟶ W) :
    DiagramSimplices.homLeft (g ≫ h) = DiagramSimplices.homLeft g ≫ DiagramSimplices.homLeft h :=
  DiagramSimplices.homLeft_comp g h

example (hF : ∀ a, IsWeaklyContractible (F.obj a)) :
    simplicialGeometricWeakEquivalences
      (nerveMap (Grothendieck.forget (F ⋙ categoryOfSimplicesFunctor))) :=
  simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget F hF

example : comparisonFiberInclusion ι z ⊣ comparisonFiberRestriction ι z :=
  comparisonFiberAdjunction ι z

example : simplicialGeometricWeakEquivalences (nerveMap (comparisonFiberInclusion ι z)) :=
  simplicialGeometricWeakEquivalences_nerveMap_comparisonFiberInclusion ι z

example :
    IsWeaklyContractible
        (nerve (StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι))) ↔
      IsWeaklyContractible (nerve (ComparisonFiber ι z)) :=
  isWeaklyContractible_nerve_structuredArrow_diagramSimplicesComparison_iff ι z

example :
    IsWeaklyContractible
        (nerve ((diagramSimplicesComparison ι).Fiber (CategoryOfSimplices.mk z))) ↔
      IsWeaklyContractible (nerve (ComparisonFiber ι z)) :=
  isWeaklyContractible_nerve_fiber_diagramSimplicesComparison_iff ι z

example (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesComparison ι)) :=
  simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison ι h

example (h : ∀ w : CategoryOfSimplices Z,
      IsWeaklyContractible (nerve ((diagramSimplicesComparison ι).Fiber w))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesComparison ι)) :=
  simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison_of_fiber ι h

example (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    simplicialGeometricWeakEquivalences
        (nerveMap (Grothendieck.forget (F ⋙ categoryOfSimplicesFunctor))) ∧
      simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex ι) :=
  simplicialGeometricWeakEquivalences_diagramSimplices_zigzag ι hF h

example (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    toKanHomotopyCategory.map (nerveMap (Grothendieck.forget (F ⋙ categoryOfSimplicesFunctor))) ≫
        (diagramSimplicesZigzagIso ι hF h).hom =
      toKanHomotopyCategory.map (diagramSimplicesLastVertex ι) :=
  toKanHomotopyCategory_map_forget_comp_diagramSimplicesZigzagIso_hom ι hF h

example {Z' : SSet.{u}} (g : Z ⟶ Z') :
    diagramSimplicesComparison (ι ≫ (Functor.const 𝒜).map g) =
      diagramSimplicesComparison ι ⋙ CategoryOfSimplices.map g :=
  diagramSimplicesComparison_comp_const_map ι g

example (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z)))
    {Z' : SSet.{u}} (g : Z ⟶ Z')
    (h' : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z'),
      IsWeaklyContractible (nerve (ComparisonFiber (ι ≫ (Functor.const 𝒜).map g) z))) :
    (diagramSimplicesZigzagIso ι hF h).hom ≫ toKanHomotopyCategory.map g =
      (diagramSimplicesZigzagIso (ι ≫ (Functor.const 𝒜).map g) hF h').hom :=
  diagramSimplicesZigzagIso_hom_comp_toKanHomotopyCategory_map ι g hF h h'

example (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z)))
    {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F) (hF' : ∀ a, IsWeaklyContractible (F'.obj a))
    (h' : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber (α ≫ ι) z))) :
    diagramSimplicesZigzagIso (α ≫ ι) hF' h' = diagramSimplicesZigzagIso ι hF h :=
  diagramSimplicesZigzagIso_comp ι α hF h hF' h'

example {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F) :
    diagramSimplicesMap α ⋙ diagramSimplicesComparison ι = diagramSimplicesComparison (α ≫ ι) :=
  diagramSimplicesMap_comp_diagramSimplicesComparison ι α

example {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F) :
    diagramSimplicesMap α ⋙ Grothendieck.forget (F ⋙ categoryOfSimplicesFunctor) =
      Grothendieck.forget (F' ⋙ categoryOfSimplicesFunctor) :=
  diagramSimplicesMap_comp_forget α

/-! ### Exported instances -/

example : (comparisonFiberToFiber ι z).IsEquivalence := inferInstance

end
end GrothendieckSimplicesImportTests
