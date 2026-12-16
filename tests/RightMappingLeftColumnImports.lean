module
import HigherToposTheory.Chapter4.RightMappingLeftColumn

/-!
Narrow-import witnesses for the left column of the HHR §6.2 square. Run with
`lake env lean -DwarningAsError=true tests/RightMappingLeftColumnImports.lean` after building
the Book.

The module alone supplies the coherent Hom functor of doubly pointed simplicial sets, the
generators and projections of the weight `Qⁿ`, the category of shaped simplices with its
diagram and cocone over `|K|_Q`, the left column, its comparison with the projection to `K`, the
weak homotopy equivalences, the isomorphism in the homotopy category of Kan complexes, and the
interface with `rightMappingComparison`. This file is itself a module, so the checks by `rfl` use
only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial

universe u

namespace RightMappingLeftColumnImportTests
noncomputable section

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (K : SSet.{u})

/-! ### Exported descriptions -/

example {X Y : DoublyPointedSSet.{u}} (f : X ⟶ Y) :
    DoublyPointedSSet.realizedHomFunctor.map f =
      realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src f.map_tgt :=
  rfl

example (n : ℕ) :
    rightMappingIntervalProjection.{u} n =
      rightMappingIntervalGenerator n ≫ coherentRightMappingProjection.app Δ[n] :=
  rfl

example : ShapedSimplices real K = Grothendieck (shapedIntervalFunctor real K) := rfl

example : shapedSimplicesForget real K = Grothendieck.forget (shapedIntervalFunctor real K) := rfl

example {S : SSet.{u}} (s t : S _⦋0⦌) :
    shapedSimplicesForget real (rightMappingSpace s t) = necklaceRightProjection real S s t :=
  rfl

example (X : ShapedSimplices real K) : (shapedSimplicesShape real K).obj X = real X.fiber.shape :=
  rfl

example {X Y : ShapedSimplices real K} (f : X ⟶ Y) :
    (shapedSimplicesShape real K).map f = (ShapedSimplices.fiberHom f).hom.left :=
  rfl

example (X : ShapedSimplices real K) :
    (shapedSimplicesCocone real K).app X =
      DoublyPointedSSet.realizedHomFunctor.map X.fiber.arrow ≫
        rightMappingIntervalGenerator X.base.dim ≫ rightMappingRealization.map X.base.simplex :=
  rfl

example :
    shapedSimplicesLastVertex real K =
      diagramSimplicesLastVertex (shapedSimplicesCocone real K) :=
  rfl

example (E : DiagramSimplices (shapedSimplicesHom real K)) :
    ((shapedSimplicesProjectionTrans real K).app E).hom.left =
      E.simplex ≫ DoublyPointedSSet.realizedHomFunctor.map E.base.fiber.arrow ≫
        rightMappingIntervalProjection E.base.base.dim :=
  rfl

example {S : SSet.{u}} (s t : S _⦋0⦌) :
    necklaceRightForget real S s t ⋙ ShapedOver.toPtdOver real S s t ⋙
        Over.forget (DoublyPointedSSet.mk S s t) =
      shapedSimplicesShape real (rightMappingSpace s t) :=
  rfl

/-! ### Exported theorems -/

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    DoublyPointedSSet.realizedHomFunctor.map (rightMappingIntervalMap f) ≫
        rightMappingIntervalProjection n =
      rightMappingIntervalProjection m ≫ f :=
  realizedHomFunctor_map_rightMappingIntervalMap_comp_projection f

example :
    toKanHomotopyCategory.map (shapedSimplicesLastVertex real K) ≫
        toKanHomotopyCategory.map (coherentRightMappingProjection.app K) =
      toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget (shapedSimplicesHom real K))) ≫
        toKanHomotopyCategory.map (nerveMap (shapedSimplicesForget real K) ≫
          categoryOfSimplicesLastVertex K) :=
  toKanHomotopyCategory_map_shapedSimplicesLastVertex_comp_projection real K

example (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences
        (nerveMap (diagramSimplicesForget (shapedSimplicesHom real K))) ∧
      simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex real K) :=
  simplicialGeometricWeakEquivalences_shapedSimplices_zigzag K hval hfib

example (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    toKanHomotopyCategory.obj (nerve (ShapedSimplices real K)) ≅
      toKanHomotopyCategory.obj (rightMappingRealization.obj K) :=
  shapedSimplicesZigzagIso K hval hfib

example (hfib : ∀ n : ℕ,
      IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex necklaceShape K) :=
  (simplicialGeometricWeakEquivalences_shapedSimplices_zigzag_necklaceShape K hfib).2

example {S : SSet.{u}} (s t : S _⦋0⦌) (X : NecklaceRightMapping real S s t) :
    (shapedSimplicesCocone real (rightMappingSpace s t)).app X ≫ rightMappingComparison s t =
      DoublyPointedSSet.realizedHomFunctor.map ((necklaceRightForget real S s t).obj X).arrow :=
  shapedSimplicesCocone_app_comp_rightMappingComparison real s t X

end
end RightMappingLeftColumnImportTests
