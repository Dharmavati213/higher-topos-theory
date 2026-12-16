import HigherToposTheory

/-!
Root-import regressions for the left column of the HHR §6.2 square: the zigzag
`N(ShapedSimplices real K) ⟵ N(El F) ⟶ |K|_Q`, its interface with `rightMappingComparison`,
and an unconditional instance for the family of intervals. Run with
`lake env lean -DwarningAsError=true tests/RightMappingLeftColumn.lean` after building the Book.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial

universe u

namespace RightMappingLeftColumnTests
noncomputable section

/-! ### The construction on a general family of shapes -/

section General

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (K : SSet.{u})

-- The coherent Hom functor evaluates the coherent realization at the two marked vertices.
example (X : DoublyPointedSSet.{u}) :
    DoublyPointedSSet.realizedHomFunctor.obj X =
      realizedHom coherentRealization coherentRealizationObjectsIso X.src X.tgt :=
  rfl

example {X Y : DoublyPointedSSet.{u}} (f : X ⟶ Y) :
    DoublyPointedSSet.realizedHomFunctor.map f =
      realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src f.map_tgt :=
  rfl

-- On `K = Hom^R_S(s, t)`, the shaped simplices are the Grothendieck model of `Nec/I•/S_{s,t}`.
example {S : SSet.{u}} (s t : S _⦋0⦌) :
    ShapedSimplices real (rightMappingSpace s t) = NecklaceRightMapping real S s t :=
  rfl

-- The diagram of the left column sends `(σ, real a ⟶ Iⁿ)` to `C[real a](0, 1)`.
example (X : ShapedSimplices real K) :
    (shapedSimplicesHom real K).obj X =
      realizedHom coherentRealization coherentRealizationObjectsIso (real X.fiber.shape).src
        (real X.fiber.shape).tgt :=
  rfl

-- The leg of the cocone realizes the map of shapes, then the simplex.
example (X : ShapedSimplices real K) :
    (shapedSimplicesCocone real K).app X =
      DoublyPointedSSet.realizedHomFunctor.map X.fiber.arrow ≫
        rightMappingIntervalGenerator X.base.dim ≫ rightMappingRealization.map X.base.simplex :=
  rfl

-- The left column is unit B's map to the vertex of the cocone.
example :
    shapedSimplicesLastVertex real K =
      nerveMap (diagramSimplicesComparison (shapedSimplicesCocone real K)) ≫
        categoryOfSimplicesLastVertex (rightMappingRealization.obj K) :=
  rfl

-- The plan's composite: shape forgetful functor, then last-vertex map.
example
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences
      (nerveMap (Grothendieck.forget (shapedIntervalFunctor real K)) ≫
        categoryOfSimplicesLastVertex K) :=
  simplicialGeometricWeakEquivalences_shapedSimplicesForget_comp_lastVertex K hfib

-- The categorical-interval hypothesis of Proposition 6.9 supplies `hval`.
example (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex real K) :=
  simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex K
    (fun a ↦ (hreal a).isWeaklyContractible_realizedHom) hfib

example (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    toKanHomotopyCategory.map (nerveMap
        (Grothendieck.forget (shapedSimplicesHom real K ⋙ categoryOfSimplicesFunctor))) ≫
        (shapedSimplicesZigzagIso K hval hfib).hom =
      toKanHomotopyCategory.map (shapedSimplicesLastVertex real K) :=
  toKanHomotopyCategory_map_forget_comp_shapedSimplicesZigzagIso_hom K hval hfib

end General

/-! ### The interface with the right column -/

section RightColumn

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) {S : SSet.{u}} (s t : S _⦋0⦌)

-- The diagram of the left column is restricted along `necklaceRightForget`.
example :
    necklaceRightForget real S s t ⋙ ShapedOver.toPtdOver real S s t ⋙
        Over.forget (DoublyPointedSSet.mk S s t) ⋙ DoublyPointedSSet.realizedHomFunctor =
      shapedSimplicesHom real (rightMappingSpace s t) :=
  rfl

-- The lower square commutes on every leg.
example (X : NecklaceRightMapping real S s t) :
    (shapedSimplicesCocone real (rightMappingSpace s t)).app X ≫ rightMappingComparison s t =
      DoublyPointedSSet.realizedHomFunctor.map ((necklaceRightForget real S s t).obj X).arrow :=
  shapedSimplicesCocone_app_comp_rightMappingComparison real s t X

-- So does the whole cocone, after unit B's naturality in the vertex.
example :
    shapedSimplicesLastVertex real (rightMappingSpace s t) ≫ rightMappingComparison s t =
      diagramSimplicesLastVertex (shapedSimplicesCocone real (rightMappingSpace s t) ≫
        (Functor.const _).map (rightMappingComparison s t)) :=
  (diagramSimplicesLastVertex_comp_const_map _ _).symm

end RightColumn

/-! ### Necklaces -/

-- For the necklaces only `hfib` remains.
example (K : SSet.{u})
    (hfib : ∀ n : ℕ,
      IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex necklaceShape K) :=
  (simplicialGeometricWeakEquivalences_shapedSimplices_zigzag_necklaceShape K hfib).2

/-! ### The family of intervals

For the shapes `Iⁿ` themselves both hypotheses hold, so the left column is a weak homotopy
equivalence for every simplicial set, with no open input. -/

example (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex intervalShape K) :=
  simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex K
    (fun n ↦ isWeaklyContractible_realizedHom_rightMappingInterval n.down)
    isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval

example (K : SSet.{u}) :
    toKanHomotopyCategory.obj (nerve (ShapedSimplices intervalShape K)) ≅
      toKanHomotopyCategory.obj (rightMappingRealization.obj K) :=
  shapedSimplicesZigzagIso K
    (fun n ↦ isWeaklyContractible_realizedHom_rightMappingInterval n.down)
    isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval

end
end RightMappingLeftColumnTests
