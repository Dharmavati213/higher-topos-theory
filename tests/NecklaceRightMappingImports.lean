module
import HigherToposTheory.Chapter4.NecklaceRightMapping

/-!
Narrow-import witnesses for the Grothendieck model of shaped objects over the right mapping
space. Run with `lake env lean -DwarningAsError=true tests/NecklaceRightMappingImports.lean`
after building the Book.

The module alone supplies doubly pointed simplicial sets, shaped objects and their fully
faithful inclusion into `PtdOver S s t`, the intervals `Iⁿ`, the identification of simplices of
`Hom^R_S(s, t)` with doubly pointed maps from intervals, the Grothendieck model with its
projection and forgetful functor, HHR Lemma 6.12(b) and the contractibility of `Qⁿ`. This file
is itself a module, so the checks by `rfl` use only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory LeanFormalizations
open scoped Simplicial

universe u

namespace NecklaceRightMappingImportTests
noncomputable section

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u})

/-! ### Universes -/

example (B : DoublyPointedSSet.{u}) : Type u := ShapedOver real B

example (B : DoublyPointedSSet.{u}) (x y : ShapedOver real B) : Type u := x ⟶ y

example (S : SSet.{u}) (s t : S _⦋0⦌) : Type u := NecklaceRightMapping real S s t

example (S : SSet.{u}) (s t : S _⦋0⦌) (X Y : NecklaceRightMapping real S s t) : Type u := X ⟶ Y

example (S : SSet.{u}) (s t : S _⦋0⦌) : Type (u + 1) := PtdOver S s t

/-! ### Exported descriptions of the constructions -/

section API

variable {B B' : DoublyPointedSSet.{u}} (g : B ⟶ B')

-- Shaped objects and their functoriality in the base.
example (a : Shape) (p : real a ⟶ B) : (ShapedOver.mk a p).shape = a := rfl

example (a : Shape) (p : real a ⟶ B) : (ShapedOver.mk a p).arrow = p := rfl

example (x : ShapedOver real B) :
    (ShapedOver.map real g).obj x = ShapedOver.mk x.shape (x.arrow ≫ g) :=
  rfl

example {x y : ShapedOver real B} (f : x ⟶ y) :
    ((ShapedOver.map real g).map f).hom.left = f.hom.left :=
  rfl

example : ShapedOver.map real (𝟙 B) = 𝟭 _ := rfl

example {B'' : DoublyPointedSSet.{u}} (g' : B' ⟶ B'') :
    ShapedOver.map real (g ≫ g') = ShapedOver.map real g ⋙ ShapedOver.map real g' :=
  rfl

-- Terminal shaped objects.
example {a : Shape} (e : real a ⟶ B) [IsIso e] :
    IsTerminal (ShapedOver.mk (real := real) a e) :=
  ShapedOver.isTerminalMk e

-- The inclusion of shaped objects over `(S, s, t)` into `PtdOver S s t`.
example (S : SSet.{u}) (s t : S _⦋0⦌) (x : ShapedOver real (DoublyPointedSSet.mk S s t)) :
    (ShapedOver.toPtdOver real S s t).obj x = Over.mk x.arrow :=
  rfl

example (S : SSet.{u}) (s t : S _⦋0⦌) {x y : ShapedOver real (DoublyPointedSSet.mk S s t)}
    (f : x ⟶ y) : (ShapedOver.toPtdOver real S s t).map f = f.hom :=
  rfl

example (S : SSet.{u}) (s t : S _⦋0⦌) : (ShapedOver.toPtdOver real S s t).FullyFaithful :=
  ShapedOver.fullyFaithfulToPtdOver real S s t

example (S : SSet.{u}) (s t : S _⦋0⦌) : (ShapedOver.toPtdOver real S s t).Full := inferInstance

example (S : SSet.{u}) (s t : S _⦋0⦌) : (ShapedOver.toPtdOver real S s t).Faithful :=
  inferInstance

-- The intervals and their maps.
example (n : ℕ) :
    (rightMappingInterval.{u} n).toSSet = Quasicategories.rightMappingWeight.obj ⦋n⦌ :=
  rfl

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (rightMappingIntervalMap f).hom = Quasicategories.rightMappingConeMap f :=
  rfl

example (n : ℕ) : rightMappingIntervalMap (𝟙 (Δ[n] : SSet.{u})) = 𝟙 _ := by
  simp

-- Simplices of the right mapping space.
example {S : SSet.{u}} {s t : S _⦋0⦌} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    (rightMappingSimplexHom σ).hom = rightMappingMarkedMap s t σ :=
  rfl

example {S : SSet.{u}} {s t : S _⦋0⦌} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    rightMappingSimplexEquiv n σ = rightMappingSimplexHom σ :=
  rfl

example {S : SSet.{u}} {s t : S _⦋0⦌} {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    rightMappingIntervalMap f ≫ rightMappingSimplexHom σ = rightMappingSimplexHom (f ≫ σ) := by
  simp

example {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    rightMappingSimplexHom (σ ≫ rightMappingSpaceMap f x y) =
      rightMappingSimplexHom σ ≫ DoublyPointedSSet.homMk f rfl rfl :=
  rightMappingSimplexHom_postcomp f x y σ

-- The fibre functor.
example (K : SSet.{u}) (x : CategoryOfSimplices K) :
    (shapedIntervalFunctor real K).obj x = Cat.of (ShapedOver real (rightMappingInterval x.dim)) :=
  rfl

example (K : SSet.{u}) {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((shapedIntervalFunctor real K).map f).toFunctor =
      ShapedOver.map real (rightMappingIntervalMap f.hom.left) :=
  rfl

end API

/-! ### The Grothendieck model -/

section Model

variable (S : SSet.{u}) (s t : S _⦋0⦌)

example : necklaceRightProjection real S s t = Grothendieck.forget _ := rfl

example (X : NecklaceRightMapping real S s t) :
    (necklaceRightForget real S s t).obj X =
      ShapedOver.mk (NecklaceRightMapping.fiberObj real S s t X).shape
        ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫
          rightMappingSimplexHom X.base.simplex) :=
  rfl

example {X Y : NecklaceRightMapping real S s t} (f : X ⟶ Y) :
    ((necklaceRightForget real S s t).map f).hom.left =
      (NecklaceRightMapping.fiberHom real S s t f).hom.left :=
  rfl

example {X Y Z : NecklaceRightMapping real S s t} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (necklaceRightForget real S s t).map (f ≫ g) =
      (necklaceRightForget real S s t).map f ≫ (necklaceRightForget real S s t).map g := by
  ext : 1
  simp [ShapedOver.eqToHom_mk_hom_left]

-- HHR Lemma 6.12(b), with the necklace input as a hypothesis.
example (h : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightProjection real S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection real S s t h

end Model

-- `Qⁿ = C[Iⁿ](0, 1)` is weakly contractible.
example (n : ℕ) :
    IsWeaklyContractible (Quasicategories.RightMappingComparison.realizedHom
      coherentRealization.{u} coherentRealizationObjectsIso
      (rightMappingInterval.{u} n).src (rightMappingInterval n).tgt) :=
  isWeaklyContractible_realizedHom_rightMappingInterval n

end
end NecklaceRightMappingImportTests
