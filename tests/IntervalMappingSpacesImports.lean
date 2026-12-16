module
import HigherToposTheory.Chapter4.IntervalMappingSpaces

/-!
Narrow-import witnesses for the right mapping spaces of the intervals. Run with
`lake env lean -DwarningAsError=true tests/IntervalMappingSpacesImports.lean`
after building the Book.

The module alone supplies the collapse map `Δ[n + 1] ⟶ Iⁿ` and its pushout square, the
bijection between maps `Δ[m] ⟶ Δ[n]` and doubly pointed maps `Iᵐ ⟶ Iⁿ`, the isomorphism
`Hom^R_{Iⁿ}(0, 1) ≅ Δ[n]` with its naturality, the interval shape family, the explicit
equivalence `ShapedOver intervalShape X ≌ Δ/Hom^R_X(0, 1)` and its consequences for weak
contractibility.
This file is itself a module, so the checks by `rfl` use only what the module exports.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open scoped Simplicial

universe u

namespace IntervalMappingSpacesImportTests
noncomputable section

/-! ### The collapse map -/

example (n : ℕ) :
    IsPushout (stdSimplex.map (inl' ⦋n⦌ ⦋0⦌)) (stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
      (rightMappingIntervalCollapse.{u} n) (rightMappingIntervalSource n) :=
  isPushout_rightMappingIntervalCollapse n

example (n : ℕ) :
    stdSimplex.map (inr' ⦋n⦌ ⦋0⦌) ≫ rightMappingIntervalCollapse.{u} n =
      rightMappingIntervalTarget n :=
  stdSimplex_map_inr'_comp_rightMappingIntervalCollapse n

example {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    rightMappingIntervalCollapse.{u} m ≫ (rightMappingIntervalMap (stdSimplex.map f)).hom =
      stdSimplex.map (tensorHomOf f (𝟙 ⦋0⦌)) ≫ rightMappingIntervalCollapse n :=
  rightMappingIntervalCollapse_comp_rightMappingIntervalMap f

-- The collapse is the shared cone leg for the identity realization.
example (n : ℕ) :
    rightMappingIntervalCollapse.{u} n =
      LeanFormalizations.Quasicategories.RightMappingWeightPushout.coneLeg (R := 𝟭 SSet.{u})
        (Functor.rightUnitor stdSimplex) n :=
  rightMappingIntervalCollapse_eq_coneLeg n

-- Every simplex of `Iⁿ` comes from `Δ[n + 1]`.
example {k n : ℕ} (a : (Δ[k] : SSet.{u}) ⟶ (rightMappingInterval.{u} n).toSSet) :
    ∃ α : ⦋k⦌ ⟶ ⦋n + 1⦌, a = stdSimplex.map α ≫ rightMappingIntervalCollapse n :=
  exists_eq_stdSimplex_map_comp_rightMappingIntervalCollapse a

-- The two maps from `Δ[0]` represent the two points of `Iⁿ`.
example (n : ℕ) :
    yonedaEquiv (rightMappingIntervalSource.{u} n) = (rightMappingInterval n).src :=
  rfl

example (n : ℕ) :
    yonedaEquiv (rightMappingIntervalTarget.{u} n) = (rightMappingInterval n).tgt :=
  yonedaEquiv_rightMappingIntervalTarget n

-- Doubly pointed maps of intervals preserve both points, as maps from `Δ[0]`.
example {m n : ℕ} (g : rightMappingInterval.{u} m ⟶ rightMappingInterval n) :
    rightMappingIntervalSource m ≫ g.hom = rightMappingIntervalSource n := by
  simp

example {m n : ℕ} (g : rightMappingInterval.{u} m ⟶ rightMappingInterval n) :
    rightMappingIntervalTarget m ≫ g.hom = rightMappingIntervalTarget n := by
  simp

/-! ### Maps of intervals -/

example (m n : ℕ) : Function.Bijective (rightMappingIntervalMap.{u} (m := m) (n := n)) :=
  rightMappingIntervalMap_bijective m n

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingIntervalEquiv m n f = rightMappingIntervalMap f :=
  rfl

example {m n : ℕ} (g : rightMappingInterval.{u} m ⟶ rightMappingInterval n) :
    rightMappingIntervalMap ((rightMappingIntervalEquiv m n).symm g) = g := by
  simp

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (rightMappingIntervalEquiv m n).symm (rightMappingIntervalMap f) = f := by
  simp

/-! ### The right mapping space of `Iⁿ` -/

example (n : ℕ) :
    rightMappingSpace (rightMappingInterval.{u} n).src (rightMappingInterval n).tgt ≅ Δ[n] :=
  rightMappingIntervalSpaceIso n

example (n : ℕ) : (rightMappingIntervalSpaceIso.{u} n).inv = rightMappingIntervalSimplex n :=
  rfl

example (n : ℕ) :
    rightMappingIntervalSimplex.{u} n = (rightMappingSimplexEquiv n).symm (𝟙 _) :=
  rfl

example (n : ℕ) : IsIso (rightMappingIntervalSimplex.{u} n) := inferInstance

example (n : ℕ) :
    rightMappingSimplexHom (rightMappingIntervalSimplex.{u} n) = 𝟙 (rightMappingInterval n) := by
  simp

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingSimplexHom (f ≫ rightMappingIntervalSimplex n) = rightMappingIntervalMap f := by
  simp

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingSpaceMapOfEq (rightMappingIntervalMap f).hom (rightMappingIntervalMap f).map_src
        (rightMappingIntervalMap f).map_tgt ≫ (rightMappingIntervalSpaceIso n).hom =
      (rightMappingIntervalSpaceIso m).hom ≫ f :=
  rightMappingIntervalSpaceIso_hom_naturality f

example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingIntervalSimplex m ≫ rightMappingSpaceMapOfEq (rightMappingIntervalMap f).hom
        (rightMappingIntervalMap f).map_src (rightMappingIntervalMap f).map_tgt =
      f ≫ rightMappingIntervalSimplex n :=
  rightMappingIntervalSimplex_naturality f

-- The general compatibility of doubly pointed maps with maps of right mapping spaces.
example {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    rightMappingSimplexHom (σ ≫ rightMappingSpaceMapOfEq f (x' := f.app (op ⦋0⦌) x)
      (y' := f.app (op ⦋0⦌) y) rfl rfl) =
      rightMappingSimplexHom σ ≫ DoublyPointedSSet.homMk f rfl rfl :=
  rightMappingSimplexHom_comp_rightMappingSpaceMapOfEq f rfl rfl σ

/-! ### Interval shapes -/

example : intervalShape.{u} = fun n ↦ rightMappingInterval n.down := rfl

-- The shaped categories of the interval family are small.
example (X : DoublyPointedSSet.{u}) : Type u := ShapedOver intervalShape X

example (X : DoublyPointedSSet.{u}) (x y : ShapedOver intervalShape X) : Type u := x ⟶ y

-- Over `Iⁿ`, the identity is a terminal shaped object.
example (n : ℕ) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape (rightMappingInterval.{u} n))) :=
  isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval n

variable (X : DoublyPointedSSet.{u})

example (x : CategoryOfSimplices (rightMappingSpace X.src X.tgt)) :
    (simplexToIntervalShape X).obj x =
      ShapedOver.mk (real := intervalShape) (ULift.up x.dim) (rightMappingSimplexHom x.simplex) :=
  rfl

example {x y : CategoryOfSimplices (rightMappingSpace X.src X.tgt)} (f : x ⟶ y) :
    ((simplexToIntervalShape X).map f).hom.left = rightMappingIntervalMap f.hom.left :=
  rfl

example : (simplexToIntervalShape X).FullyFaithful := fullyFaithfulSimplexToIntervalShape X

example : (simplexToIntervalShape X).IsEquivalence := inferInstance

example : ShapedOver intervalShape X ≌ CategoryOfSimplices (rightMappingSpace X.src X.tgt) :=
  intervalShapeEquivalence X

example : (intervalShapeEquivalence X).functor = intervalShapeToSimplex X := rfl

example : (intervalShapeEquivalence X).inverse = simplexToIntervalShape X := rfl

-- The functor is explicit: a shaped object `Iⁿ ⟶ X` goes to an `n`-simplex.
example (y : ShapedOver intervalShape X) :
    ((intervalShapeEquivalence X).functor.obj y).dim = y.shape.down :=
  rfl

example (y : ShapedOver intervalShape X) :
    ((intervalShapeEquivalence X).functor.obj y).simplex =
      (rightMappingSimplexEquiv y.shape.down).symm y.arrow :=
  rfl

example (hX : (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace X.src X.tgt))) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape X)) :=
  isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp X hX

example [X.toSSet.Quasicategory] (h : IsCategoricalInterval X.toSSet X.src X.tgt) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape X)) :=
  h.isWeaklyContractible_nerve_shapedOver_intervalShape

end

end IntervalMappingSpacesImportTests
