module
import HigherToposTheory.Chapter4.CategoryOfSimplices
import LeanFormalizations.Quasicategories.Isofibrations

/-!
Narrow-import witnesses for categories of simplices.
Run with `lake env lean -DwarningAsError=true tests/CategoryOfSimplicesImports.lean`
after building the Book.

The module alone supplies the category of simplices `Δ/K`, its functoriality in `K`, the
cone construction and the weak contractibility theorems. This file is itself a module, so
the checks by `rfl` at the end use only what the module exports.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace CategoryOfSimplicesImportTests
noncomputable section

-- The walking coherent isomorphism lifts against every monomorphism over the point.
example : IsWeaklyContractible (nerve (CategoryOfSimplices coherentIso.{u})) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_rlp _ coherentIso.rlp_terminal_from

-- The category of simplices is small in universe `u`.
example (K : SSet.{u}) : Type u := CategoryOfSimplices K

example (K : SSet.{u}) (x y : CategoryOfSimplices K) : Type u := x ⟶ y

/-! ### Exported descriptions of the constructions -/

section API

variable {K : SSet.{u}} (h : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ K)
  (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K)

-- Objects are pairs of a dimension and a map from a standard simplex.
example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) : (CategoryOfSimplices.mk σ).dim = n := rfl

example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) : (CategoryOfSimplices.mk σ).simplex = σ := rfl

-- The functor of a map `f : K ⟶ L` composes with `f` and keeps the maps of standard simplices.
example {L : SSet.{u}} (f : K ⟶ L) (x : CategoryOfSimplices K) :
    (CategoryOfSimplices.map f).obj x = CategoryOfSimplices.mk (x.simplex ≫ f) :=
  rfl

example {L : SSet.{u}} (f : K ⟶ L) {x y : CategoryOfSimplices K} (g : x ⟶ y) :
    ((CategoryOfSimplices.map f).map g).hom.left = g.hom.left :=
  rfl

example : CategoryOfSimplices.map (𝟙 K) = 𝟭 _ := rfl

example {L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    CategoryOfSimplices.map (f ≫ g) = CategoryOfSimplices.map f ⋙ CategoryOfSimplices.map g :=
  rfl

-- The simp lemmas for `mk` and `map` apply here.
example {L : SSet.{u}} (f : K ⟶ L) (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.map f).obj x).dim = x.dim := by
  simp

example {L : SSet.{u}} (f : K ⟶ L) (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.map f).obj x).simplex = x.simplex ≫ f := by
  simp

example {L : SSet.{u}} (f : K ⟶ L) (x : CategoryOfSimplices K) :
    (CategoryOfSimplices.map f).map (𝟙 x) = 𝟙 _ := by
  ext : 1
  simp

example {L : SSet.{u}} (f : K ⟶ L) {x y z : CategoryOfSimplices K} (g : x ⟶ y) (g' : y ⟶ z) :
    (CategoryOfSimplices.map f).map (g ≫ g') =
      (CategoryOfSimplices.map f).map g ≫ (CategoryOfSimplices.map f).map g' := by
  ext : 1
  simp

-- The cone functor on objects and maps.
example (x : CategoryOfSimplices K) :
    (CategoryOfSimplices.cone h).obj x =
      CategoryOfSimplices.mk ((simplicialJoinStdIso x.dim 0).inv ≫
        simplicialJoinBifunctor.map (x.simplex ×ₘ 𝟙 Δ[0]) ≫ h) :=
  rfl

example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((CategoryOfSimplices.cone h).map f).hom.left =
      (simplicialJoinStdIso x.dim 0).inv ≫ simplicialJoinBifunctor.map (f.hom.left ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso y.dim 0).hom :=
  rfl

-- The apex and the components of the two natural transformations.
example : CategoryOfSimplices.apex h = CategoryOfSimplices.mk (simplicialJoinInr K Δ[0] ≫ h) :=
  rfl

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.toCone h hh).app x).hom.left =
      simplicialJoinInl _ _ ≫ (simplicialJoinStdIso x.dim 0).hom :=
  rfl

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.apexToCone h).app x).hom.left =
      simplicialJoinInr _ _ ≫ (simplicialJoinStdIso x.dim 0).hom :=
  rfl

-- The zigzag and the retraction form of the theorem.
example : Zigzag (𝟭 (CategoryOfSimplices K))
    ((Functor.const _).obj (CategoryOfSimplices.apex h)) :=
  CategoryOfSimplices.zigzag_id_const_apex h hh

example : IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_retraction h hh

-- The simp lemmas `coneMap_id` and `coneMap_comp` apply to the cone functor.
example (x : CategoryOfSimplices K) : (CategoryOfSimplices.cone h).map (𝟙 x) = 𝟙 _ := by
  ext : 1
  simp

example {x y z : CategoryOfSimplices K} (f : x ⟶ y) (g : y ⟶ z) :
    (CategoryOfSimplices.cone h).map (f ≫ g) =
      (CategoryOfSimplices.cone h).map f ≫ (CategoryOfSimplices.cone h).map g := by
  ext : 1
  simp

end API

end
end CategoryOfSimplicesImportTests
