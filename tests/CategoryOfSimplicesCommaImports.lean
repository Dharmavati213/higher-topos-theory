module
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import LeanFormalizations.Quasicategories.Isofibrations

/-!
Narrow-import witnesses for the comparison of the category of simplices `Δ/K` with Mathlib's
comma category `CostructuredArrow SSet.stdSimplex K`, adapted from the Lean check that
hora-algebra posted in the review of Book PR #252.
Run with `lake env lean -DwarningAsError=true tests/CategoryOfSimplicesCommaImports.lean`
after building the Book.

The module alone supplies the comparison functors, the equivalence, its naturality in `K`, the
comma model with morphisms in `Type u` and the weak contractibility statements. This file is
itself a module, so the checks by `rfl` use only what the module exports.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial

universe u

namespace CategoryOfSimplicesCommaImportTests
noncomputable section

variable {K L : SSet.{u}}

/-! ### Exported descriptions of the comparison functors -/

example (x : CategoryOfSimplices K) :
    (CategoryOfSimplices.toComma K).obj x = CostructuredArrow.mk x.simplex :=
  rfl

example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((CategoryOfSimplices.toComma K).map f).left = stdSimplex.fullyFaithful.preimage f.hom.left :=
  rfl

example (x : CostructuredArrow stdSimplex.{u} K) :
    (CategoryOfSimplices.fromComma K).obj x = CategoryOfSimplices.mk (n := x.left.len) x.hom :=
  rfl

example {x y : CostructuredArrow stdSimplex.{u} K} (f : x ⟶ y) :
    ((CategoryOfSimplices.fromComma K).map f).hom.left = stdSimplex.map f.left :=
  rfl

example : (CategoryOfSimplices.commaEquivalence K).functor = CategoryOfSimplices.toComma K :=
  rfl

example : (CategoryOfSimplices.commaEquivalence K).inverse = CategoryOfSimplices.fromComma K :=
  rfl

-- The unit and the counit of the equivalence have identity components.
example (x : CategoryOfSimplices K) : (CategoryOfSimplices.commaEquivalence K).unit.app x = 𝟙 x :=
  rfl

example (x : CostructuredArrow stdSimplex.{u} K) :
    (CategoryOfSimplices.commaEquivalence K).counit.app x = 𝟙 x :=
  rfl

example : (CategoryOfSimplices.smallCommaEquivalence K).functor =
    CategoryOfSimplices.toComma K ⋙ ULiftHom.up :=
  rfl

-- The comma model is small in universe `u`.
example : Type u := CategoryOfSimplices.SmallComma K

example (x y : CategoryOfSimplices.SmallComma K) : Type u := x ⟶ y

/-! ### Naturality by `rfl` across the module boundary -/

example (f : K ⟶ L) : CategoryOfSimplices.toComma K ⋙ CostructuredArrow.map f =
    CategoryOfSimplices.map f ⋙ CategoryOfSimplices.toComma L :=
  rfl

example (f : K ⟶ L) : CategoryOfSimplices.fromComma K ⋙ CategoryOfSimplices.map f =
    CostructuredArrow.map f ⋙ CategoryOfSimplices.fromComma L :=
  rfl

/-! ### Simp lemmas -/

example (x : CategoryOfSimplices K) : ((CategoryOfSimplices.toComma K).obj x).left = ⦋x.dim⦌ := by
  simp

example (x : CategoryOfSimplices K) : ((CategoryOfSimplices.toComma K).obj x).hom = x.simplex := by
  simp

example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    stdSimplex.map ((CategoryOfSimplices.toComma K).map f).left = f.hom.left := by
  simp

example (x : CostructuredArrow stdSimplex.{u} K) :
    ((CategoryOfSimplices.fromComma K).obj x).dim = x.left.len := by
  simp

-- The two comparisons are inverse on morphisms.
example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    (CategoryOfSimplices.fromComma K).map ((CategoryOfSimplices.toComma K).map f) = f := by
  simp

example {x y : CostructuredArrow stdSimplex.{u} K} (f : x ⟶ y) :
    (CategoryOfSimplices.toComma K).map ((CategoryOfSimplices.fromComma K).map f) = f := by
  simp

example {x y z : CategoryOfSimplices K} (f : x ⟶ y) (g : y ⟶ z) :
    (CategoryOfSimplices.fromComma K).map ((CategoryOfSimplices.toComma K).map (f ≫ g)) =
      f ≫ g := by
  simp

/-! ### Exported instances -/

example : (CategoryOfSimplices.toComma K).IsEquivalence := inferInstance
example : (CategoryOfSimplices.toComma K).Full := inferInstance
example : (CategoryOfSimplices.toComma K).Faithful := inferInstance
example : (CategoryOfSimplices.toComma K).EssSurj := inferInstance
example : (CategoryOfSimplices.toComma K).Final := inferInstance
example : (CategoryOfSimplices.fromComma K).IsEquivalence := inferInstance

/-! ### Weak contractibility -/

example : IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma coherentIso.{u})) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_of_rlp _ coherentIso.rlp_terminal_from

example : IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma K)) ↔
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_iff K

example [K.KanComplex] (h : IsWeaklyContractible K) :
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_kanComplex K h

example {X : SSet.{u}} [X.Quasicategory] (s t : X _⦋0⦌)
    (h : IsWeaklyContractible (rightMappingSpace s t)) :
    IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma (rightMappingSpace s t))) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_rightMappingSpace s t h

end
end CategoryOfSimplicesCommaImportTests
