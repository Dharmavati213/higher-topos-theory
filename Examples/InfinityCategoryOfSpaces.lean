import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
Examples for HTT Definition 1.2.16.1 and Remarks 1.2.16.2 and
1.2.16.4.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace InfinityCategoryOfSpacesTests
noncomputable section

-- The constant point is a Kan complex, an object of `Kan` and a vertex of `S`.
private abbrev point : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PUnit)

example : spaces.vertexEquiv (spaces.ofKan point.{u}) = point := spaces.vertexEquiv_ofKan _
example (x : spaces.{u} _⦋0⦌) : spaces.ofKan (spaces.vertexEquiv x) = x := by simp

-- Remark 1.2.16.2.
example (X Y : KanCat.{u}) : KanComplex (X ⟶[SSet] Y) := inferInstance
example : Quasicategory spaces.{u} := spaces.quasicategory

-- Remark 1.2.16.4: `S` is large and `Ŝ` is larger still.
example : ¬ Small.{u} (spaces.{u} _⦋0⦌) := not_small_spaces
example : ¬ Small.{u + 1} (largeSpaces.{u} _⦋0⦌) := not_small_largeSpaces
example : ¬ ∃ X : SSet.{u}, Nonempty (spaces.{u} ≅ (SSet.uliftFunctor.{u + 1, u}).obj X) :=
  not_exists_iso_uliftFunctor_spaces

-- The vertex identification agrees with the coherent nerve's vertex identification.
example (C : Type u) [Category.{u} C] [SimplicialCategory C]
    (x : (simplicialNerveFunctor.obj (EnrichedCat.of SSet.{u} C)) _⦋0⦌) :
    coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} C) x =
      simplicialNerveVertexEquiv C ((simplicialNerveFunctorIso C).hom.app _ x) :=
  coherentNerveVertexEquiv_eval x

end
end InfinityCategoryOfSpacesTests
