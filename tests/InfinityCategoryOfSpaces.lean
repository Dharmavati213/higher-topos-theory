import HigherToposTheory

/-!
Root-import regressions for HTT Definition 1.2.16.1 and Remarks 1.2.16.2 and
1.2.16.4.
Run with `lake env lean -DwarningAsError=true tests/InfinityCategoryOfSpaces.lean`
after building the Book.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace InfinityCategoryOfSpacesTests
noncomputable section

-- The constant point is a Kan complex, an object of `Kan` and a vertex of `S`.
private abbrev point : KanCat.{u} :=
  ⟨(SimplicialObject.const (Type u)).obj PUnit, kanComplex_const _⟩

example : spaces.vertexEquiv (spaces.ofKan point.{u}) = point := spaces.vertexEquiv_ofKan _
example (x : spaces.{u} _⦋0⦌) : spaces.ofKan (spaces.vertexEquiv x) = x := by simp

-- Remark 1.2.16.2 through the root import.
example (X Y : KanCat.{u}) : KanComplex (X ⟶[SSet] Y) := inferInstance
example : Quasicategory spaces.{u} := spaces.quasicategory

-- Remark 1.2.16.4: `S` is large and `Ŝ` is larger still.
example : ¬ Small.{u} (spaces.{u} _⦋0⦌) := not_small_spaces
example : ¬ Small.{u + 1} (largeSpaces.{u} _⦋0⦌) := not_small_largeSpaces

end
end InfinityCategoryOfSpacesTests
