import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.KanReplacement

open CategoryTheory MonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

namespace InfinityCategoryOfSpacesImportTests
noncomputable section

-- The standard `0`-simplex is an object of `Kan` and a vertex of `S`.
private abbrev point : KanCat.{u} :=
  ⟨Δ[0], LeanFormalizations.Quasicategories.kanComplex_standardPoint⟩

example : spaces.{u} _⦋0⦌ := spaces.ofKan point
example : spaces.vertexEquiv (spaces.ofKan point.{u}) = point := by simp

-- The empty simplicial set is Kan, as in HTT's convention, and gives another vertex.
private abbrev empty : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)

example : spaces.ofKan point.{u} ≠ spaces.ofKan empty.{u} := by
  intro h
  have hne : Nonempty ((spaces.vertexEquiv (spaces.ofKan point.{u})).obj _⦋0⦌) :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩
  rw [h] at hne
  exact hne.elim fun x ↦ x.elim

-- A discrete simplicial set on a type, a path space and a Kan replacement are objects.
example : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)
example (X : KanCat.{u}) : KanCat.{u} :=
  have : X.obj.KanComplex := X.property
  KanCat.of ((ihom Δ[1]).obj X.obj)
example : spaces.{u} _⦋0⦌ :=
  spaces.ofKan ⟨LeanFormalizations.Quasicategories.kanReplacement.obj Δ[1],
    LeanFormalizations.Quasicategories.kanComplex_kanReplacement _⟩

example : (point.{u} ⟶[SSet] empty.{u}).KanComplex := inferInstance

end
end InfinityCategoryOfSpacesImportTests
