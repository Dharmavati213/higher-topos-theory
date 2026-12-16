import HigherToposTheory

/-!
Root-import regressions for HTT Proposition 1.2.12.9 in its printed form, for the full
subcategory spanned by the final objects of Definition 1.2.12.1
(`HigherToposTheory.Chapter4.HFinalVertexSubcategory`). Run with
`lake env lean -DwarningAsError=true tests/HFinalVertexSubcategory.lean` after building the Book.

* **The predicate.** `hFinal C` is `SimplicialMap.IsHFinal` on the vertex of an object, and a
  vertex lies in the Book full subcategory exactly when it is H-final.
* **The comparison.** For a quasicategory the predicate is `stronglyFinal`.
* **Both branches.** The empty nerve has no final object. In `Δ[1]` vertex 1 is final in the
  sense of Definition 1.2.12.1 and vertex 0 is not, so the dichotomy gives the contractible
  branch, both for the subcomplex and for the HTT §1.2.11 pullback.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial
open LeanFormalizations

universe u

namespace HFinalVertexSubcategoryTests

/-! ### The predicate and the comparison -/

example (C : SSet.{u}) (X : C.HomotopyCategory) :
    hFinal C X ↔ SimplicialMap.IsHFinal (HomotopyCategory.objEquiv X) :=
  Iff.rfl

example (C : SSet.{u}) (x : C _⦋0⦌) :
    x ∈ (fullSubcategory C (hFinal C)).obj (op ⦋0⦌) ↔ SimplicialMap.IsHFinal x :=
  mem_fullSubcategory_obj_zero _ _

example (C : SSet.{u}) [C.Quasicategory] : hFinal C = stronglyFinal C :=
  hFinal_eq_stronglyFinal C

example (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = Quasicategories.finalVertices C :=
  fullSubcategory_hFinal C

/-! ### The dichotomy, for an arbitrary quasicategory -/

example (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = ⊥ ∨
      (KanComplex (fullSubcategory C (hFinal C) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from (fullSubcategory C (hFinal C) : SSet.{u}))) :=
  fullSubcategory_hFinal_eq_bot_or_contractibleKan C

example (C : SSet.{u}) [C.Quasicategory] :
    IsEmpty ((fullSubcategoryPullback C (hFinal C)) _⦋0⦌) ∨
      (KanComplex (fullSubcategoryPullback C (hFinal C)) ∧
        trivialKanFibrations (terminal.from (fullSubcategoryPullback C (hFinal C)))) :=
  fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan C

/-! ### The empty branch: the nerve of the empty category -/

private abbrev emptyNerve : SSet.{u} := nerve (Discrete PEmpty.{u + 1})

example : fullSubcategory emptyNerve.{u} (hFinal _) = ⊥ := by
  apply (fullSubcategory_hFinal_eq_bot_iff _).2
  rintro ⟨X, -⟩
  exact (nerveEquiv (HomotopyCategory.objEquiv X)).as.elim

example : IsEmpty ((fullSubcategoryPullback emptyNerve.{u} (hFinal _)) _⦋0⦌) := by
  apply (isEmpty_fullSubcategoryPullback_hFinal_iff _).2
  rintro ⟨X, -⟩
  exact (nerveEquiv (HomotopyCategory.objEquiv X)).as.elim

/-! ### The contractible branch: the walking arrow `Δ[1]` -/

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem hFinal_one : hFinal (Δ[1] : SSet.{u}) (HomotopyCategory.mk (vertex 1)) :=
  isHFinal_stdSimplex_one

example : vertex.{u} 1 ∈ (fullSubcategory Δ[1] (hFinal _)).obj (op ⦋0⦌) :=
  (mem_fullSubcategory_obj_zero _ _).2 hFinal_one

example : vertex.{u} 0 ∉ (fullSubcategory Δ[1] (hFinal _)).obj (op ⦋0⦌) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((mem_fullSubcategory_obj_zero _ _).1 h)

-- The subcomplex is not empty, so the dichotomy gives a contractible Kan complex.
example : KanComplex (fullSubcategory (Δ[1] : SSet.{u}) (hFinal _) : SSet.{u}) ∧
    trivialKanFibrations
      (terminal.from (fullSubcategory (Δ[1] : SSet.{u}) (hFinal _) : SSet.{u})) :=
  (fullSubcategory_hFinal_eq_bot_or_contractibleKan _).resolve_left
    fun h ↦ (fullSubcategory_hFinal_eq_bot_iff _).1 h ⟨_, hFinal_one⟩

-- The same for the HTT §1.2.11 pullback object.
example : KanComplex (fullSubcategoryPullback (Δ[1] : SSet.{u}) (hFinal _)) ∧
    trivialKanFibrations
      (terminal.from (fullSubcategoryPullback (Δ[1] : SSet.{u}) (hFinal _))) :=
  (fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan _).resolve_left
    fun h ↦ (isEmpty_fullSubcategoryPullback_hFinal_iff _).1 h ⟨_, hFinal_one⟩

end HFinalVertexSubcategoryTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.hFinal_eq_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_hFinal,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_hFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan]
