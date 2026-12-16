import HigherToposTheory

/-! Root-import regressions for the full subcategory of strongly final vertices in HTT 1.2.12.9. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial
open LeanFormalizations

universe u

namespace FinalVertexSubcategoryTests

-- The Book full subcategory is the shared subcomplex, and both agree over C
-- with the HTT §1.2.11 pullback along the actual adjunction unit.
example (C : SSet.{u}) :
    fullSubcategory C (stronglyFinal C) = Quasicategories.finalVertices C :=
  fullSubcategory_stronglyFinal C

example (C : SSet.{u}) [C.Quasicategory] :
    ∃ e : (Quasicategories.finalVertices C : SSet.{u}) ≅
      fullSubcategoryPullback C (stronglyFinal C),
      e.hom ≫ pullback.fst (nerveAdjunction.unit.app C) (nerveMap (stronglyFinal C).ι) =
        (Quasicategories.finalVertices C).ι := by
  rw [← fullSubcategory_stronglyFinal C]
  exact ⟨quasicategoryFullSubcategoryPullbackIso C _, fullSubcategoryPullbackIso_hom_fst C _⟩

-- The source hypothesis: C is an ∞-category.
example (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (stronglyFinal C) = ⊥ ∨
      (KanComplex (fullSubcategory C (stronglyFinal C) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from (fullSubcategory C (stronglyFinal C) : SSet.{u}))) :=
  fullSubcategory_stronglyFinal_eq_bot_or_contractibleKan C

-- The same dichotomy for the HTT §1.2.11 pullback object.
example (C : SSet.{u}) [C.Quasicategory] :
    IsEmpty ((fullSubcategoryPullback C (stronglyFinal C)) _⦋0⦌) ∨
      (KanComplex (fullSubcategoryPullback C (stronglyFinal C)) ∧
        trivialKanFibrations (terminal.from (fullSubcategoryPullback C (stronglyFinal C)))) :=
  fullSubcategoryPullback_stronglyFinal_isEmpty_or_contractibleKan C

/-! The nerve of the empty category: the empty case. -/

private abbrev emptyNerve : SSet.{u} := nerve (Discrete PEmpty.{u + 1})

example : emptyNerve.{u}.Quasicategory := inferInstance

example : fullSubcategory emptyNerve.{u} (stronglyFinal _) = ⊥ := by
  apply (fullSubcategory_stronglyFinal_eq_bot_iff _).2
  rintro ⟨X, -⟩
  exact (nerveEquiv (HomotopyCategory.objEquiv X)).as.elim

example : IsEmpty ((fullSubcategoryPullback emptyNerve.{u} (stronglyFinal _)) _⦋0⦌) := by
  apply (isEmpty_fullSubcategoryPullback_stronglyFinal_iff _).2
  rintro ⟨X, -⟩
  exact (nerveEquiv (HomotopyCategory.objEquiv X)).as.elim

-- The empty simplicial set ∂Δ[0] is also covered.
example : fullSubcategory (∂Δ[0] : SSet.{u}) (stronglyFinal _) = ⊥ := by
  apply (fullSubcategory_stronglyFinal_eq_bot_iff _).2
  rintro ⟨X, -⟩
  obtain ⟨x, hx⟩ := HomotopyCategory.objEquiv X
  rw [boundary_zero] at hx
  exact hx

/-! The walking arrow Δ[1]: vertex 1 is strongly final, vertex 0 is not. -/

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem stronglyFinal_one :
    stronglyFinal (Δ[1] : SSet.{u}) (HomotopyCategory.mk (vertex 1)) :=
  (stronglyFinal_iff_isFinal _).2 Quasicategories.isFinal_stdSimplexOne_one

example : ¬ stronglyFinal (Δ[1] : SSet.{u}) (HomotopyCategory.mk (vertex 0)) :=
  fun h ↦ Quasicategories.not_isFinal_stdSimplexOne_zero ((stronglyFinal_iff_isFinal _).1 h)

example : vertex.{u} 1 ∈ (fullSubcategory Δ[1] (stronglyFinal _)).obj (op ⦋0⦌) :=
  (mem_fullSubcategory_obj_zero _ _).2 stronglyFinal_one

example : vertex.{u} 0 ∉ (fullSubcategory Δ[1] (stronglyFinal _)).obj (op ⦋0⦌) :=
  fun h ↦ Quasicategories.not_isFinal_stdSimplexOne_zero
    ((stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 h))

example : fullSubcategory (Δ[1] : SSet.{u}) (stronglyFinal _) ≠ ⊥ :=
  fun h ↦ (fullSubcategory_stronglyFinal_eq_bot_iff _).1 h ⟨_, stronglyFinal_one⟩

-- The nonempty branch: a Kan complex whose terminal map is a trivial Kan fibration.
example : KanComplex (fullSubcategory (Δ[1] : SSet.{u}) (stronglyFinal _) : SSet.{u}) ∧
    trivialKanFibrations
      (terminal.from (fullSubcategory (Δ[1] : SSet.{u}) (stronglyFinal _) : SSet.{u})) :=
  fullSubcategory_stronglyFinal_contractibleKan ⟨_, stronglyFinal_one⟩

-- The pullback object over Δ[1] has a vertex and is contractible Kan.
example : Nonempty ((fullSubcategoryPullback (Δ[1] : SSet.{u}) (stronglyFinal _)) _⦋0⦌) :=
  not_isEmpty_iff.1 fun h ↦
    (isEmpty_fullSubcategoryPullback_stronglyFinal_iff _).1 h ⟨_, stronglyFinal_one⟩

example : KanComplex (fullSubcategoryPullback (Δ[1] : SSet.{u}) (stronglyFinal _)) ∧
    trivialKanFibrations
      (terminal.from (fullSubcategoryPullback (Δ[1] : SSet.{u}) (stronglyFinal _))) :=
  fullSubcategoryPullback_stronglyFinal_contractibleKan ⟨_, stronglyFinal_one⟩

end FinalVertexSubcategoryTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.stronglyFinal_iff_isFinal,
  ``HigherToposTheory.fullSubcategory_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_contractibleKan,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_stronglyFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_stronglyFinal_contractibleKan,
  ``HigherToposTheory.fullSubcategoryPullback_stronglyFinal_isEmpty_or_contractibleKan]
