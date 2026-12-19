module

public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter5.Filtered
public import LeanFormalizations.Quasicategories.FilteredSimplicialSets

/-!
# Filtered simplicial sets

[HTT Remark 5.3.1.13, April 9, 2017, printed p. 383](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)
defines filteredness of an arbitrary simplicial set using a categorical equivalence
to a filtered quasicategory. The comparison of categorical-equivalence predicates
identifies the Book definition with the Shared filteredness test.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace HigherToposTheory

/-- A simplicial set is κ-filtered when it maps by a categorical equivalence
in the sense of Definition 1.1.5.14 to a κ-filtered quasicategory. -/
def IsKappaFilteredSimplicialSet (X : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∃ (C : SSet.{u}) (f : X ⟶ C), SimplicialMap.IsCategoricalEquivalence f ∧ IsKappaFiltered C κ

/-- The Book definition agrees with the Shared test by Proposition 2.2.5.8. -/
theorem isKappaFilteredSimplicialSet_iff_shared (X : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFilteredSimplicialSet X κ ↔ LeanFormalizations.Quasicategories.IsKappaFilteredSimplicialSet X κ := by
  constructor
  · rintro ⟨C, f, hf, hC⟩
    exact ⟨C, f, hf.categoricalEquivalences, (isKappaFiltered_iff_shared C κ).1 hC⟩
  · rintro ⟨C, f, hf, hC⟩
    exact ⟨C, f, .of_categoricalEquivalences f hf, (isKappaFiltered_iff_shared C κ).2 hC⟩

/-- Any categorical equivalence to a quasicategory identifies filteredness of
the simplicial set with filteredness of that target. -/
theorem isKappaFilteredSimplicialSet_iff_of_isCategoricalEquivalence {X C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} {f : X ⟶ C} (hf : SimplicialMap.IsCategoricalEquivalence f) :
    IsKappaFilteredSimplicialSet X κ ↔ IsKappaFiltered C κ := by
  rw [isKappaFilteredSimplicialSet_iff_shared, isKappaFiltered_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaFilteredSimplicialSet_iff_of_categoricalEquivalence
    hf.categoricalEquivalences

/-- The functorial inner-horn replacement computes the Book predicate. -/
theorem isKappaFilteredSimplicialSet_iff_quasicategoryReplacement (X : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFilteredSimplicialSet X κ ↔
      IsKappaFiltered (SSet.quasicategoryReplacement.obj X) κ := by
  rw [isKappaFilteredSimplicialSet_iff_shared, isKappaFiltered_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaFilteredSimplicialSet_iff_quasicategoryReplacement X κ

end HigherToposTheory
