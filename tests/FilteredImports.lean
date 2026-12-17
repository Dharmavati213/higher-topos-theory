import HigherToposTheory.Chapter5.RightExact

/-!
Import checks for HTT §§5.3.1–5.3.2.
See `Examples/FilteredPosets.lean` for witnesses.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v w

namespace FilteredImportTests

-- The epi bound, the subcomplex criterion and the change of the universe of κ.
example {X Y : SSet.{u}} (g : X ⟶ Y) [Epi g] {κ : Cardinal.{v}} (hX : HasCardinalLT X.N κ) :
    HasCardinalLT Y.N κ :=
  hasCardinalLT_nonDegenerate_of_epi g hX

example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      ∀ A : C.Subcomplex, HasCardinalLT (A : SSet.{u}).N κ →
        ∃ g : simplicialRightCone A ⟶ C, simplicialRightConeDiagram.app A ≫ g = A.ι :=
  isKappaFiltered_iff_subcomplex C κ

example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C (Cardinal.lift.{w} κ) ↔ IsKappaFiltered C κ :=
  isKappaFiltered_lift_iff C κ

-- Remark 5.3.2.2.
example {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G κ ↔ IsKappaRightExact (SSet.opFunctor.map G) κ :=
  isKappaLeftExact_iff_op G κ

end FilteredImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_of_isFinal]
