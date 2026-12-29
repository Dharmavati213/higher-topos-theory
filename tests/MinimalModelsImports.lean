import HigherToposTheory.Chapter2.MinimalModels

/-!
Import checks for HTT Proposition 2.3.3.8.
See `Examples/MinimalModelAtPoint.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MinimalModelsImportTests
noncomputable section

-- Part (2): `p ∘ r = p`, where `r` restricts to the identity of `X′`.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    minimalModelRetraction p ≫ (minimalModel p).ι ≫ p = p ∧
      (minimalModel p).ι ≫ minimalModelRetraction p = 𝟙 _ :=
  ⟨minimalModelRetraction_comp p, ι_minimalModelRetraction p⟩

end
end MinimalModelsImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.isomorphismClasses_pre_eq_of_cylinder]

example : List Lean.Name := [
  ``HigherToposTheory.isHomotopicRelBoundary_equivalence,
  ``HigherToposTheory.isHomotopicRelBoundary_minimalModelRep,
  ``HigherToposTheory.minimalModelRep_eq_self_of_mem_degenerate,
  ``HigherToposTheory.isMinimalInnerFibration_minimalModel,
  ``HigherToposTheory.isHomotopicRelOver_minimalModelRetraction,
  ``HigherToposTheory.functionSpaceIsoClass_eq_of_cylinder]
