module

import HigherToposTheory.Chapter5.CompactObjectRetracts
import all Examples.RelativelyCompactFilteredApex

/-!
The retraction uses both edges of the walking isomorphism between distinct
vertices. The resulting compactness test is applied to a colimit cone whose
restriction is the nondegenerate forward edge.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactObjectRetracts

private abbrev X := coherentIso.{0}
private abbrev I : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{0}

/-- The original inclusion and retraction transfer compactness across the
walking isomorphism and preserve the original moving colimit cone. -/
example : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧
    ∃ c : simplicialRightCone I ⟶ X,
      simplicialRightConeDiagram.app I ≫ c = SSet.yonedaEquiv.symm coherentIso.hom.edge ∧
      IsColimitDiagram c ∧ IsColimitDiagram (compactTestCone coherentIso.x₀ c) := by
  let h : Retract (HomotopyCategory.mk coherentIso.x₀) (HomotopyCategory.mk coherentIso.x₁) :=
    ⟨HomotopyCategory.homMk coherentIso.hom, HomotopyCategory.homMk coherentIso.inv,
      (HomotopyCategory.homMk_comp_homMk coherentIso.homInvId).trans
        (HomotopyCategory.homMk_id _)⟩
  have hx : IsKappaCompactObject.{0, 0, 0} κ coherentIso.x₀ :=
    IsKappaCompactObject.of_retract h (RelativelyCompactFilteredApex.allVerticesCompact coherentIso.x₁)
  let : FunctorToTypes.Small.{0} I := fun _ ↦ inferInstance
  have hI : IsKappaFiltered I κ :=
    isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _ isFinal_stdSimplexOne_one
  refine ⟨?_, RelativelyCompactFilteredApex.movingCone,
    RelativelyCompactFilteredApex.relativelyCompactIdentityOnMovingCone.1,
    RelativelyCompactFilteredApex.allConesColimit _,
    hx.2 hI _ (RelativelyCompactFilteredApex.allConesColimit _)⟩
  intro he
  exact Bool.false_ne_true (congrArg (fun x : X _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) he)

end HigherToposTheory.Examples.CompactObjectRetracts
