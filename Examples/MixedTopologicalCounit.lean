module

import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import HigherToposTheory.Chapter4.TopologicalNerveUniverse
import Mathlib.CategoryTheory.Category.ULift

/-!
The walking arrow with its object type raised one universe and its original
small, discrete hom spaces. The mixed counit has the original arrow in the
image of its literal hom map.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory

noncomputable section

attribute [local instance] uliftCategory

private abbrev WalkingArrow := ULift.{1} (Fin 2)

private abbrev source : WalkingArrow := ULift.up 0

private abbrev target : WalkingArrow := ULift.up 1

private def arrow : source ⟶ target :=
  (CategoryTheory.ULift.upFunctor : Fin 2 ⥤ WalkingArrow).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))

private abbrev spaceCategory : TopologicalCategory.{0, 1} :=
  discreteTopologicalCategory WalkingArrow

example :
    (originalNerveVertexEquiv spaceCategory).symm source ≠
      (originalNerveVertexEquiv spaceCategory).symm target :=
  fun h => (by decide : source ≠ target) ((originalNerveVertexEquiv spaceCategory).symm.injective h)

example : ∃ p, mixedCounitHom spaceCategory source target p = arrow := by
  have h := (mixedCounitHom_weakEquivalence spaceCategory source target).1
  obtain ⟨q, _⟩ := h.surjective (ZerothHomotopy.mk arrow)
  obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective q
  exact ⟨p, @Subsingleton.elim ((0 : Fin 2) ⟶ (1 : Fin 2)) inferInstance _ _⟩
