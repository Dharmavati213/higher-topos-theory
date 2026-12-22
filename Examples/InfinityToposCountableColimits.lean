module

import HigherToposTheory.Chapter6.InfinityToposCountableColimits
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all Examples.InfinityToposCountableLimits
import all Examples.PresheafSequentialColimits

/-!
# A countable colimit in the presheaf ∞-topos on a point

Use the same identity localization and sequence of finite-set inclusions as
in `Examples.InfinityToposCountableLimits`, now with a colimit cocone.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open InfinityToposCountableLimitsExamples PresheafSequentialColimitsExamples
open scoped Simplicial

namespace InfinityToposCountableColimitsExamples

/-- The colimit cocone restricts to the original sequence, with distinct
empty and singleton presheaves at stages zero and one. -/
theorem moving_colimit :
    ∃ c : simplicialRightCone K ⟶ InfinityToposCountableLimitsExamples.P,
      simplicialRightConeDiagram.app K ≫ c = diagram ∧
      IsColimitDiagram c ∧
      (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 0)) ≠
      (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 1)) := by
  obtain ⟨c, hc, hcolim⟩ := point_topos.admitsCountableColimits
    (AugmentedParallelPair.countablySmall_nerve (ULift.{1} ℕ)) diagram
  refine ⟨c, hc, hcolim, ?_⟩
  rw [hc]
  exact fun h ↦ finitePresheaves_zero_ne_one (congrArg ULift.down h)

end InfinityToposCountableColimitsExamples
