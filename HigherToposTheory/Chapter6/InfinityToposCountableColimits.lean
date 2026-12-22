module

public import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.PresheafGiraudColimits

/-!
# Countable colimits in an ∞-topos

For [HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695),
apply Remark 5.2.7.5 to the localization of Definition 6.1.0.4. Countable
shapes in the ambient universe are small at the presheaf-value bound.
-/

public section

universe u v

namespace HigherToposTheory

/-- Every ∞-topos admits countable colimits. The localization sends a colimit
of `d ≫ G` to a colimit whose base is identified with `d` by the counit. -/
theorem IsInfinityTopos.admitsCountableColimits {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : AugmentedParallelPair.AdmitsCountableColimits X := by
  obtain ⟨C, _, L, G, hAdj, hG, _, _⟩ := hX
  intro K hK d
  let : CategoryTheory.FunctorToTypes.Small.{u} K := small_of_countablySmall hK
  exact IsLocalizationFunctor.hasColimitsOfShape ⟨G, hAdj, hG⟩
    (PresheafAmbient.admitsSmallColimits.{u, v} C) d

end HigherToposTheory
