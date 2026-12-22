module

public import HigherToposTheory.Chapter6.InfinityToposCountableLimits
public import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.PresheafGiraudUniversality
import all HigherToposTheory.Chapter6.SimplicialCoskeleton

/-!
# Universal geometric realizations in an ∞-topos

The instance of HTT Theorem 6.1.0.6 (3)(ii) used in
[HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695).
Apply Lemma 6.1.3.15 to the presentation of Definition 6.1.0.4. Countability
puts the original opposite simplex nerve within the presheaf size bound.
-/

public section

open CategoryTheory

universe u v

namespace HigherToposTheory

/-- Pullback functors in an ∞-topos preserve geometric realizations. -/
theorem IsInfinityTopos.hasUniversalGeometricRealizations {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    HasUniversalColimitsOfShape (simplexCategoryNerve.{max (u + 1) v}).op X := by
  obtain ⟨C, _, L, G, hAdj, hG, hLex, _⟩ := hX
  let : X.Quasicategory := hLex.2.1
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  exact hAdj.hasUniversalColimitsOfShape_of_leftExact hG hLex
    (fun d ↦ exists_isInfinityColimit_of_cone d (PresheafAmbient.admitsSmallColimits.{u, v} C d))
    (PresheafAmbient.hasSmallUniversalColimits.{u, v} C _)

end HigherToposTheory
