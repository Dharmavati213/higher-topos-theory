module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SimplicialCoskeleton
import HigherToposTheory.Chapter5.PresheafSmallLimits
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits

/-!
# Countable limits in an ∞-topos

For the coskeleton in [HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695),
use the reflective presentation of Definition 6.1.0.4. The shapes live in the
universe of the topos, but each degree is small at the presheaf-value bound.
-/

public section

open CategoryTheory LeanFormalizations.Quasicategories

universe u v

namespace HigherToposTheory

/-- Countably many nondegenerate simplices give countable degrees, hence
smallness at any specified universe, without changing the diagram shape. -/
theorem small_of_countablySmall {K : SSet.{v}} (hK : IsKappaSmall K (Cardinal.aleph.{v} 1)) :
    FunctorToTypes.Small.{u} K := by
  let : Fact (Cardinal.aleph.{v} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  rintro ⟨⟨n⟩⟩
  refine @Countable.toSmall _ ?_
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff,
    ← hasCardinalLT_iff_cardinal_mk_lt]
  exact hasCardinalLT_degree_of_isKappaSmall hK n

/-- Every ∞-topos admits the countable limits used to form matching objects.
Take the presheaf limit of the right image and descend it to the original diagram. -/
theorem IsInfinityTopos.admitsCountableLimits {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : SimplicialCoskeleton.AdmitsCountableLimits X := by
  obtain ⟨C, _, L, G, hAdj, hG, hLex, _⟩ := hX
  let : X.Quasicategory := hLex.2.1
  intro K hK d
  let : FunctorToTypes.Small.{u} K := small_of_countablySmall hK
  exact ReflectiveTargetLimits.exists_target_limit hAdj hG
    (PresheafAmbient.exists_limitDiagram.{u, v} C) d

end HigherToposTheory
