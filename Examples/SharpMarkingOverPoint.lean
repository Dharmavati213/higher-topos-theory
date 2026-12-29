module

import HigherToposTheory.Chapter3.SharpMarkingOverPoint

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace SharpMarkingOverPointExamples

noncomputable section

private abbrev I : SSet.{u} := Δ[1]
private abbrev J : SSet.{u} := coherentIso
private abbrev H : SSet.{u} := Λ[1, 0]
private abbrev outerHornInclusion : H.{u} ⟶ I.{u} := Λ[1, 0].ι
private abbrev Target : MarkedSSetOver (Δ[0] : SSet.{u}) := sharpOverPoint J

private def family : J ⟶ (sharpMapOver (sharpOverPoint I) Target : SSet.{u}) :=
  curry (sharpHomEquivMarkedCore (I ⊗ J) Target.left (sharp.map (snd I J))) ≫
    (sharpMapOverPointIso I Target).inv

-- The parameter is the walking isomorphism. Restriction to the first vertex
-- leaves the parameter coordinate varying in the actual marked core.
example :
    uncurry ((family ≫ sharpMapOverPrecomp (sharpOverPointMap outerHornInclusion.{u}) Target) ≫
        (sharpMapOverPointIso H Target).hom) ≫
      (markedCore Target.left).ι = snd H J := by
  rw [Category.assoc, sharpMapOverPointIso_precomp, ← Category.assoc, uncurry_pre_app,
    Category.assoc]
  have h : uncurry (family ≫ (sharpMapOverPointIso I Target).hom) ≫
      (markedCore Target.left).ι = snd I J := by
    rw [family, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry]
    rfl
  rw [h]
  exact whiskerRight_snd outerHornInclusion J

-- The inclusion of the first vertex of the interval induces a Cartesian
-- equivalence on the maximal markings over the point.
example : IsCartesianEquivalence (sharpOverPointMap outerHornInclusion.{u}) :=
  isCartesianEquivalence_sharpOverPointMap_of_anodyneExtensions (anodyneExtensions.horn_ι 0)

end

end SharpMarkingOverPointExamples
