module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.EnrichedFamilyPrism
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCylinderMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import HigherToposTheory.Chapter1.GeometricRealizationUniverse

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}

variable {A : SmallSimplicialCategory.{u}} (a b : A)

private abbrev av : (U.obj (N.obj A)) _⦋0⦌ :=
  ULift.up ((coherentNerveVertexEquiv A).symm a)
private abbrev bv : (U.obj (N.obj A)) _⦋0⦌ :=
  ULift.up ((coherentNerveVertexEquiv A).symm b)

def liftedEnrichedCylinder :
    U.obj (a ⟶[SSet.{u}] b) ⟶ cylinderMappingFiber (av a) (bv b) :=
  U.map (coherentHomToRightMapping a b ≫ rightMappingSpaceCylinderInclusion _ _) ≫
    (cylinderMappingFiberULiftIso ((coherentNerveVertexEquiv A).symm a)
      ((coherentNerveVertexEquiv A).symm b)).hom

theorem liftedEnrichedCylinder_prism :
    cylinderFamilyPrism (liftedEnrichedCylinder a b) = liftedEnrichedPrism a b :=
  cylinderMappingFiberULiftIso_prism _ _ _

theorem liftedEnrichedCylinder_geometric [ (N.obj A).Quasicategory] (h : (a ⟶[SSet.{u}] b).KanComplex) :
    simplicialGeometricWeakEquivalences (liftedEnrichedCylinder a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_ulift_iff _).2
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (coherentHomToRightMapping_geometric a b h)
        (geometric_rightCylinder _ _))) (MorphismProperty.of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
theorem liftedEnrichedCylinder_post_geometric [(N.obj A).Quasicategory] (h : (a ⟶[SSet.{u}] b).KanComplex)
    (T : EnrichedFunctor SSet.{u} A KanCat.{u}) (hT : IsIso (T.map a b)) :
    simplicialGeometricWeakEquivalences (liftedEnrichedCylinder a b ≫
      cylinderMappingFiberMap (liftedSimplicialNerveMap T) (av a) (bv b)) := by
  let : (U.obj (N.obj A)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h' : IsIso (T.map (coherentNerveVertexEquiv A (av a).down)
      (coherentNerveVertexEquiv A (bv b).down)) := by
    change IsIso (T.map (coherentNerveVertexEquiv A ((coherentNerveVertexEquiv A).symm a))
      (coherentNerveVertexEquiv A ((coherentNerveVertexEquiv A).symm b)))
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let : IsIso (rightMappingSpaceMap (liftedSimplicialNerveMap T) (av a) (bv b)) :=
    isIso_rightMappingSpaceMap_liftedSimplicialNerveMap T _ _ h'
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ (liftedEnrichedCylinder_geometric a b h) ?_
  exact (geometric_cylinderMappingFiberMap_iff (liftedSimplicialNerveMap T) _ _).2
    (MorphismProperty.of_isIso _ _)

end
end HigherToposTheory
