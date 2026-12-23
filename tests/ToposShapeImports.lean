module

import HigherToposTheory.Chapter7.ToposShape.PowerShape
import HigherToposTheory.Chapter7.ToposShape.SheafShape

/-!
The modules on the shape of an ∞-topos give its public names. A geometric morphism from `Y` to `X`
gives a morphism from the shape of `Y` to the shape of `X`, and `proSpaces` unfolds to an opposite.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``proSpaces, ``quasicategory_proSpaces, ``exists_eq_proVertex, ``isFinal_proVertex_id,
    ``isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits,
    ``exists_isKappaCompactObject, ``isAccessibleFunctor_of_isQuasicategoryLeftAdjoint,
    ``isProSpace_of_isQuasicategoryLeftAdjoint, ``isProSpace_shapeFunctor, ``toposShape,
    ``areHomotopic_inverseImage, ``areHomotopic_pushforward, ``proHomEquiv, ``shapeMap,
    ``shapeMap_comp, ``shapeMap_id, ``shapeMap_congr, ``shapeClass_eq_unit,
    ``exists_shapeClass_eq_homMk, ``shapeIso, ``shapeIso_hom_comp_shapeMap,
    ``isShapeEquivalence_iff, ``IsShapeEquivalence.comp,
    ``isShapeEquivalence_of_isFullyFaithful, ``isShapeEquivalence_of_categoricalEquivalences,
    ``nonempty_toposShape_iso_id_iff, ``exists_toposShape_iso_id_iff,
    ``isShapeEquivalence_identityMorphism_iff, ``globalSectionsMorphism,
    ``not_isShapeEquivalence_powerMorphism]

/-- The morphism of shapes has the direction of the geometric morphism. -/
noncomputable example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    HomotopyCategory.mk (toposShape qY) ⟶ HomotopyCategory.mk (toposShape qX) :=
  shapeMap p qX qY

/-- `Pro(𝒮)` is the opposite of the full subcategory, on the nose. -/
example : proSpaces.{u} = (fullSubcategory _ proSpaceObjects.{u} : SSet.{u + 1}).op := rfl
