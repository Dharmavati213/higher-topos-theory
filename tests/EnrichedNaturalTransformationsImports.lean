module

import HigherToposTheory

open CategoryTheory HigherToposTheory
open EnrichedFunctorCategory MonoidalCategory

example : List Lean.Name :=
  [``EnrichedFunctorCategory, ``EnrichedFunctorCategory.homEquiv,
   ``EnrichedFunctorCategory.homOfComponents, ``EnrichedFunctorCategory.source_map_id,
   ``EnrichedFunctorCategory.source_map_comp]

universe u v h k

-- A composite transformation exposes the square for the composite of its actual components.
example {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type h} {D : Type k} [EnrichedCategory V C] [EnrichedCategory V D]
    {F G H : EnrichedFunctorCategory V C D} (a : F ⟶ G) (b : G ⟶ H) (X Y : C) :
    F.toEnrichedFunctor.map X Y ≫
      eHomWhiskerLeft V (ForgetEnrichment.of V (F.toEnrichedFunctor.obj X))
        (app a Y ≫ app b Y) =
    H.toEnrichedFunctor.map X Y ≫
      eHomWhiskerRight V (app a X ≫ app b X)
        (ForgetEnrichment.of V (H.toEnrichedFunctor.obj Y)) := by
  simpa only [app_comp] using naturality (a ≫ b) X Y

open scoped Simplicial

-- The existing simplicial presheaf comparison can consume a categorical transformation.
example {B : SmallSimplicialCategory.{u}} (F G : SimplicialPresheaf B) :
    letI : EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}
    (of F ⟶ of G) ≃ F.Transformation G := by
  letI : EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}
  exact homEquivBraidedUnit (of F) (of G)
