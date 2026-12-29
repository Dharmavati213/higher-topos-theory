module

import HigherToposTheory

open CategoryTheory HigherToposTheory

universe u v

example (D K : SSet.{u}) [D.Quasicategory] (q : simplicialRightCone K ⟶ D) :
    SSet.Quasicategory (oppositePresheafEnlargement D) ∧
      SimplicialMap.IsFullyFaithful (oppositeYonedaEnlargement D) ∧
      PresheafUniversalProperty.AdmitsSmallColimits (oppositePresheafEnlargement D) ∧
      (IsColimitDiagram (IndAmbient.liftCone.{u, u+1} q ≫ oppositeYonedaEnlargement D) ↔
        IsColimitDiagram q) :=
  ⟨inferInstance, oppositeYonedaEnlargement_isFullyFaithful D,
    oppositePresheafEnlargement_admitsSmallColimits D,
    isColimitDiagram_oppositeYonedaEnlargement_lift_iff q⟩

example : Lean.Name := ``HigherToposTheory.exists_colimitCompleteEnlargement

example (D : SSet.{max u v}) (K : SSet.{(max u v) + 1}) [FunctorToTypes.Small.{v} K]
    (p : K ⟶ oppositePresheafEnlargement D) :
    ∃ q : simplicialRightCone K ⟶ oppositePresheafEnlargement D,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q :=
  exists_colimitDiagram_oppositePresheafEnlargement p
