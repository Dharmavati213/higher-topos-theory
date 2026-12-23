module

import HigherToposTheory.Chapter3.CartesianClassifierLimitSections

/-!
Plain-import checks for HTT Proposition 3.3.3.1 and Corollary 3.3.3.2. This file is a module
and does not use `import all`, so it sees only what `CartesianClassifierLimitSections` and its
public imports export.

It checks that a caller can build `CartesianFibrationClassifiedBy Z p` from a Cartesian
equivalence `Z ⟶ cartesianClassifierPullback p`, and that the functors and natural
transformations of `limitSectionsNatIso` are identified with the printed `Map♭` constructions
through public equations.
-/

open CategoryTheory SSet HigherToposTheory

universe u v

/-- Classification by a Cartesian equivalence to the classifier pullback, through the
public lemma. -/
example {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (f : Z ⟶ cartesianClassifierPullback p) (hf : MarkedSSet.IsCartesianEquivalence f) :
    CartesianFibrationClassifiedBy Z p :=
  cartesianFibrationClassifiedBy_of_isCartesianEquivalence f hf

/-- The same, by unfolding the definition. -/
example {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (f : Z ⟶ cartesianClassifierPullback p) (hf : MarkedSSet.IsCartesianEquivalence f) :
    CartesianFibrationClassifiedBy Z p := by
  unfold CartesianFibrationClassifiedBy
  exact Relation.EqvGen.rel _ _ ⟨f, hf⟩

/-- Classification is symmetric in the chain of Cartesian equivalences: a Cartesian
equivalence out of the classifier pullback also classifies. -/
example {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (f : cartesianClassifierPullback p ⟶ Z) (hf : MarkedSSet.IsCartesianEquivalence f) :
    CartesianFibrationClassifiedBy Z p :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f, hf⟩)

section Naturality

variable (K : SSet.{v})

example (Z : MarkedSSetOver (simplicialRightCone K)) :
    LimitSectionCondition K Z ↔ MarkedSSet.markedAnodyne.rlp Z.hom ∧
      categoricalEquivalences
        (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z).hom :=
  Iff.rfl

example (Z : LimitSectionFibrations K) :
    (coneSectionsFunctor K).obj Z =
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K))) Z.obj :
        SSet.{v}) :=
  coneSectionsFunctor_obj K Z

example (Z : LimitSectionFibrations K) :
    (coneVertexSectionsFunctor K).obj Z =
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (rightConePointMap K)) Z.obj :
        SSet.{v}) :=
  coneVertexSectionsFunctor_obj K Z

example (Z : LimitSectionFibrations K) :
    (restrictedSectionsFunctor K).obj Z =
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K))
        ((Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).obj Z.obj) :
        SSet.{v}) :=
  restrictedSectionsFunctor_obj K Z

example (Z : LimitSectionFibrations K) :
    Arrow.mk ((coneVertexEvaluation K).app Z) =
      Arrow.mk (MarkedSSet.flatMapOverPrecomp (rightConePointSection K) Z.obj) :=
  coneVertexEvaluation_app K Z

example (Z : LimitSectionFibrations K) :
    Arrow.mk ((coneSectionRestriction K).app Z) =
      Arrow.mk (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z.obj).hom :=
  coneSectionRestriction_app K Z

/-- The components transfer properties of the printed maps: restriction is a categorical
equivalence exactly when condition (2) holds. -/
example (Z : LimitSectionFibrations K) :
    categoricalEquivalences ((coneSectionRestriction K).app Z) ↔
      categoricalEquivalences
        (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z.obj).hom := by
  have h := congrArg (fun f : Arrow SSet.{v} ↦ categoricalEquivalences f.hom)
    (coneSectionRestriction_app K Z)
  dsimp only [Arrow.mk_hom] at h
  exact Iff.of_eq h

example : (rightConePointSection K).left = MarkedSSet.sharp.map (rightConePointMap K) :=
  rfl

end Naturality
