module

public import HigherToposTheory.Chapter5.AdjunctionComposition
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.RightExact

/-!
# Composition of geometric morphisms

[HTT Definition 6.1.0.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
presents an ∞-topos as an accessible left exact localization of presheaves of
small spaces on a small ∞-category. As in Proposition 5.5.1.2(3),
accessibility is tested on the endofunctor obtained by applying the
localization and then its fully faithful right adjoint.

[HTT Definition 6.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=618)
gives the pushforward orientation for geometric morphisms.
[HTT Remark 6.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
composes the inverse images in reverse order by Proposition 5.2.2.6 and the dual of
Proposition 5.3.2.4(1).
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherToposTheory

/-- The `u`-small shape version of κ-continuity (HTT 5.3.4.5).
The test shapes are in the ambient simplicial universe but are degreewise
`u`-small. -/
structure IsKappaContinuousOfSize {C D : SSet.{v}} (F : C ⟶ D) (κ : Cardinal.{u}) :
    Prop where
  /-- The source is a quasicategory. -/
  sourceQuasicategory : C.Quasicategory
  /-- The target is a quasicategory. -/
  targetQuasicategory : D.Quasicategory
  /-- The filtering cardinal is regular. -/
  isRegular : κ.IsRegular
  /-- Small filtered colimits exist in the source. -/
  exists_colimit {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (d : K ⟶ C) : ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c
  /-- Postcomposition preserves small filtered colimits. -/
  preserves_colimit {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ F)

-- The smallness bound remains separate even when the ambient level is larger.
set_option linter.checkUnivs false in
/-- HTT Definition 6.1.0.4, using the original `u`-small presheaves in a
common ambient universe with the target. -/
def IsInfinityTopos (X : SSet.{max (u + 1) v}) : Prop :=
  ∃ C : SSet.{u}, C.Quasicategory ∧
    ∃ (L : PresheafAmbient.presheaves.{u, v} C ⟶ X)
      (R : X ⟶ PresheafAmbient.presheaves.{u, v} C),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ

set_option linter.checkUnivs false in
/-- HTT Definition 6.3.1.1 with a specified left adjoint. A morphism from
`X` to `Y` has pushforward `X ⟶ Y` and inverse image `Y ⟶ X`. -/
structure GeometricMorphism (X Y : SSet.{max (u + 1) v}) where
  /-- The source is an ∞-topos. -/
  sourceTopos : IsInfinityTopos.{u, v} X
  /-- The target is an ∞-topos. -/
  targetTopos : IsInfinityTopos.{u, v} Y
  /-- The original right adjoint. -/
  pushforward : X ⟶ Y
  /-- The specified inverse image. -/
  inverseImage : Y ⟶ X
  /-- The inverse image is left adjoint to the pushforward. -/
  adjunction : IsQuasicategoryLeftAdjoint inverseImage pushforward
  /-- The inverse image is left exact. -/
  leftExact : IsLeftExact inverseImage

/-- The dual of HTT Proposition 5.3.2.4(1) for the Book predicate. -/
theorem IsKappaLeftExact.comp {X Y Z : SSet.{w}} {κ : Cardinal.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsKappaLeftExact f κ) (hg : IsKappaLeftExact g κ) :
    IsKappaLeftExact (f ≫ g) κ := by
  rw [isKappaLeftExact_iff_op, Functor.map_comp]
  exact ((isKappaLeftExact_iff_op f κ).1 hf).comp ((isKappaLeftExact_iff_op g κ).1 hg)

/-- HTT Remark 6.3.1.4. The pushforwards compose in the given order and the
specified inverse images compose in reverse order. -/
def GeometricMorphism.comp {X Y Z : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) (g : GeometricMorphism.{u, v} Y Z) :
    GeometricMorphism.{u, v} X Z where
  sourceTopos := f.sourceTopos
  targetTopos := g.targetTopos
  pushforward := f.pushforward ≫ g.pushforward
  inverseImage := g.inverseImage ≫ f.inverseImage
  adjunction := isQuasicategoryLeftAdjoint_comp _ _ _ _ g.adjunction f.adjunction
  leftExact := g.leftExact.comp f.leftExact

end HigherToposTheory
