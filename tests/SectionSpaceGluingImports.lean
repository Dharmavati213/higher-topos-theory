module

import HigherToposTheory.Chapter4.SectionSpaceGluing

/-!
Narrow-import witnesses for gluing section spaces of right fibrations. Run with
`lake env lean -DwarningAsError=true tests/SectionSpaceGluingImports.lean` after building the
Book.

The module alone supplies restriction with an explicit identification of base diagrams, the
diagram and cone of section spaces over a cocone of shapes, the limit statements for colimits,
pushouts and coproducts, the Kan fibration property of restriction along monomorphisms, the
product lemma for simplicial homotopy inverses, and the gluing comparisons for discrete
diagrams, pushouts and sequential colimits. This file is itself a module, so it sees only what
the module exports. The definitional equations below are the ones that later units of hub
tracker #1940 use to build the skeletal induction for cofinality.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction rightFibrations
  HasSimplicialHomotopyInverse IsRightCofinal)
open scoped Simplicial SSet.modelCategoryQuillen

universe w v u

namespace SectionSpaceGluingImportTests
noncomputable section

variable {A B T T' X Y : SSet.{u}}

/-! ### Exported definitions -/

example (p : X ⟶ Y) (g : B ⟶ Y) (k : A ⟶ B) :
    sectionSpaceRestrictTo p k (rfl : k ≫ g = k ≫ g) = sectionSpaceRestriction k p g :=
  rfl

example {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}} (c : Cocone D) (p : X ⟶ Y)
    (g : c.pt ⟶ Y) (j : Jᵒᵖ) :
    (sectionSpaceDiagram c p g).obj j = sectionSpace p (c.ι.app j.unop ≫ g) :=
  rfl

example {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}} (c : Cocone D) (p : X ⟶ Y)
    (g : c.pt ⟶ Y) {j j' : J} (f : j ⟶ j') :
    (sectionSpaceDiagram c p g).map f.op = sectionSpaceRestrictTo p (D.map f) (c.w_assoc f g) :=
  rfl

example {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}} (c : Cocone D) (p : X ⟶ Y)
    (g : c.pt ⟶ Y) (j : Jᵒᵖ) :
    (sectionSpaceCone c p g).π.app j = sectionSpaceRestriction (c.ι.app j.unop) p g :=
  rfl

example {J : Type v} [Category.{w} J] {D D' : J ⥤ SSet.{u}} (c : Cocone D) (c' : Cocone D')
    (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt) (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j)
    (p : X ⟶ Y) (g : c.pt ⟶ Y) (j : Jᵒᵖ) :
    (sectionSpaceDiagramMap c c' α φ hφ p g).app j =
      sectionSpaceRestrictTo p (α.app j.unop) (sectionSpaceDiagramMap_w hφ g j.unop) :=
  rfl

/-! ### Exported theorems -/

example {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (p : X ⟶ Y) (g : c.pt ⟶ Y) : IsLimit (sectionSpaceCone c p g) :=
  isLimitSectionSpaceCone hc p g

example {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'} {b : B ⟶ T'} (h : IsPushout a i j b)
    (p : X ⟶ Y) (g : T' ⟶ Y) :
    IsPullback (sectionSpaceRestriction j p g) (sectionSpaceRestriction b p g)
      (sectionSpaceRestriction a p (j ≫ g))
      (sectionSpaceRestrictTo p i (h.w_assoc g).symm) :=
  isPullback_sectionSpaceRestrictTo_of_isPushout h p rfl rfl rfl (h.w_assoc g).symm

example {I : Type v} {S : I → SSet.{u}} {c : Cofan S} (hc : IsColimit c) (p : X ⟶ Y)
    (g : c.pt ⟶ Y) :
    IsLimit (Fan.mk (sectionSpace p g) fun i ↦ sectionSpaceRestriction (c.inj i) p g) :=
  isLimitSectionSpaceFan hc p g

example {I : Type v} {S S' : I → SSet.{u}} {c : Cofan S} (hc : IsColimit c) {c' : Cofan S'}
    (hc' : IsColimit c') (α : Discrete.functor S' ⟶ Discrete.functor S) (φ : c'.pt ⟶ c.pt)
    (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j) (h : ∀ j, IsRightCofinal (α.app j)) :
    IsRightCofinal φ :=
  isRightCofinal_of_isColimit_of_isDiscrete hc hc' α φ hφ h

end

end SectionSpaceGluingImportTests

example : List Lean.Name := [
  ``HigherToposTheory.fibration_sectionSpaceRestriction,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_piMap,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isColimit_nat]
