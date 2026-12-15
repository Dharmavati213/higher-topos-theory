import HigherToposTheory.Chapter3.MarkedCofibrations

/-!
Narrow-import regressions for the limits and colimits of marked simplicial sets, the coproduct
closure of weakly saturated classes (HTT Definition A.1.2.2) and HTT Definition 3.1.2.2. These
need no Cartesian edge theory. Run with
`lake env lean -DwarningAsError=true tests/MarkedCofibrationsImports.lean` after building the Book.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedCofibrationsImportTests

noncomputable section

/-! Coproducts of morphisms. -/

example {C : Type*} [Category C] (W : MorphismProperty C) [W.IsStableUnderCobaseChange]
    [W.IsStableUnderTransfiniteComposition.{u}] (J : Type u) [HasCoproductsOfShape J C] :
    W.IsStableUnderCoproductsOfShape J :=
  isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteComposition W J

example {C : Type*} [Category C] {J : Type*} {A B : Discrete J ⥤ C} [HasColimit A]
    [HasColimit B] (τ : A ⟶ B) (j₀ : Discrete J) (hτ : ∀ j, j ≠ j₀ → IsIso (τ.app j)) :
    IsPushout (τ.app j₀) (colimit.ι A j₀) (colimit.ι B j₀) (colimMap τ) :=
  isPushout_colimMap τ j₀ hτ

/-! Colimits. -/

example : HasColimitsOfSize.{u, u} MarkedSSet.{u} := inferInstance

example : PreservesColimitsOfSize.{u, u} forget.{u} := inferInstance

example {K : Type u} [SmallCategory K] (F : K ⥤ MarkedSSet.{u}) {c : Cocone F} (hc : IsColimit c)
    (e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj) :
    e ∈ c.pt.marked ↔ (∃ (k : K) (e' : (Δ[1] : SSet.{u}) ⟶ (F.obj k).obj),
      e' ∈ (F.obj k).marked ∧ e' ≫ (c.ι.app k).hom = e) ∨ ∃ x, SSet.const x = e :=
  mem_marked_iff_of_isColimit F hc e

example {K : Type u} [SmallCategory K] (F : K ⥤ MarkedSSet.{u}) :
    IsColimit (imageCocone F (colimit.cocone (F ⋙ forget))) :=
  isColimitImageCocone F (colimit.isColimit _)

example {A B C P : MarkedSSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P}
    (h : IsPushout f g inl inr) (e : (Δ[1] : SSet.{u}) ⟶ P.obj) :
    e ∈ P.marked ↔ (∃ e' ∈ B.marked, e' ≫ inl.hom = e) ∨ (∃ e' ∈ C.marked, e' ≫ inr.hom = e) ∨
      ∃ x, SSet.const x = e :=
  mem_marked_iff_of_isPushout h e

/-! Limits and products. -/

example : HasLimitsOfSize.{u, u} MarkedSSet.{u} := inferInstance

example : PreservesLimitsOfSize.{u, u} forget.{u} := inferInstance

example {K : Type u} [SmallCategory K] (F : K ⥤ MarkedSSet.{u}) {c : Cone F} (hc : IsLimit c)
    (e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj) :
    e ∈ c.pt.marked ↔ ∀ k, e ≫ (c.π.app k).hom ∈ (F.obj k).marked :=
  mem_marked_iff_of_isLimit F hc e

example {P X Y Z : MarkedSSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (e : (Δ[1] : SSet.{u}) ⟶ P.obj) :
    e ∈ P.marked ↔ e ≫ fst.hom ∈ X.marked ∧ e ≫ snd.hom ∈ Y.marked :=
  mem_marked_iff_of_isPullback h e

example (X Y : MarkedSSet.{u}) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

example (X Y : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (X ⊗ Y).obj) :
    e ∈ (X ⊗ Y).marked ↔ e ≫ fst X.obj Y.obj ∈ X.marked ∧ e ≫ snd X.obj Y.obj ∈ Y.marked :=
  mem_tensorObj_marked_iff X Y e

example : (𝟙_ MarkedSSet.{u}).obj = 𝟙_ SSet.{u} := rfl

example (X : MarkedSSet.{u}) {Y₁ Y₂ : MarkedSSet.{u}} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).hom = X.obj ◁ g.hom :=
  whiskerLeft_hom X g

example {X₁ X₂ : MarkedSSet.{u}} (f : X₁ ⟶ X₂) (Y : MarkedSSet.{u}) :
    (f ▷ Y).hom = f.hom ▷ Y.obj :=
  whiskerRight_hom f Y

/-! Weak saturation and Definition 3.1.2.2. -/

example {C : Type*} [Category C] [HasCoproducts.{u} C] (W : MorphismProperty C) :
    IsWeaklySaturated.{u} W ↔ W.IsStableUnderCobaseChange ∧
      W.IsStableUnderTransfiniteComposition.{u} ∧ W.IsStableUnderRetracts :=
  isWeaklySaturated_iff_of_hasCoproducts W

example {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    markedAnodyne f ↔ ∀ W : MorphismProperty MarkedSSet.{u}, W.IsStableUnderCobaseChange →
      W.IsStableUnderTransfiniteComposition.{u} → W.IsStableUnderRetracts →
      markedAnodyneGenerators ≤ W → W f :=
  markedAnodyne_iff f

example {X Y : MarkedSSet.{u}} (f : X ⟶ Y) : cofibrations f ↔ Mono f.hom := cofibrations_iff f

example : cofibrations.{u} = monomorphisms MarkedSSet.{u} := cofibrations_eq_monomorphisms

example : IsWeaklySaturated.{u} cofibrations.{u} := inferInstance

example : markedAnodyne.{u} ≤ cofibrations := markedAnodyne_le_cofibrations

end

end MarkedCofibrationsImportTests
