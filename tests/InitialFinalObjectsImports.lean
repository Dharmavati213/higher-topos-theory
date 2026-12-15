import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
Narrow-import regressions for HTT Remark 1.2.12.6, Example 1.2.12.7 and Remark 1.2.12.8. Run with
`lake env lean -DwarningAsError=true tests/InitialFinalObjectsImports.lean` after building the Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace InitialFinalObjectsImportTests

/-! Remark 1.2.12.6. -/

example (V : Type v) [Category V] [MonoidalCategory V] {C : Type u} [EnrichedCategory V C]
    (c : C) : IsEnrichedInitial V c ↔ ∀ d : C, Nonempty (IsTerminal (c ⟶[V] d)) :=
  Iff.rfl

example (V : Type v) [Category V] [MonoidalCategory V] [BraidedCategory V] {C : Type u}
    [EnrichedCategory V C] (c : C) : IsEnrichedInitial V c ↔ IsEnrichedFinal V (op c) :=
  isEnrichedInitial_iff_isEnrichedFinal_op V c

example {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ ∀ y : X _⦋0⦌, Nonempty (IsTerminal
      (toSimplicialGeometricHomotopyCategory.obj
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
          coherentRealization coherentRealizationObjectsIso x y))) :=
  SimplicialMap.isHInitial_iff toSimplicialGeometricHomotopyCategory x

example {X : SSet.{u}} {x : X _⦋0⦌} (h : SimplicialMap.IsHInitial x) :
    Nonempty (IsInitial (SSet.HomotopyCategory.mk x)) :=
  h.isInitial_homotopyCategory

example {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial (e.hom.app _ x) ↔ SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_iff_of_iso e x

example {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔
      trivialKanFibrations (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :=
  isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x

example {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔ ∀ y : C _⦋0⦌,
      trivialKanFibrations
        (terminal.from (LeanFormalizations.Quasicategories.leftMappingSpace x y)) :=
  isInitial_iff_trivialKanFibrations_leftMappingSpace x

/-! Example 1.2.12.7. -/

example {C : Type u} [Category.{v} C] (X : C) :
    IsFinal (nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  isFinal_nerve_iff_nonempty_isTerminal X

example {C : Type u} [Category.{v} C] (X : C) :
    LeanFormalizations.Quasicategories.IsInitial (nerve C) (nerveEquiv.symm X) ↔
      Nonempty (IsInitial X) :=
  isInitial_nerve_iff_nonempty_isInitial X

example {C : Type u} [Category.{u} C] {X : C}
    (h : SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X)) : Nonempty (IsTerminal X) :=
  h.nonempty_isTerminal_nerve

example {C : Type u} [Category.{u} C] {X : C}
    (h : SimplicialMap.IsHInitial (X := nerve C) (nerveEquiv.symm X)) : Nonempty (IsInitial X) :=
  h.nonempty_isInitial_nerve

example {A : Type u} [PartialOrder A] (b : A) :
    SimplicialMap.IsHFinal (X := nerve A) (nerveEquiv.symm b) ↔ Nonempty (IsTerminal b) :=
  SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal b

example {A : Type u} [PartialOrder A] (a : A) :
    SimplicialMap.IsHInitial (X := nerve A) (nerveEquiv.symm a) ↔ Nonempty (IsInitial a) :=
  SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial a

-- Every boundary of dimension at least three extends into a nerve.
example {C : Type u} [Category.{v} C] (f : (∂Δ[3] : SSet.{max u v}) ⟶ nerve C) :
    ∃ g : Δ[3] ⟶ nerve C, ∂Δ[3].ι ≫ g = f :=
  exists_extension_boundary_nerve 2 le_rfl f

example {C : Type u} [Category.{u} C] (X : C)
    (h : ∀ Y : (nerve C) _⦋0⦌,
      simplicialGeometricWeakEquivalences (rightMappingComparison Y (nerveEquiv.symm X))) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_rightMappingComparison X h

/-! Remark 1.2.12.8. -/

example {A B : SSet.{u}} {i : A ⟶ B} (hi : SSet.innerAnodyneExtensions i) :
    SimplicialMap.IsCategoricalEquivalence i :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hi

example : ∃ (X Y : SSet.{u}) (f : X ⟶ Y) (x : X _⦋0⦌), ¬ X.Quasicategory ∧ Y.Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence f ∧ ¬ IsFinal X x ∧ IsFinal Y (f.app _ x) :=
  exists_isCategoricalEquivalence_not_isFinal_isFinal

example : ∃ (X : SSet.{u}) (x y : X _⦋0⦌), ¬ X.Quasicategory ∧
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) ∧
    IsFinal X x ∧ ¬ IsFinal X y :=
  exists_not_quasicategory_iso_isFinal_not_isFinal

example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  not_quasicategory_horn_two_one

end InitialFinalObjectsImportTests
