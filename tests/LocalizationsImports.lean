module

import HigherToposTheory.Chapter5.Localizations

/-!
Narrow-import witnesses for HTT §5.2.7 (`5.2.7.2`, `5.2.7.6`–`5.2.7.11`). Run with
`lake env lean -DwarningAsError=true tests/LocalizationsImports.lean` after building the Book.

This file is itself a module, so it sees only what `HigherToposTheory.Chapter5.Localizations`
exports publicly.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace LocalizationsImportTests

noncomputable section

/-- Narrow-import check for HTT Definition 5.2.7.2 (`IsLocalizationFunctor`). -/
example {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  IsLocalizationFunctor f

/-- Narrow-import check for `isLocalizationFunctor_of_leftAdjoint_fullSubcategory`. -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) :
    IsLocalizationFunctor L :=
  isLocalizationFunctor_of_leftAdjoint_fullSubcategory P hAdj

/-- Narrow-import check for HTT Definition 5.2.7.6 (`IsLocalizationMorphism`,
`localizationPrecompose`, `isLocalizationMorphism_iff`). -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalizationMorphism P f ↔
      P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ∧
        ∀ e : C _⦋0⦌, P (SSet.HomotopyCategory.mk e) →
          IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
            (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
              (SimplicialMap.homotopyEnrichmentEdge f))
            (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
              (SimplicialMap.homotopyEnrichmentVertex C e))) :=
  isLocalizationMorphism_iff P f

/-- Narrow-import check for `localizationPrecompose`. -/
example {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
    (e : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :=
  localizationPrecompose P f hd e

/-- Narrow-import check for localization correspondence constructors and properties. -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory) :
    IsCartesianFibration (localizationCorrespondenceProj C P) ∧
      (localizationCorrespondence C P).IsAssociatedRight (fullSubcategory C P).ι :=
  ⟨isCartesianFibration_localizationCorrespondenceProj P,
   isAssociatedRight_localizationCorrespondence P⟩

/-- Narrow-import check for `liftLocalizationEdge` and
`isLocalizationMorphism_iff_isCocartesianEdge`. -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    IsLocalizationMorphism P f ↔
      IsCocartesianEdge (localizationCorrespondenceProj C P) (liftLocalizationEdge P f hd) :=
  isLocalizationMorphism_iff_isCocartesianEdge P f hd

/-- Narrow-import check for HTT Remark 5.2.7.7 (`isLocalizationMorphism_iff_isInitial`,
`isLocalizationMorphism_iff_isHInitial`, and
`fullSubcategory_localizationMorphisms_eq_bot_or_contractibleKan`). -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    (IsLocalizationMorphism P f ↔
      IsInitial (localizationUndercategory C P (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (localizationUndercategoryVertex P f hd)) ∧
    (IsLocalizationMorphism P f ↔
      SimplicialMap.IsHInitial (localizationUndercategoryVertex P f hd)) :=
  ⟨isLocalizationMorphism_iff_isInitial P f hd, isLocalizationMorphism_iff_isHInitial P f hd⟩

/-- Narrow-import check for contractibility of the full subcategory of `C₀`-localizations
(HTT Remark 5.2.7.7). -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory) (c : C _⦋0⦌) :
    fullSubcategory (localizationUndercategory C P c) (hInitial _) = ⊥ ∨
      (SSet.KanComplex (fullSubcategory (localizationUndercategory C P c) (hInitial _) : SSet.{u}) ∧
        trivialKanFibrations
          (terminal.from
            (fullSubcategory (localizationUndercategory C P c) (hInitial _) : SSet.{u}))) :=
  fullSubcategory_localizationMorphisms_eq_bot_or_contractibleKan P c

/-- Narrow-import check for HTT Proposition 5.2.7.8 and Remark 5.2.7.9
(`IsReflectiveSubcategory`, `isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism`). -/
example {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory) :
    IsReflectiveSubcategory P ↔
      ∀ c : C _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c ∧ IsLocalizationMorphism P f :=
  isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism P

/-- Narrow-import check for HTT Example 5.2.7.10. -/
example {C : SSet.{u}} [C.Quasicategory] (h : ∃ y : C _⦋0⦌, SimplicialMap.IsHFinal y) :
    IsReflectiveSubcategory (hFinal C) :=
  isReflectiveSubcategory_hFinal_of_exists_isHFinal h

/-- Narrow-import check for HTT Corollary 5.2.7.11 (subcomplex and pullback forms). -/
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : C ⟶ D} (hp : IsCocartesianFibration p)
    (P : ObjectProperty D.HomotopyCategory) (hP : IsReflectiveSubcategory P) :
    IsReflectiveSubcategory (fun x : C.HomotopyCategory ↦ P ((SSet.mapHomotopyCategory p).obj x)) ∧
      ∃ L : C ⟶ pullback p (fullSubcategory D P).ι,
        IsQuasicategoryLeftAdjoint L (pullback.fst p (fullSubcategory D P).ι) :=
  ⟨hp.isReflectiveSubcategory_preimage P hP,
   hp.exists_leftAdjoint_pullback_fullSubcategory P hP⟩

end

end LocalizationsImportTests
