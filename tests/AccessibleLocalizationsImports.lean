module

import HigherToposTheory.Chapter5.AccessibleLocalizations

/-!
Narrow-import witnesses for HTT Proposition 5.5.1.2 and Remark 5.5.1.6. Run with
`lake env lean -DwarningAsError=true tests/AccessibleLocalizationsImports.lean` after building the
Book.

This file is itself a module, so it sees only what
`HigherToposTheory.Chapter5.AccessibleLocalizations` exports publicly.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v w

namespace AccessibleLocalizationsImportTests

noncomputable section

/-- Public name availability list for `HigherToposTheory.Chapter5.AccessibleLocalizations`. -/
example : List Lean.Name :=
  [ ``naturallyEquivalent_iff_areHomotopic,
    ``IsSmallKappaContinuous.of_le,
    ``IsSmallKappaContinuous.of_areHomotopic,
    ``IsSmallKappaContinuous.comp,
    ``IsQuasicategoryLeftAdjoint.isSmallKappaContinuous,
    ``exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction,
    ``IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous,
    ``accessibleLocalization_tfae,
    ``admitsSmallColimits_of_isLocalizationFunctor,
    ``IsPresentableQuasicategory.of_isLocalizationFunctor,
    ``IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous,
    ``IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous ]

/-- Multi-step closure check combining `of_le`, `of_areHomotopic`, and `comp` under the narrow
import. -/
example {C D E : SSet.{u}} {F F' : C ⟶ D} {G : D ⟶ E} {κ τ : Cardinal.{v}}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    (hFF' : AreHomotopic F F') (hG : IsSmallKappaContinuous.{u, v, w} G τ) :
    IsSmallKappaContinuous.{u, v, w} (F' ≫ G) τ :=
  ((hF.of_le hτ hκτ).of_areHomotopic hFF').comp hG

/-- Multi-step derivation under the narrow import: from a localization adjunction between accessible
quasicategories and a natural equivalence `f ≫ g ≃ L`, derive `κ`-continuity of `L` for some small
regular cardinal `κ` and accessibility of `D` back from `f ≫ g`. -/
example {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {L : C ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hAccC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hAccD : IsAccessibleQuasicategory.{u, u + 1} D)
    (hNat : NaturallyEquivalent (f ≫ g) L) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} L τ ∧
      IsAccessibleQuasicategory.{u, u + 1} D := by
  obtain ⟨τ, hgCont, hColCτ⟩ :=
    exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction hAdj hg hAccC hAccD
  have hfgCont : IsSmallKappaContinuous.{u + 1, u, u} (f ≫ g) τ :=
    (hAdj.isSmallKappaContinuous hColCτ).comp hgCont
  exact ⟨τ, hfgCont.of_areHomotopic ((naturallyEquivalent_iff_areHomotopic _ _).1 hNat),
    IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hAdj hg hAccC hfgCont⟩

/-- Multi-step derivation under the narrow import: if `C` is presentable and a localization
endofunctor `L : C ⟶ C` has accessible essential image, then `essentialImageSubcategory L` is
presentable. -/
example {C : SSet.{u + 1}} [C.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} C) (L : C ⟶ C)
    (hLoc : IsLocalizationEndofunctor L)
    (hAccEss : IsAccessibleQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1})) :
    IsPresentableQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1}) := by
  obtain ⟨κ, hCont⟩ := ((accessibleLocalization_tfae hPres.1 L hLoc).out 1 3).1 hAccEss
  exact IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous
    hPres L hLoc hCont

/-- Multi-step derivation under the narrow import: for an accessible localization adjunction out of
a presentable quasicategory at arbitrary ambient universe `v`, the target has all `u`-small colimits
and is presentable. -/
example {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hPres : IsPresentableQuasicategory.{u, v} C)
    (hAccD : IsAccessibleQuasicategory.{u, v} D) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} D ∧
      IsPresentableQuasicategory.{u, v} D :=
  ⟨admitsSmallColimits_of_isLocalizationFunctor hAdj hg hPres.2,
   IsPresentableQuasicategory.of_isLocalizationFunctor hAdj hg hPres hAccD⟩

end

end AccessibleLocalizationsImportTests
