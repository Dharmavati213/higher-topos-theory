import HigherToposTheory.Chapter2.InfinityColimits

/-!
Narrow-import regressions for HTT §1.2.13. Run with
`lake env lean -DwarningAsError=true tests/InfinityColimitsImports.lean` after building the
Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace InfinityColimitsImportTests

noncomputable section

variable {K T C : SSet.{u}}

/-! Definition 1.2.13.4 -/

example (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ LeanFormalizations.Quasicategories.IsInitial _ c :=
  Iff.rfl

example (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ LeanFormalizations.Quasicategories.IsFinal _ c :=
  Iff.rfl

example (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ LeanFormalizations.Quasicategories.IsColimitCocone p
      ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c) :=
  isInfinityColimit_iff_isColimitCocone p c

example (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p)) :=
  isInfinityLimit_iff_trivialKanFibrations p c

/-! Remark 1.2.13.5 -/

example (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ IsColimitDiagram (simplicialUndercategoryVertexEquiv p c).val :=
  isInfinityColimit_iff_isColimitDiagram p c

example (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ IsLimitDiagram (simplicialOvercategoryVertexEquiv p c).val :=
  isInfinityLimit_iff_isLimitDiagram p c

example (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (infinityColimits p) = ⊥ ∨
      (KanComplex (fullSubcategory (simplicialUndercategory p) (infinityColimits p) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategory (simplicialUndercategory p) (infinityColimits p) : SSet.{u}))) :=
  fullSubcategory_infinityColimits_eq_bot_or_contractibleKan p

example (p : K ⟶ C) :
    IsEmpty ((fullSubcategoryPullback (simplicialUndercategory p) (infinityColimits p)) _⦋0⦌) ∨
      (KanComplex (fullSubcategoryPullback (simplicialUndercategory p) (infinityColimits p)) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategoryPullback (simplicialUndercategory p) (infinityColimits p)))) :=
  fullSubcategoryPullback_infinityColimits_isEmpty_or_contractibleKan p

/-! Remark 1.2.13.7 -/

example (P : ObjectProperty C.HomotopyCategory) (p : K ⟶ (fullSubcategory C P : SSet.{u})) :
    IsPullback (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι)
      (simplicialUndercategoryProjection p)
      (simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι))
      (fullSubcategory C P).ι :=
  isPullback_simplicialUndercategory_fullSubcategory P p

example (P : ObjectProperty C.HomotopyCategory) (p : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : IsInfinityColimit (p ≫ (fullSubcategory C P).ι)
      ((simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c)) :
    IsInfinityColimit p c :=
  isInfinityColimit_of_fullSubcategory P p c hc

/-! Proposition 1.2.13.8 -/

example (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀) :
    ∃ c, IsInfinityColimit p c ∧ IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) :=
  exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp q p h

example (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q) (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c)) :
    IsInfinityColimit p c :=
  isInfinityColimit_of_isInfinityColimit_postcomp q p c hc

example [C.Quasicategory] (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) :=
  isInfinityColimit_iff_isInfinityColimit_postcomp q p h c

example [C.Quasicategory] (q : T ⟶ C)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit
      ((simplicialJoinInl K Δ[0] ≫ f) ≫ simplicialOvercategoryProjection q) c₀) :
    IsColimitDiagram f ↔ IsColimitDiagram (f ≫ simplicialOvercategoryProjection q) :=
  isColimitDiagram_iff_isColimitDiagram_comp_projection q f h

example (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀) :
    ∃ f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q,
      simplicialJoinInl K Δ[0] ≫ f = p ∧ IsColimitDiagram f ∧
        IsColimitDiagram (f ≫ simplicialOvercategoryProjection q) :=
  exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp q p h

example (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q) :
    (simplicialUndercategoryOvercategoryIso q p).hom ≫
        simplicialOvercategoryChange (r := q) (overcategoryDiagramTranspose q p) (𝟙 T)
          (simplicialUndercategoryProjection (p ≫ simplicialOvercategoryProjection q))
          (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) =
      simplicialUndercategoryProjection p :=
  simplicialUndercategoryOvercategoryIso_hom_change q p

end

end InfinityColimitsImportTests
