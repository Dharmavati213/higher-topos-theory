module

import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
Narrow-import witnesses for HTT Definition 1.2.13.4, Remarks 1.2.13.5 and 1.2.13.7 and
Proposition 1.2.13.8 for colimits in the printed sense. Run with
`lake env lean -DwarningAsError=true tests/InfinityColimitComparisonImports.lean` after building
the Book.

The module alone supplies the Book colimits and limits, the predicates of Definition 1.2.12.1 and
its dual, the comparisons for a quasicategory and the restated results. This file is itself a
module, so it sees only what the module exports. The axiom audit lists each theorem credited in
the ledger by this unit.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace InfinityColimitComparisonImportTests

/-! ### Definition 1.2.13.4 -/

example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ SimplicialMap.IsHInitial c :=
  isInfinityColimit_iff_isHInitial p c

example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ SimplicialMap.IsHFinal c :=
  isInfinityLimit_iff_isHFinal p c

example {K C : SSet.{u}} {p : K ⟶ C} {c : (simplicialUndercategory p) _⦋0⦌}
    (hc : IsInfinityColimit p c) : SimplicialMap.IsHInitial c :=
  hc.isHInitial

example {K C : SSet.{u}} {p : K ⟶ C} {c : (simplicialOvercategory p) _⦋0⦌}
    (hc : IsInfinityLimit p c) : SimplicialMap.IsHFinal c :=
  hc.isHFinal

/-! ### Remark 1.2.13.5 -/

example {K C : SSet.{u}} [C.Quasicategory] (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) :=
  isColimitDiagram_iff_isHInitial f

example {K C : SSet.{u}} [C.Quasicategory] (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram f ↔ SimplicialMap.IsHFinal
      ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ f)).symm ⟨f, rfl⟩) :=
  isLimitDiagram_iff_isHFinal f

example (X : SSet.{u}) (x : X.HomotopyCategory) :
    hInitial X x ↔ SimplicialMap.IsHInitial (HomotopyCategory.objEquiv x) :=
  Iff.rfl

example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    hInitial (simplicialUndercategory p) = infinityColimits p :=
  hInitial_simplicialUndercategory p

example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (hInitial _) = ⊥ ↔
      ¬ ∃ c : (simplicialUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial c :=
  fullSubcategory_hInitial_simplicialUndercategory_eq_bot_iff p

example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (hInitial _) = ⊥ ∨
      (KanComplex (fullSubcategory (simplicialUndercategory p) (hInitial _) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategory (simplicialUndercategory p) (hInitial _) : SSet.{u}))) :=
  fullSubcategory_hInitial_simplicialUndercategory_eq_bot_or_contractibleKan p

example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    IsEmpty ((fullSubcategoryPullback (simplicialUndercategory p) (hInitial _)) _⦋0⦌) ∨
      (KanComplex (fullSubcategoryPullback (simplicialUndercategory p) (hInitial _)) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategoryPullback (simplicialUndercategory p) (hInitial _)))) :=
  fullSubcategoryPullback_hInitial_simplicialUndercategory_isEmpty_or_contractibleKan p

/-! ### Remark 1.2.13.7 -/

example {K C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{u})) (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c)) :
    SimplicialMap.IsHInitial c :=
  isHInitial_of_fullSubcategory P p c hc

example {K C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : (simplicialUndercategory (p ≫ (fullSubcategory C P).ι)) _⦋0⦌)
    (hc : SimplicialMap.IsHInitial c)
    (hD : P (HomotopyCategory.mk
      ((simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι)).app (op ⦋0⦌) c))) :
    ∃ c₀ : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c₀ = c ∧
        SimplicialMap.IsHInitial c₀ :=
  exists_isHInitial_of_fullSubcategory P p c hc hD

/-! ### Proposition 1.2.13.8 -/

example {K T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀ : (simplicialUndercategory (p ≫ simplicialOvercategoryProjection q)) _⦋0⦌,
      SimplicialMap.IsHInitial c₀) :
    ∃ c : (simplicialUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial c ∧
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
          (op ⦋0⦌) c) :=
  exists_isHInitial_of_exists_isHInitial_postcomp q p h

example {K T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀ : (simplicialUndercategory (p ≫ simplicialOvercategoryProjection q)) _⦋0⦌,
      SimplicialMap.IsHInitial c₀)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) :=
  isHInitial_iff_isHInitial_postcomp q p h c

example {K T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (h : ∃ c₀ : (simplicialUndercategory
        ((simplicialJoinInl K Δ[0] ≫ f) ≫ simplicialOvercategoryProjection q)) _⦋0⦌,
      SimplicialMap.IsHInitial c₀) :
    SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) ↔
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl K Δ[0] ≫ f ≫ simplicialOvercategoryProjection q)).symm
            ⟨f ≫ simplicialOvercategoryProjection q, rfl⟩) :=
  isHInitial_iff_isHInitial_comp_projection q f h

end InfinityColimitComparisonImportTests

/-! ### Axiom audit -/

-- HTT Definition 1.2.13.4.
#print axioms isInfinityColimit_iff_isHInitial
#print axioms isInfinityLimit_iff_isHFinal
#print axioms IsInfinityColimit.isHInitial
#print axioms IsInfinityLimit.isHFinal
-- HTT Remark 1.2.13.5.
#print axioms isColimitDiagram_iff_isHInitial
#print axioms isLimitDiagram_iff_isHFinal
#print axioms hInitial_simplicialUndercategory
#print axioms fullSubcategory_hInitial_simplicialUndercategory_eq_bot_iff
#print axioms fullSubcategory_hInitial_simplicialUndercategory_eq_bot_or_contractibleKan
#print axioms fullSubcategoryPullback_hInitial_simplicialUndercategory_isEmpty_or_contractibleKan
-- HTT Remark 1.2.13.7.
#print axioms isHInitial_of_fullSubcategory
#print axioms exists_isHInitial_of_fullSubcategory
-- HTT Proposition 1.2.13.8.
#print axioms exists_isHInitial_of_exists_isHInitial_postcomp
#print axioms isHInitial_iff_isHInitial_postcomp
#print axioms isHInitial_iff_isHInitial_comp_projection
