module

import HigherToposTheory.Chapter4.RelativeColimitBaseChange

/-!
Narrow-import witnesses for HTT Lemma 4.3.1.13, Proposition 4.3.1.14, Corollary 4.3.1.15, and
Corollary 4.3.1.16. Run with
`lake env lean -DwarningAsError=true tests/RelativeColimitBaseChangeImports.lean` after building
the Book.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace RelativeColimitBaseChangeImportTests

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔
      LeanFormalizations.Quasicategories.IsInitial
        (pullback p (simplicialUndercategoryProjection
          (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D)))
        (relativeInitialTargetVertex p c) :=
  isRelativeInitial_iff_isInitial_pullback_undercategory p c

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔ SimplicialMap.IsHInitial (relativeInitialTargetVertex p c) :=
  isRelativeInitial_iff_isHInitial_pullback_undercategory p c

example {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q)
    [InnerFibration p] [InnerFibration r] (hq : IsCartesianFibration q)
    (hpres : ∀ u : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge q u → IsCartesianEdge r (u ≫ p))
    (c : C _⦋0⦌)
    (hc : IsRelativeInitial
      (baseChangeMap w (SSet.const (q.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ E))
      (strictFiberVertex q c rfl)) :
    IsRelativeInitial p c :=
  isRelativeInitial_of_fiber_isRelativeInitial w hq hpres c hc

example {K C D E E' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] [E'.Quasicategory]
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q)
    [InnerFibration p] (hq : IsCartesianFibration q) (hr : IsCartesianFibration r)
    (hpres : ∀ u : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge q u → IsCartesianEdge r (u ≫ p))
    (s : E' ⟶ E) (f' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s) :
    IsRelativeColimit (baseChangeMap w s) f' ↔
      IsRelativeColimit p (f' ≫ pullback.fst q s) :=
  isRelativeColimit_pullback_iff w hq hr hpres s f'

example {K C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (p : C ⟶ E) (hp : IsCartesianFibration p) (e : E _⦋0⦌)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)) :
    IsColimitDiagram f ↔ IsRelativeColimit p (f ≫ pullback.fst p (SSet.const e)) :=
  isColimitDiagram_fiber_iff_isRelativeColimit p hp e f

end RelativeColimitBaseChangeImportTests

example : List Lean.Name := [
  ``HigherToposTheory.relativeInitialComparison,
  ``HigherToposTheory.IsRelativeInitial,
  ``HigherToposTheory.IsRelativeColimit,
  ``HigherToposTheory.simplicialUndercategoryIdVertex,
  ``HigherToposTheory.relativeInitialTargetVertex,
  ``HigherToposTheory.categoricalFibrations_of_isLeftFibration,
  ``HigherToposTheory.simplicialUndercategoryPullbackIso,
  ``HigherToposTheory.simplicialUndercategoryConeVertexIso,
  ``HigherToposTheory.isRelativeColimit_iff_isRelativeInitial_undercategory,
  ``HigherToposTheory.isRelativeInitial_iff_isRelativeColimit_empty,
  ``HigherToposTheory.isRelativeColimit_pullback_of_isRelativeColimit,
  ``HigherToposTheory.isRelativeInitial_pullback_of_isRelativeInitial,
  ``HigherToposTheory.isRelativeInitial_iff_isInitial_pullback_undercategory,
  ``HigherToposTheory.isInitial_simplicialUndercategoryIdVertex,
  ``HigherToposTheory.isRelativeInitial_iff_isHInitial_pullback_undercategory,
  ``HigherToposTheory.innerFibration_simplicialUndercategoryPostcomp,
  ``HigherToposTheory.isCartesianEdge_simplicialUndercategoryPostcomp_of_isCartesianEdge,
  ``HigherToposTheory.isCartesianFibration_simplicialUndercategoryPostcomp,
  ``HigherToposTheory.isCartesianEdge_simplicialUndercategoryPostcomp_iff,
  ``HigherToposTheory.isRelativeInitial_of_fiber_isRelativeInitial,
  ``HigherToposTheory.isRelativeColimit_pullback_iff,
  ``HigherToposTheory.isColimitDiagram_iff_isRelativeColimit_of_isTerminal,
  ``HigherToposTheory.isColimitDiagram_fiber_iff_isRelativeColimit]
