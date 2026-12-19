module

import HigherToposTheory.Chapter5.AdjointColimitLemmas

/-!
Narrow-import witnesses for HTT Lemmas 5.2.3.1, 5.2.3.2, 5.2.3.3, and 5.2.3.4 together with
correspondence-level colimit preservation (preparing Proposition 5.2.3.5). Run with
`lake env lean -DwarningAsError=true tests/AdjointColimitLemmasImports.lean` after building the
Book.

This file is itself a module, so it sees only what `HigherToposTheory.Chapter5.AdjointColimitLemmas`
exports publicly.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf edgeTargetEvaluation)
open scoped Simplicial

universe u

namespace AdjointColimitLemmasImportTests

/-- Narrow-import check for HTT Lemma 5.2.3.1. -/
example {K M : SSet.{u}} [M.Quasicategory] {q : M ⟶ Δ[1]}
    (P : K ⊗ (Δ[1] : SSet.{u}) ⟶ M)
    (hCocart : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P)) :
    trivialKanFibrations (simplicialUndercategoryFiberOneRestrict (q := q) P) :=
  trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne P hCocart

/-- Narrow-import check for HTT Lemma 5.2.3.2 (1). -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {f : (Δ[1] : SSet.{u}) ⟶ M} (hf : IsCartesianEdge q f)
    (dBar : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p)
    (hdBar : dBar ≫ simplicialUndercategoryProjection p = stdSimplex.δ (0 : Fin 2) ≫ f) :
    ∃ fBar : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p,
      stdSimplex.δ (0 : Fin 2) ≫ fBar = dBar ∧
      fBar ≫ simplicialUndercategoryProjection p = f :=
  exists_simplicialUndercategory_lift_of_isCartesianEdge p hp hf dBar hdBar

/-- Narrow-import check for HTT Lemma 5.2.3.2 (2). -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {fBar : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p}
    (hf : IsCartesianEdge q (fBar ≫ simplicialUndercategoryProjection p)) :
    IsCartesianEdge (simplicialUndercategoryProjection p) fBar :=
  isCartesianEdge_simplicialUndercategoryProjection_of_isCartesianEdge p hp hf

/-- Narrow-import check for HTT Lemma 5.2.3.3 (target evaluation trivial Kan fibration). -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c d : M _⦋0⦌} (f : SSet.Edge c d)
    (hf : IsCartesianEdge q (SSet.yonedaEquiv.symm f.edge)) :
    trivialKanFibrations
      (edgeTargetEvaluation (simplicialUndercategoryProjection p) f) :=
  trivialKanFibrations_edgeTargetEvaluation_simplicialUndercategory p hp f hf

/-- Narrow-import check for HTT Lemma 5.2.3.3 (transport isomorphism in `KanHomotopyCategory`). -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c d : M _⦋0⦌} (f : SSet.Edge c d)
    (hf : IsCartesianEdge q (SSet.yonedaEquiv.symm f.edge)) :
    let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
    let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
    IsIso ((leftFibrationTransport (simplicialUndercategoryProjection p)
      (isLeftFibration_simplicialUndercategoryProjection p)).map
        (SSet.HomotopyCategory.homMk f)) :=
  isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge p hp f hf

/-- Narrow-import check for HTT Lemma 5.2.3.3 (homotopy equivalence form). -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c d : M _⦋0⦌} (f : SSet.Edge c d)
    (hf : IsCartesianEdge q (SSet.yonedaEquiv.symm f.edge))
    (k : pullback (simplicialUndercategoryProjection p) (SSet.yonedaEquiv.symm c) ⟶
      pullback (simplicialUndercategoryProjection p) (SSet.yonedaEquiv.symm d))
    (hk :
      let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
      let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
      classOf (X := (leftFibrationTransport (simplicialUndercategoryProjection p)
        (isLeftFibration_simplicialUndercategoryProjection p)).obj (.mk c))
        (Y := (leftFibrationTransport (simplicialUndercategoryProjection p)
          (isLeftFibration_simplicialUndercategoryProjection p)).obj (.mk d)) k =
      (leftFibrationTransport (simplicialUndercategoryProjection p)
        (isLeftFibration_simplicialUndercategoryProjection p)).map
          (SSet.HomotopyCategory.homMk f)) :
    HasSimplicialHomotopyInverse k :=
  hasSimplicialHomotopyInverse_of_eq_leftFibrationTransport_simplicialUndercategory p hp f hf k hk

/-- Narrow-import check for HTT Lemma 5.2.3.4. -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} (hq : IsCartesianFibration q)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫
      pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))) :=
  hq.isColimitDiagram_comp_fiberZeroInclusion pBar hpBar

/-- Narrow-import check for correspondence-level colimit preservation (preparing Prop 5.2.3.5). -/
example {K M : SSet.{u}} {q : M ⟶ Δ[1]} (hq : IsCartesianFibration q)
    (f : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (F : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) ⊗
        (Δ[1] : SSet.{u}) ⟶ M)
    (hF₀ : SSet.ι₀ ≫ F =
      pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hF₁ : SSet.ι₁ ≫ F =
      f ≫ pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (hCocart : ∀ c : (pullback q
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ F))
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) :=
  hq.isColimitDiagram_of_cocartesianNatTrans f F hF₀ hF₁ hCocart pBar hpBar

end AdjointColimitLemmasImportTests

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.simplicialUndercategoryFiberOneRestrict,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne,
  ``HigherToposTheory.exists_simplicialUndercategory_lift_of_isCartesianEdge,
  ``HigherToposTheory.isCartesianEdge_simplicialUndercategoryProjection_of_isCartesianEdge,
  ``HigherToposTheory.trivialKanFibrations_edgeTargetEvaluation_simplicialUndercategory,
  ``HigherToposTheory.isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_of_eq_leftFibrationTransport_simplicialUndercategory,
  ``HigherToposTheory.IsCartesianFibration.isColimitDiagram_comp_fiberZeroInclusion,
  ``HigherToposTheory.IsCartesianFibration.isColimitDiagram_of_cocartesianNatTrans]
