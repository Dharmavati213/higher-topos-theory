module

import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
Narrow-import witnesses for HTT Proposition 5.2.3.5 (left adjoints preserve all colimits;
right adjoints preserve all limits) and its supporting API in
`HigherToposTheory.Chapter5.AdjointColimitPreservation`.

Run with `lake env lean -DwarningAsError=true tests/AdjointColimitPreservationImports.lean`
after building the Book. This file is a `module`, so it sees only what
`HigherToposTheory.Chapter5.AdjointColimitPreservation` exports publicly.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace AdjointColimitPreservationImportTests

/-- Narrow-import check: categorical equivalences preserve and reflect limit diagrams. -/
example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SSet.categoricalEquivalences q)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (f ≫ q) ↔ IsLimitDiagram f :=
  isLimitDiagram_comp_iff_of_categoricalEquivalences hq f

/-- Narrow-import check: Book categorical equivalences preserve and reflect limit diagrams. -/
example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SimplicialMap.IsCategoricalEquivalence q)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (f ≫ q) ↔ IsLimitDiagram f :=
  isLimitDiagram_comp_iff_of_isCategoricalEquivalence hq f

/-- Narrow-import check: categorical equivalences preserve and reflect colimit diagrams. -/
example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SSet.categoricalEquivalences q)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram (f ≫ q) ↔ IsColimitDiagram f :=
  isColimitDiagram_comp_iff_of_categoricalEquivalences hq f

/-- Narrow-import check: Book categorical equivalences preserve and reflect colimit diagrams. -/
example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SimplicialMap.IsCategoricalEquivalence q)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram (f ≫ q) ↔ IsColimitDiagram f :=
  isColimitDiagram_comp_iff_of_isCategoricalEquivalence hq f

/-- Narrow-import check: strict fiber-1 undercategory isomorphism. -/
noncomputable example {A M : SSet.{u}} (q : M ⟶ Δ[1])
    (r : A ⟶ correspondenceFiber q 1) :
    simplicialUndercategory r ≅
      pullback
        (simplicialUndercategoryProjection
          (r ≫ pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1))) ≫
          q)
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) :=
  simplicialUndercategoryFiberOneIso q r

/-- Narrow-import check: correspondence form of HTT Proposition 5.2.3.5 (first clause). -/
example {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {M : IntervalCorrespondence C D} (hCart : IsCartesianFibration M.projection)
    {f : C ⟶ D} (hf : M.IsAssociatedLeft f)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) :=
  hf.isColimitDiagram_comp hCart pBar hpBar

/-- Narrow-import check: HTT Proposition 5.2.3.5 (first clause — left adjoints preserve colimits). -/
example {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) :=
  hAdj.isColimitDiagram_comp pBar hpBar

/-- Narrow-import check: opposite of an interval correspondence. -/
noncomputable example {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    IntervalCorrespondence D.op C.op :=
  M.op

/-- Narrow-import check: opposite of a quasicategory adjunction. -/
noncomputable example {C D : SSet.{u}} (M : QuasicategoryAdjunction C D) :
    QuasicategoryAdjunction D.op C.op :=
  M.op

/-- Narrow-import check: opposite of `IsAssociatedRight` gives `IsAssociatedLeft`. -/
example {C D : SSet.{u}} {M : IntervalCorrespondence C D} {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    M.op.IsAssociatedLeft (opFunctor.map g) :=
  hg.op_isAssociatedLeft

/-- Narrow-import check: opposite of `IsAssociatedLeft` gives `IsAssociatedRight`. -/
example {C D : SSet.{u}} {M : IntervalCorrespondence C D} {f : C ⟶ D}
    (hf : M.IsAssociatedLeft f) :
    M.op.IsAssociatedRight (opFunctor.map f) :=
  hf.op_isAssociatedRight

/-- Narrow-import check: opposite duality of adjunctions (`f ⊣ g → gᵒᵖ ⊣ fᵒᵖ`). -/
example {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) :
    IsQuasicategoryLeftAdjoint (opFunctor.map g) (opFunctor.map f) :=
  hAdj.op

/-- Narrow-import check: HTT Proposition 5.2.3.5 (second clause — right adjoints preserve limits). -/
example {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g)
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D) (hpBar : IsLimitDiagram pBar) :
    IsLimitDiagram (pBar ≫ g) :=
  hAdj.isLimitDiagram_comp pBar hpBar

end AdjointColimitPreservationImportTests
