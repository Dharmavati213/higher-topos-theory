module

import HigherToposTheory.Chapter4.FiniteColimits

/-!
Narrow-import regression test for `HigherToposTheory.Chapter4.FiniteColimits`
(HTT Proposition 4.4.2.2, Remark 4.4.2.3, Corollary 4.4.2.4, and Corollary 4.4.2.5).

Run with `lake env lean -DwarningAsError=true tests/FiniteColimitsImports.lean` after building the
Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.DiagramDecomposition
open scoped Simplicial

universe u

namespace FiniteColimitsImportTests

-- HTT Proposition 4.4.2.2 & Remark 4.4.2.3
example {L₀ K' L K C : SSet.{u}} [C.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (p : K ⟶ C)
    (qMid : simplicialRightCone L₀ ⟶ C)
    (hqMid : simplicialRightConeDiagram.app L₀ ≫ qMid = (a ≫ j) ≫ p)
    (hcMid : IsColimitDiagram qMid)
    (qLeft : simplicialRightCone K' ⟶ C)
    (hqLeft : simplicialRightConeDiagram.app K' ≫ qLeft = j ≫ p)
    (hcLeft : IsColimitDiagram qLeft)
    (qRight : simplicialRightCone L ⟶ C)
    (hqRight : simplicialRightConeDiagram.app L ≫ qRight = b ≫ p)
    (hcRight : IsColimitDiagram qRight) :=
  exists_spanDecomposition_extension_and_trivialKanFibrations h p
    qMid hqMid hcMid qLeft hqLeft hcLeft qRight hqRight hcRight

example {L₀ K' L K C : SSet.{u}} [C.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (p : K ⟶ C) (q : decompositionSSet (spanDiagram h) ⟶ C)
    (hp : prefixInclusion (spanDiagram h) ≫ q = p)
    (hcolim : ∀ i : SpanIdx.{u}, IsColimitDiagram (coneMap (spanDiagram h) i ≫ q))
    (c : (simplicialUndercategory q) _⦋0⦌) :
    IsInfinityColimit p
      ((simplicialUndercategoryChange (r := p) q (prefixInclusion (spanDiagram h)) (𝟙 C)
        (by rw [Category.comp_id, hp])).app (op ⦋0⦌) c) ↔
    IsInfinityColimit (spanHornInclusion h ≫ q)
      ((simplicialUndercategoryChange (r := spanHornInclusion h ≫ q) q (spanHornInclusion h)
        (𝟙 C) (by simp)).app (op ⦋0⦌) c) :=
  isInfinityColimit_iff_isPushout_of_spanDecomposition h p q hp
    (hcolim .mid) (hcolim .left) (hcolim .right) c

example {L₀ K' C : SSet.{u}} [C.Quasicategory] (a : L₀ ⟶ K') (p : K' ⟶ C)
    (qMid : simplicialRightCone L₀ ⟶ C)
    (hqMid : simplicialRightConeDiagram.app L₀ ≫ qMid = a ≫ p)
    (hcMid : IsColimitDiagram qMid)
    (qLeft : simplicialRightCone K' ⟶ C)
    (hqLeft : simplicialRightConeDiagram.app K' ≫ qLeft = p) :=
  isTerminal_inducedColimitComparisonSpace a p qMid hqMid hcMid qLeft hqLeft

example {L₀ K' L K C : SSet.{u}} [C.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (p : K ⟶ C)
    (hMid : ∃ qMid : simplicialRightCone L₀ ⟶ C,
      simplicialRightConeDiagram.app L₀ ≫ qMid = (a ≫ j) ≫ p ∧ IsColimitDiagram qMid)
    (hLeft : ∃ qLeft : simplicialRightCone K' ⟶ C,
      simplicialRightConeDiagram.app K' ≫ qLeft = j ≫ p ∧ IsColimitDiagram qLeft)
    (hRight : ∃ qRight : simplicialRightCone L ⟶ C,
      simplicialRightConeDiagram.app L ≫ qRight = b ≫ p ∧ IsColimitDiagram qRight)
    (hPush : AdmitsPushouts C) :
    ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p ∧ IsColimitDiagram pBar :=
  exists_isColimitDiagram_of_isPushout h p hMid hLeft hRight hPush

example {L₀ K' L K C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (f : C ⟶ C')
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar)
    (hMid : ∃ qMid : simplicialRightCone L₀ ⟶ C,
      simplicialRightConeDiagram.app L₀ ≫ qMid = (a ≫ j) ≫ (simplicialJoinInl K Δ[0] ≫ pBar) ∧
      IsColimitDiagram qMid ∧ IsColimitDiagram (qMid ≫ f))
    (hLeft : ∃ qLeft : simplicialRightCone K' ⟶ C,
      simplicialRightConeDiagram.app K' ≫ qLeft = j ≫ (simplicialJoinInl K Δ[0] ≫ pBar) ∧
      IsColimitDiagram qLeft ∧ IsColimitDiagram (qLeft ≫ f))
    (hRight : ∃ qRight : simplicialRightCone L ⟶ C,
      simplicialRightConeDiagram.app L ≫ qRight = b ≫ (simplicialJoinInl K Δ[0] ≫ pBar) ∧
      IsColimitDiagram qRight ∧ IsColimitDiagram (qRight ≫ f))
    (hPresPush : PreservesPushouts f) :
    IsColimitDiagram (pBar ≫ f) :=
  isColimitDiagram_postcomp_of_isPushout f h pBar hpBar hMid hLeft hRight hPresPush

-- HTT Corollary 4.4.2.4
example (C : SSet.{u}) [C.Quasicategory] :
    AdmitsFiniteColimits C ↔ HasInitialObject C ∧ AdmitsPushouts C :=
  admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C

example (C : SSet.{u}) [C.Quasicategory] :
    HasInitialObject C ↔ ∃ x : C _⦋0⦌, SimplicialMap.IsHInitial x :=
  hasInitialObject_iff_exists_isHInitial C

example (C : SSet.{u}) :
    AdmitsPushouts C ↔
      ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C,
        ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c :=
  admitsPushouts_iff_exists_isInfinityColimit C

example (C : SSet.{u}) :
    AdmitsFiniteColimits C ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
        ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c :=
  admitsFiniteColimits_iff_exists_isInfinityColimit C

-- HTT Corollary 4.4.2.5
example {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (hFin : AdmitsFiniteColimits C) (f : C ⟶ C') :
    PreservesFiniteColimits f ↔ PreservesInitialObjects f ∧ PreservesPushouts f :=
  preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts hFin f

example {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C') :
    PreservesInitialObjects f ↔
      ∀ x : C _⦋0⦌, SimplicialMap.IsHInitial x → SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) :=
  preservesInitialObjects_iff_isHInitial f

example {C C' : SSet.{u}} (f : C ⟶ C') :
    PreservesFiniteColimits f ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌),
        IsInfinityColimit p c →
          IsInfinityColimit (p ≫ f)
            ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c) :=
  preservesFiniteColimits_iff_isInfinityColimit_postcomp f

end FiniteColimitsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.SpanIdx,
  ``HigherToposTheory.nerveSpanIsoHorn20,
  ``HigherToposTheory.spanDiagram,
  ``HigherToposTheory.isRightAnodyne_nerveInclusion_spanDiagram,
  ``HigherToposTheory.isCofinal_nerveInclusion_spanDiagram,
  ``HigherToposTheory.spanHornInclusion,
  ``HigherToposTheory.isRightAnodyne_spanHornInclusion,
  ``HigherToposTheory.spanCones,
  ``HigherToposTheory.isTerminal_inducedColimitComparisonSpace,
  ``HigherToposTheory.exists_spanDecomposition_extension_and_trivialKanFibrations,
  ``HigherToposTheory.isInfinityColimit_iff_isPushout_of_spanDecomposition,
  ``HigherToposTheory.exists_isColimitDiagram_of_isPushout,
  ``HigherToposTheory.isColimitDiagram_postcomp_of_isPushout,
  ``HigherToposTheory.HasInitialObject,
  ``HigherToposTheory.hasInitialObject_iff_exists_isHInitial,
  ``HigherToposTheory.AdmitsPushouts,
  ``HigherToposTheory.AdmitsFiniteColimits,
  ``HigherToposTheory.admitsPushouts_iff_exists_isInfinityColimit,
  ``HigherToposTheory.admitsFiniteColimits_iff_exists_isInfinityColimit,
  ``HigherToposTheory.admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts,
  ``HigherToposTheory.PreservesInitialObjects,
  ``HigherToposTheory.preservesInitialObjects_iff_isHInitial,
  ``HigherToposTheory.PreservesPushouts,
  ``HigherToposTheory.PreservesFiniteColimits,
  ``HigherToposTheory.preservesFiniteColimits_iff_isInfinityColimit_postcomp,
  ``HigherToposTheory.preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts]
