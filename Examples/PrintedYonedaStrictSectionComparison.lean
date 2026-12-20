module

import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.GeometricKanComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.Op
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
The walking arrow has distinct endpoints. Its actual right mapping space
and the strict target representable fibre are both terminal. The two
original maps into the classifier value then agree after localization.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PrintedYonedaStrictSectionComparisonExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev x : I _⦋0⦌ := I.δ 1 edge
private abbrev y : I _⦋0⦌ := I.δ 0 edge
private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev J := U.obj I
private abbrev R := HigherToposTheory.rightMappingSpace (C := J) (ULift.up x) (ULift.up y)
private abbrev F := pullback (printedYonedaStrictProjection y)
  (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))

private def walkingIso : J ≅ (Δ[1] : SSet.{1}) :=
  stdSimplexULiftIso.app ⦋1⦌

private def walkingOppIso : (U.obj I.op).op ≅ (Δ[1] : SSet.{1}) :=
  SSet.opFunctor.mapIso (U.mapIso (stdSimplex.opIso ⦋1⦌)) ≪≫
    SSet.opFunctor.mapIso walkingIso ≪≫ stdSimplex.opIso ⦋1⦌

private def terminalMap {S : SSet.{1}} (e : S ≅ (Δ[1] : SSet.{1}))
    (s t : S _⦋0⦌) (hs : e.hom.app (op ⦋0⦌) s = stdSimplex.obj₀Equiv.symm 0)
    (ht : e.hom.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 1) :
    IsTerminal (HigherToposTheory.rightMappingSpace s t) := by
  let f := HigherToposTheory.rightMappingSpaceMap e.hom s t
  let _ : IsIso f := isIso_rightMappingSpaceMap_of_iso e s t
  let e' := (asIso f) ≪≫ eqToIso (by rw [hs, ht])
  exact ((isTerminal_rightMappingSpace_stdSimplex.{1} (by decide : (0 : Fin 2) ≤ 1)).ofIso
      (rightMappingSpaceIso _ _).symm).ofIso e'.symm

private def sourceTerminal : IsTerminal R :=
  terminalMap walkingIso (ULift.up x) (ULift.up y)
    (by apply stdSimplex.obj₀Equiv.injective; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rfl)

private def fibreTerminal : IsTerminal F := by
  let a := printedYonedaEvaluationVertex y
  let b := printedYonedaEvaluationVertex x
  let e := leftMappingSpaceOpIso a b
  let s := SSet.opObjEquiv.symm b
  let t := SSet.opObjEquiv.symm a
  let h := terminalMap walkingOppIso s t
    (by apply stdSimplex.obj₀Equiv.injective; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let h' := h.ofIso (rightMappingSpaceIso s t)
  let hOp := h'.ofIso e.symm
  let hDoubleOp := hOp.isTerminalObj SSet.opFunctor
  exact hDoubleOp.ofIso ((SSet.opFunctorCompOpFunctorIso.app _ ) ≪≫
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).symm)

private def strictArrow : R ⟶ F := fibreTerminal.from R

private def yonedaArrow : R ⟶ HigherToposTheory.rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y) :=
  HigherToposTheory.rightMappingSpaceMap (printedYonedaEmbedding I) (ULift.up x) (ULift.up y)

private theorem actualEvaluation :
    toKanHomotopyCategory.map (yonedaArrow ≫ printedYonedaRightMappingToSections x y ≫
        printedYonedaSectionIdentityEvaluation x y) =
      toKanHomotopyCategory.map (strictArrow ≫ printedYonedaStrictTargetFiberComparison x y) := by
  let _ : I.Quasicategory := quasicategory_stdSimplex 1
  let q := stdSimplex.isTerminalObj₀.from (printedYonedaValueFiber x y)
  let t := printedYonedaStrictTargetFiberComparison x y
  have ht : simplicialGeometricWeakEquivalences t := printedYonedaStrictTargetFiberComparison_geometric x y
  have hqt : IsIso (t ≫ q) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (t ≫ q)
      (fibreTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom]
    infer_instance
  have hq : IsIso (toKanHomotopyCategory.map q) := by
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 ht
    have h : IsIso (toKanHomotopyCategory.map (t ≫ q)) := Functor.map_isIso _ _
    rw [Functor.map_comp] at h
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map t) (toKanHomotopyCategory.map q)
  apply (cancel_mono (toKanHomotopyCategory.map q)).1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The maps compared here are induced by the original edge with its
distinct endpoints, and the comparison uses the chosen section map. -/
example :
    x ≠ y ∧
    toKanHomotopyCategory.map (yonedaArrow ≫ printedYonedaRightMappingToSections x y ≫
        printedYonedaSectionIdentityEvaluation x y) =
      toKanHomotopyCategory.map (strictArrow ≫ printedYonedaStrictTargetFiberComparison x y) ∧
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x y) := by
  let _ : I.Quasicategory := quasicategory_stdSimplex 1
  refine ⟨fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
      (congrArg (stdSimplex.obj₀Equiv (n := 1)) h), actualEvaluation, ?_⟩
  have : IsIso strictArrow := (sourceTerminal.uniqueUpToIso fibreTerminal).isIso_hom
  exact printedYonedaRightMappingToSections_geometric_of_identity_comparison x y strictArrow
    (MorphismProperty.of_isIso _ _) actualEvaluation

private def originalEdge : J.Edge (ULift.up x : J _⦋0⦌) (ULift.up y : J _⦋0⦌) :=
  Edge.mk (ULift.up edge) rfl rfl

private def originalEdgeProbe : (Δ[0] : SSet.{1}) ⟶ R :=
  SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv (X := J) _ _).symm originalEdge) ≫
    (rightMappingSpaceIso _ _).inv

-- The localization equality also holds on the probe named by the
-- nondegenerate edge itself.
example :
    toKanHomotopyCategory.map (originalEdgeProbe ≫ yonedaArrow ≫
      printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) =
    toKanHomotopyCategory.map (originalEdgeProbe ≫ strictArrow ≫ printedYonedaStrictTargetFiberComparison x y) := by
  rw [Functor.map_comp _ originalEdgeProbe, Functor.map_comp _ originalEdgeProbe, actualEvaluation]

end

end PrintedYonedaStrictSectionComparisonExamples
