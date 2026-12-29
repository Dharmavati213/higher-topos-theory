module

import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.GeometricKanComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.Op
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse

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
    (s t : S _⦋0⦌) {i j : Fin 2} (hij : i ≤ j)
    (hs : e.hom.app (op ⦋0⦌) s = stdSimplex.obj₀Equiv.symm i)
    (ht : e.hom.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm j) :
    IsTerminal (HigherToposTheory.rightMappingSpace s t) := by
  let f := HigherToposTheory.rightMappingSpaceMap e.hom s t
  let _ : IsIso f := isIso_rightMappingSpaceMap_of_iso e s t
  let e' := (asIso f) ≪≫ eqToIso (by rw [hs, ht])
  exact ((isTerminal_rightMappingSpace_stdSimplex.{1} hij).ofIso
      (rightMappingSpaceIso _ _).symm).ofIso e'.symm

private def sourceTerminal : IsTerminal R :=
  terminalMap walkingIso (ULift.up x) (ULift.up y) (by decide : (0 : Fin 2) ≤ 1)
    (by apply stdSimplex.obj₀Equiv.injective; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rfl)

private def fibreTerminal : IsTerminal F := by
  let a := printedYonedaEvaluationVertex y
  let b := printedYonedaEvaluationVertex x
  let e := leftMappingSpaceOpIso a b
  let s := SSet.opObjEquiv.symm b
  let t := SSet.opObjEquiv.symm a
  let h := terminalMap walkingOppIso s t (by decide : (0 : Fin 2) ≤ 1)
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

/-- The original nondegenerate edge computes the same class through the
common-cylinder comparison. The endpoint argument uses the original
endomorphism space at the source. -/
example :
    toKanHomotopyCategory.map (originalEdgeProbe ≫ yonedaArrow ≫
      printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) =
    toKanHomotopyCategory.map originalEdgeProbe ≫ printedYonedaOriginalRightMappingValueComparison x y := by
  let _ : I.Quasicategory := quasicategory_stdSimplex 1
  let h := terminalMap walkingIso (ULift.up x) (ULift.up x) (by decide : (0 : Fin 2) ≤ 0)
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  obtain ⟨H⟩ := printedYonedaLiteralIdentityCylinder_homotopy_of_terminal x h
  rw [Functor.map_comp _ originalEdgeProbe]
  exact congrArg (toKanHomotopyCategory.map originalEdgeProbe ≫ ·)
    (printedYonedaRightMappingToSections_value_comparison_of_identity x y H)


private instance : PreservesLimitsOfSize.{0,0} U := by
  change PreservesLimitsOfSize.{0,0} SSet.uliftFunctor.{1,0}
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def liftedRightMappingIso {K : SSet.{0}} (a b : K _⦋0⦌) :
    U.obj (HigherToposTheory.rightMappingSpace a b) ≅
      HigherToposTheory.rightMappingSpace (C := U.obj K) (ULift.up a) (ULift.up b) := by
  let f := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) b)
  let g := SSet.const (X := Δ[0]) a
  let b' : (Δ[0] : SSet.{1}) ⟶ U.obj K := SSet.const (ULift.up b)
  let f' := leftJoinExtensionsProjection b'
  let g' : (Δ[0] : SSet.{1}) ⟶ U.obj K := SSet.const (ULift.up a)
  let e := uliftPointOvercategoryIso.{0,1} b
  let i := uliftStdIso.{0,1} ⦋0⦌
  have h : U.map g = i.hom ≫ g' := by
    rw [← Iso.inv_comp_eq]
    exact uliftPoint_diagram_eq a
  let sq : IsPullback (U.map (pullback.fst f g) ≫ e.hom)
      (U.map (pullback.snd f g) ≫ i.hom) f' g' := ((IsPullback.of_hasPullback f g).map U).of_iso
    (Iso.refl _) e i (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((uliftPointOvercategoryIso_projection.{0,1} b).symm.trans (Category.comp_id _).symm)
    (h.trans (Category.comp_id _).symm)
  exact U.mapIso (rightMappingSpaceIso a b) ≪≫ sq.isoPullback ≪≫
    (rightMappingSpaceIso (X := U.obj K) (ULift.up a) (ULift.up b)).symm

private abbrev Parallel := WalkingParallelPair
private abbrev V : SSet.{0} := nerve Parallel
private abbrev leftVertex : V _⦋0⦌ := nerveEquiv.symm WalkingParallelPair.zero
private abbrev rightVertex : V _⦋0⦌ := nerveEquiv.symm WalkingParallelPair.one
private abbrev ParallelHom := WalkingParallelPair.zero ⟶ WalkingParallelPair.one
private abbrev parallelR := HigherToposTheory.rightMappingSpace (C := U.obj V) (ULift.up leftVertex) (ULift.up rightVertex)

private def parallelEndTerminal :
    IsTerminal (HigherToposTheory.rightMappingSpace (C := U.obj V) (ULift.up leftVertex) (ULift.up leftVertex)) := by
  let z := WalkingParallelPair.zero
  let e := liftedRightMappingIso leftVertex leftVertex
  let e' := ordinaryNerveRightMappingIso z z
  let h : IsTerminal (ordinaryNerveHomConstant z z) := by
    apply Functor.isTerminalConst
    refine IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ ULift.up (𝟙 z)) ?_
    intro _ f
    apply ConcreteCategory.hom_ext
    intro q
    apply ULift.ext
    have hId (g : WalkingParallelPairHom WalkingParallelPair.zero WalkingParallelPair.zero) :
        g = WalkingParallelPairHom.id WalkingParallelPair.zero := by cases g; rfl
    exact hId (f q).down
  exact ((h.ofIso e'.symm).isTerminalObj U).ofIso e

private def parallelVertex (f : ParallelHom) :
    (U.obj (ordinaryNerveRightMappingSpace WalkingParallelPair.zero WalkingParallelPair.one)) _⦋0⦌ :=
  ULift.up ((ordinaryNerveRightMappingVertexEquiv WalkingParallelPair.zero WalkingParallelPair.one).symm f)

private def parallelProbe (f : ParallelHom) : (Δ[0] : SSet.{1}) ⟶ parallelR :=
  SSet.const (parallelVertex f) ≫ (liftedRightMappingIso leftVertex rightVertex).hom

private theorem parallelProbe_ne :
    parallelProbe WalkingParallelPairHom.left ≠
      parallelProbe WalkingParallelPairHom.right := by
  intro h
  apply (show (WalkingParallelPairHom.left : ParallelHom) ≠
      WalkingParallelPairHom.right from by decide)
  apply (ordinaryNerveRightMappingVertexEquiv WalkingParallelPair.zero WalkingParallelPair.one).symm.injective
  have hc : (SSet.const (X := Δ[0]) (parallelVertex WalkingParallelPairHom.left)) =
      SSet.const (parallelVertex WalkingParallelPairHom.right) :=
    (cancel_mono (liftedRightMappingIso leftVertex rightVertex).hom).1 h
  have h₀ : parallelVertex WalkingParallelPairHom.left = parallelVertex WalkingParallelPairHom.right :=
    (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const _))
  exact ULift.up.inj h₀

/-- The same evaluated map compares on both distinct arrows of the original
parallel pair, whose right mapping space has two vertices. -/
example :
    parallelProbe WalkingParallelPairHom.left ≠
      parallelProbe WalkingParallelPairHom.right ∧
    (∀ f : ParallelHom,
      toKanHomotopyCategory.map (parallelProbe f ≫
        HigherToposTheory.rightMappingSpaceMap (printedYonedaEmbedding V)
          (ULift.up leftVertex) (ULift.up rightVertex) ≫
        printedYonedaRightMappingToSections leftVertex rightVertex ≫
        printedYonedaSectionIdentityEvaluation leftVertex rightVertex) =
      toKanHomotopyCategory.map (parallelProbe f) ≫
        printedYonedaOriginalRightMappingValueComparison leftVertex rightVertex) ∧
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections leftVertex rightVertex) := by
  obtain ⟨H⟩ := printedYonedaLiteralIdentityCylinder_homotopy_of_terminal leftVertex parallelEndTerminal
  refine ⟨parallelProbe_ne, fun f ↦ ?_, ?_⟩
  · rw [Functor.map_comp _ (parallelProbe f),
      printedYonedaRightMappingToSections_value_comparison_of_identity leftVertex rightVertex H]
  · exact printedYonedaRightMappingToSections_geometric_of_literalIdentity leftVertex rightVertex H


end

end PrintedYonedaStrictSectionComparisonExamples
