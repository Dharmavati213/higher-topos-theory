module

import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.WalkingIdempotent
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
The walking idempotent has two distinct endomorphisms at its sole vertex.
The strict comparison is tested on the lifted original edge of each
endomorphism and on the original section map at that vertex.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PrintedYonedaStrictSectionEquivalenceExamples

noncomputable section

private abbrev C := SingleObj (ULift.{0} WalkingIdempotentEnd)
private abbrev a : C := SingleObj.star _
private abbrev x : (Idem.{0}) _⦋0⦌ := nerveEquiv.symm a
private abbrev liftedIndex := SSet.uliftFunctor.{1, 0}.obj (Idem.{0})
private abbrev R := HigherToposTheory.rightMappingSpace (C := liftedIndex) (ULift.up x) (ULift.up x)

private def liftedEdge (f : a ⟶ a) : (Δ[1] : SSet.{1}) ⟶ liftedIndex :=
  (uliftStdIso.{0,1} ⦋1⦌).inv ≫
    SSet.uliftFunctor.map (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))

private def probe (f : a ⟶ a) : (Δ[0] : SSet.{1}) ⟶ R :=
  SSet.const (rightMappingSpaceEdgeVertex (liftedEdge f) rfl rfl)

private def idempotent : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem probe_distinct : probe (𝟙 a) ≠ probe idempotent := by
  intro h
  let e := HigherToposTheory.rightMappingSpaceHomEquiv (X := liftedIndex)
    (Δ[0] : SSet.{1}) (ULift.up x) (ULift.up x)
  have he := congrArg (fun g : (Δ[0] : SSet.{1}) ⟶ R ↦ (e g).val) h
  unfold e probe at he
  rw [rightMappingSpaceHomEquiv_const_edgeVertex, rightMappingSpaceHomEquiv_const_edgeVertex] at he
  have hm := (cancel_epi (HigherToposTheory.simplicialJoinStdIso 0 0).hom).1 he
  have hs :
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (𝟙 a)) : (Δ[1] : SSet.{0}) ⟶ Idem) =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ idempotent) :=
    (fullyFaithfulSSetULift.{0,1}).map_injective ((cancel_epi (uliftStdIso.{0,1} ⦋1⦌).inv).1 hm)
  have hf := SSet.yonedaEquiv.symm.injective hs
  have hh := congrArg (fun p : ComposableArrows C 1 ↦ p.hom) hf
  exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down hh)

/-- Evaluation of the chosen comparison uses both distinct original endomorphism probes. -/
example :
    probe (𝟙 a) ≠ probe idempotent ∧
    (∀ f : a ⟶ a,
      toKanHomotopyCategory.map (probe f ≫
        HigherToposTheory.rightMappingSpaceMap (printedYonedaEmbedding Idem)
          (ULift.up x) (ULift.up x) ≫
        printedYonedaRightMappingToSections x x ≫ printedYonedaSectionIdentityEvaluation x x) =
      toKanHomotopyCategory.map (probe f) ≫ printedYonedaOriginalRightMappingValueComparison x x) ∧
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x x) := by
  refine ⟨probe_distinct, fun f ↦ ?_, printedYonedaRightMappingToSections_geometric x x⟩
  rw [Functor.map_comp _ (probe f), printedYonedaRightMappingToSections_value_comparison]

end

end PrintedYonedaStrictSectionEquivalenceExamples
