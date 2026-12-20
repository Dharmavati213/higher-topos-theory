module

import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Postcomposition over the walking edge

The Cartesian map is the identity of the walking edge. The coCartesian map
projects its product with another walking edge onto the first factor.
The lifted edge moves in the first factor and is constant in the second.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.CocartesianSliceExponentials

namespace Examples.CocartesianSliceExponentials

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev p : I ⟶ I := 𝟙 I
private abbrev q : I ⨯ I ⟶ I := Limits.prod.fst
private abbrev x : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private def liftEdge : I ⟶ I ⨯ I := Limits.prod.lift (𝟙 I) (SSet.const x)

private theorem projectionPullback :
    IsPullback (Limits.prod.snd : I ⨯ I ⟶ I) q
      (terminal.from I) (terminal.from I) :=
  (IsPullback.of_hasBinaryProduct' I I).flip

private theorem hq : IsCocartesianFibration q :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback projectionPullback
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

private def selectedOver : Over.mk p ⟶ exponential p (I ⨯ I) :=
  (transposeEquiv p p (I ⨯ I)).symm (pullback.fst p p ≫ liftEdge)

private abbrev selected : I ⟶ (exponential p (I ⨯ I)).left := selectedOver.left

private theorem selected_base : selected ≫ (exponential p (I ⨯ I)).hom = p :=
  Over.w selectedOver

private def selectedTest : I ⟶ pullback p (selected ≫ (exponential p (I ⨯ I)).hom) :=
  pullback.lift (𝟙 I) (𝟙 I) (by simp)

private theorem selectedTranspose {K : SSet.{0}}
    (a : K ⟶ pullback p (selected ≫ (exponential p (I ⨯ I)).hom)) :
    a ≫ simplexTranspose p selected =
      a ≫ pullback.fst p (selected ≫ (exponential p (I ⨯ I)).hom) ≫ liftEdge := by
  let t := liftEdge
  let b : K ⟶ pullback p p := pullback.lift
    (a ≫ pullback.fst p (selected ≫ (exponential p (I ⨯ I)).hom))
    (a ≫ pullback.snd p (selected ≫ (exponential p (I ⨯ I)).hom)) (by
      simp only [Category.assoc, pullback.condition]
      exact congrArg (a ≫ pullback.snd p (selected ≫ (exponential p (I ⨯ I)).hom) ≫ ·)
        selected_base)
  change a ≫ simplexTranspose p selectedOver.left = _
  rw [simplexTranspose_comp_eq selectedOver a b (pullback.lift_fst _ _ _).symm
    (pullback.lift_snd _ _ _).symm]
  rw [show transposeEquiv p p (I ⨯ I) selectedOver = pullback.fst p p ≫ t from
    Equiv.apply_symm_apply _ _]
  rw [← Category.assoc, pullback.lift_fst, Category.assoc]

private theorem selectedIsSpecial : IsSpecialEdge p q selected := by
  intro a _
  rw [selectedTranspose]
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback projectionPullback
  rw [Category.assoc, Category.assoc, liftEdge, Limits.prod.lift_snd, SSet.comp_const]
  let : (⊤_ SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration (terminal.from I) := (quasicategory_iff_innerFibration I).1 inferInstance
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const (terminal.from I) x

/-- Evaluation on the walking edge recovers the nonconstant horizontal edge. -/
example : selectedTest ≫ simplexTranspose p selected ≫ q = 𝟙 I ∧
    selectedTest ≫ simplexTranspose p selected ≫ (Limits.prod.snd : I ⨯ I ⟶ I) =
      SSet.const x ∧ IsCocartesianEdge (postcompose p q) selected := by
  have ht : selectedTest ≫ simplexTranspose p selected = liftEdge := by
    rw [selectedTranspose, ← Category.assoc, selectedTest, pullback.lift_fst, Category.id_comp]
  refine ⟨?_, ?_, (isCocartesianEdge_iff_isSpecialEdge (isCartesianFibration_of_isIso p) hq
    selected).2 selectedIsSpecial⟩
  · rw [← Category.assoc, ht, liftEdge, Limits.prod.lift_fst]
  · rw [← Category.assoc, ht, liftEdge, Limits.prod.lift_snd]

end
end Examples.CocartesianSliceExponentials
