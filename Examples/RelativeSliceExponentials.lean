module

import HigherToposTheory.Chapter3.RelativeSliceExponentials
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# A relative exponential over the walking arrow

The family selects the horizontal edge of the square over the walking arrow.
Its transpose retains the base projection of both pullbacks and has a constant
fiber coordinate.
-/

open CategoryTheory Limits SSet
open CategoryTheory.MonoidalCategory
open HigherToposTheory HigherToposTheory.RelativeSliceExponentials
open scoped Simplicial

namespace Examples.RelativeSliceExponentials

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

private abbrev I := (Δ[1] : SSet.{0})
private abbrev p : I ⟶ I := 𝟙 I
private abbrev q : I ⨯ I ⟶ I := prod.fst
private abbrev zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem projectionPullback :
    IsPullback (prod.snd : I ⨯ I ⟶ I) q (terminal.from I) (terminal.from I) :=
  (IsPullback.of_hasBinaryProduct' I I).flip

private theorem hq : IsCocartesianFibration q :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback projectionPullback
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

private def family : Over.mk p ⊗ Over.mk p ⟶ Over.mk q :=
  Over.homMk (prod.lift (pullback.snd p p) (SSet.const zero)) (by
    change prod.lift (pullback.snd p p) (SSet.const zero) ≫ prod.fst =
      pullback.fst p p ≫ p
    rw [prod.lift_fst]
    simpa only [p, Category.comp_id] using (pullback.condition (f := p) (g := p)).symm)

private def horizontal : Over.mk p ⟶ exponential p q :=
  (transposeEquiv p q p).symm family

@[reassoc]
private theorem horizontal_fst {K : SSet.{0}} (a : K ⟶ pullback p p) :
    a ≫ pullbackTranspose horizontal ≫ pullback.fst q p =
      prod.lift (a ≫ pullback.snd p p) (SSet.const zero) := by
  rw [pullbackTranspose_fst, horizontal, Equiv.apply_symm_apply]
  change a ≫ prod.lift (pullback.snd p p) (SSet.const zero) = _
  rw [prod.comp_lift, SSet.comp_const]

private def diagonal : I ⟶ pullback p p := pullback.lift (𝟙 I) (𝟙 I) rfl

/-- Evaluation on the whole walking arrow has identity base projection and
constant fiber projection, and the selected relative edge is coCartesian. -/
example :
    diagonal ≫ pullbackTranspose horizontal ≫ pullback.snd q p = 𝟙 I ∧
    diagonal ≫ pullbackTranspose horizontal ≫ pullback.fst q p ≫
      (prod.snd : I ⨯ I ⟶ I) = SSet.const zero ∧
    IsCocartesianEdge (exponential p q).hom horizontal.left := by
  refine ⟨by simp [diagonal], ?_, ?_⟩
  · rw [horizontal_fst_assoc, prod.lift_snd]
  · apply (isCocartesianEdge_exponential_iff (isCartesianFibration_of_isIso p) hq horizontal).2
    intro a _
    apply (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq
      (IsPullback.of_hasPullback q p) _).2
    rw [Category.assoc, horizontal_fst]
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback projectionPullback
    rw [prod.lift_snd]
    let : (⊤_ SSet.{0}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    let : InnerFibration (terminal.from I) := (quasicategory_iff_innerFibration I).1 inferInstance
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const (terminal.from I) zero

end

end Examples.RelativeSliceExponentials
