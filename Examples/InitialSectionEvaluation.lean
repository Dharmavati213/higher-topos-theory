module

import HigherToposTheory.Chapter2.InitialSectionEvaluation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev A := (Δ[1] : SSet.{0})
private abbrev X := A ⊗ coherentIso.{0}
private abbrev p : X ⟶ A := fst A coherentIso.{0}
private abbrev Sections := sectionSpace p (𝟙 A)
private abbrev s : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev v : (Δ[0] : SSet.{0}) ⟶ A := SSet.const s

private theorem pCartesian : IsCartesianFibration p := by
  let : coherentIso.{0}.KanComplex :=
    (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
  exact isCartesianFibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct A coherentIso.{0})
      stdSimplex.isTerminalObj₀).flip
    (HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint _)

private def point (x : coherentIso.{0} _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ Sections :=
  (sectionSpaceHomEquiv p (𝟙 A) Δ[0]).symm
    ⟨lift (fst A Δ[0]) (SSet.const x), by simp [p]⟩

private theorem initial (q : Sections _⦋0⦌) : IsInitial Sections q := by
  apply isInitial_iff_boundary.mpr
  intro n f _
  let i := A ◁ (SSet.boundary (n + 1)).ι
  let g := (sectionSpaceHomEquiv p (𝟙 A) _ f).val
  let sq : CommSq g i p (fst A (Δ[n + 1] : SSet.{0})) := ⟨by
    rw [(sectionSpaceHomEquiv p (𝟙 A) _ f).property, Category.comp_id]
    exact (CartesianMonoidalCategory.whiskerLeft_fst _ _).symm⟩
  let : Mono i := inferInstanceAs (Mono ((tensorLeft A).map (SSet.boundary (n + 1)).ι))
  let := coherentIso.rlp_cylinder_fst A i inferInstance
  let b := (sectionSpaceHomEquiv p (𝟙 A) _).symm ⟨sq.lift, sq.fac_right.trans (Category.comp_id _).symm⟩
  refine ⟨b, (sectionSpaceHomEquiv p (𝟙 A) _).injective ?_⟩
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [b]
  rw [Equiv.apply_symm_apply]
  exact sq.fac_left

private abbrev evaluated (x : coherentIso.{0} _⦋0⦌) :=
  (strictFiberSectionEvaluation p s).app (op ⦋0⦌) (SSet.yonedaEquiv (point x))

private theorem evaluated_second (x : coherentIso.{0} _⦋0⦌) :
    (snd A coherentIso.{0}).app (op ⦋0⦌) ((pullback.fst p v).app (op ⦋0⦌) (evaluated x)) = x := by
  have he : point x ≫ strictFiberSectionEvaluation p s ≫ pullback.fst p v ≫
      snd A coherentIso.{0} = SSet.const x := by
    rw [comp_strictFiberSectionEvaluation_fst_assoc]
    dsimp only [point]
    rw [Equiv.apply_symm_apply]
    simp only [CartesianMonoidalCategory.lift_snd, SSet.comp_const]
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, NatTrans.comp_app,
    ConcreteCategory.comp_apply, evaluated] using congrArg SSet.yonedaEquiv he

private theorem initial_in_fiber (x : (pullback p v) _⦋0⦌) :
    IsInitial (pullback p v) x := by
  apply isInitial_iff_boundary.mpr
  intro n f _
  let i := (SSet.boundary (n + 1)).ι
  let g := stdSimplex.isTerminalObj₀.from (Δ[n + 1] : SSet.{0})
  let sq : CommSq f i (pullback.snd p v) g := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have liftFiber : (monomorphisms SSet.{0}).rlp (pullback.snd p v) :=
    (monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasPullback p v)
      (coherentIso.rlp_cylinder_fst A)
  let := liftFiber i inferInstance
  exact ⟨sq.lift, sq.fac_left⟩

-- The other pullback projection remembers the specified point.
example : point coherentIso.x₁ ≫ strictFiberSectionEvaluation p s ≫ pullback.snd p v =
    𝟙 (Δ[0] : SSet.{0}) := by
  rw [strictFiberSectionEvaluation_snd]
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

-- The coherent walking isomorphism gives distinct initial sections and distinct
-- evaluations over the target vertex of the nonconstant walking-arrow base.
example :
    evaluated coherentIso.x₀ ≠ evaluated coherentIso.x₁ ∧
      IsInitial (pullback p v) (evaluated coherentIso.x₁) := by
  refine ⟨?_, (isInitial_strictFiberSectionEvaluation_iff pCartesian s (initial _) (initial _)).1
    (initial_in_fiber (evaluated coherentIso.x₀))⟩
  intro h
  have hx : coherentIso.x₀.{0} = coherentIso.x₁ :=
    (evaluated_second _).symm.trans ((congrArg (fun z ↦
      (snd A coherentIso.{0}).app (op ⦋0⦌) ((pullback.fst p v).app (op ⦋0⦌) z)) h).trans
      (evaluated_second _))
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) hx)
