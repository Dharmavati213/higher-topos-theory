module

import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! A projection onto the walking isomorphism lifts its forward edge from either chosen
vertex in the walking-arrow factor. The projection is not a monomorphism.

The projection witness is adapted from [the Shared example](https://github.com/higher-category-formalization/lean-formalizations/blob/a12f0e914e482be8ea74399f5ca5cc02ed7850eb/LeanFormalizations/Quasicategories/IsofibrationCategoricalFibration.lean#L147)
under Apache-2.0, reproduced in `LICENSES/lean-formalizations-Apache-2.0.txt`.
-/

open CategoryTheory Limits SSet
open HigherToposTheory (isIso_homMk_iff_nonempty_invStruct
  lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges)
open scoped Simplicial

noncomputable section

private abbrev I := coherentIso.{0}

private abbrev A := nerve (Fin 2)

private abbrev P : I ⨯ A ⟶ I := prod.fst

private abbrev sourcePoint (k : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I ⨯ A :=
  prod.lift coherentIso.sourceInclusion (SSet.yonedaEquiv.symm (nerveEquiv.symm k))

private abbrev forward : (Δ[1] : SSet.{0}) ⟶ I :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

example :
    ¬ Mono P ∧
      ∀ k : Fin 2, ∃ l : (Δ[1] : SSet.{0}) ⟶ I ⨯ A,
        stdSimplex.δ (1 : Fin 2) ≫ l = sourcePoint k ∧ l ≫ P = forward ∧
          IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv l))) := by
  let : Quasicategory I := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hIsofib : quasicategoryIsofibrations P :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' I A).flip
      (quasicategoryIsofibrations_terminal_from A)
  have hCat := categoricalFibrations_of_quasicategoryIsofibrations hIsofib
  have hBook {X Y : SSet.{0}} (i : X ⟶ Y) [Mono i]
      (hi : HigherToposTheory.SimplicialMap.IsCategoricalEquivalence i) :
      HasLiftingProperty i P :=
    hCat i ⟨inferInstance, hi.categoricalEquivalences⟩
  have hProjection (k : Fin 2) : sourcePoint k ≫ P = coherentIso.sourceInclusion :=
    prod.lift_fst _ _
  refine ⟨?_, fun k ↦ ?_⟩
  · intro hMono
    have h : sourcePoint 0 = sourcePoint 1 :=
      (cancel_mono P).1 ((hProjection 0).trans (hProjection 1).symm)
    have hSecond (j : Fin 2) : sourcePoint j ≫ (prod.snd : I ⨯ A ⟶ A) =
        SSet.yonedaEquiv.symm (nerveEquiv.symm j) := prod.lift_snd _ _
    have h' := congrArg (· ≫ (prod.snd : I ⨯ A ⟶ A)) h
    rw [hSecond, hSecond] at h'
    exact (show (0 : Fin 2) ≠ 1 by decide)
      (nerveEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h'))
  · have hSource : stdSimplex.δ (1 : Fin 2) ≫ forward = coherentIso.sourceInclusion := by
      dsimp only [forward]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
        coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_symm_zero]
    have hEdge : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv forward))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2
        ⟨coherentIso.invStructHom.ofEq (Equiv.apply_symm_apply _ _).symm⟩
    exact ((lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges P).1 hBook).2
      (sourcePoint k) forward ((hProjection k).trans hSource.symm) hEdge
