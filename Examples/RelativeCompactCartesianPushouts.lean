module

import HigherToposTheory.Chapter6.RelativeCompactCartesianPushouts
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanCompactClosure
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.RelativeCompactCartesianPushout
open scoped Simplicial

universe v

noncomputable section

private abbrev walkingArrow : SSet.{1} := Δ[1]
private abbrev fixturePoint : SSet.{1} := Δ[0]
private abbrev finiteChain : SSet.{1} := nerve (ULift.{1} (Fin 2))

local notation "I" => walkingArrow
local notation "P" => fixturePoint
local notation "C" => finiteChain

private def originalEdge : I ⟶ C := (stdSimplex.isoNerve.{1} 1).hom

private def originalBottom : I ⊗ I ⟶ C := fst I I ≫ originalEdge

private theorem originalBottom_corner (i j : Fin 2) :
    squareCorner originalBottom i j = (ULift.up i : ULift.{1} (Fin 2)) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem originalBottom_pushout : HigherToposTheory.IsPushoutSquare originalBottom := by
  rw [isPushoutSquare_nerve_iff, originalBottom_corner, originalBottom_corner, originalBottom_corner]
  exact (show IsLUB ({(ULift.up 1 : ULift.{1} (Fin 2)), ULift.up 0} : Set _) (ULift.up 1) by
    simpa using (isLUB_pair (a := (ULift.up 1 : ULift.{1} (Fin 2))) (b := ULift.up 0)))

set_option backward.isDefEq.respectTransparency false in
/-- A moving actual Cartesian pushout transformation. Its fourth component is
the original nonidentity arrow of the ordered two-object model. -/
private theorem exists_moving_cartesianPushout
    (hX : PresheafAmbient.AdmitsSmallColimits.{0} C)
    (hU : HasUniversalColimitsOfShape SpanShape.{1} C) :
    ∃ α : I ⊗ I ⟶ (ihom I).obj C,
      IsCartesianTransformation α ∧ HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 0) ∧
      α ≫ arrowEndpoint C 1 = originalBottom ∧
      cartesianPushoutComponent α 1 1 = originalEdge ∧
      α.app (op ⦋0⦌) (cartesianPushoutVertex 0 0) ≠ α.app (op ⦋0⦌) (cartesianPushoutVertex 1 1) := by
  let S := SpanShape.{1}
  let e := horn20RightConeIsoSquare.{1}
  let f : P ⟶ (ihom I).obj C := SSet.const ((arrowVertexEquiv C).symm originalEdge)
  have hf : f ≫ arrowEndpoint C 1 = HigherToposTheory.simplicialJoinInr S P ≫ e.hom ≫ originalBottom := by
    rw [arrowEndpoint_of_point, ← Category.assoc (HigherToposTheory.simplicialJoinInr S P), squarePoint_apex]
    dsimp only [f, originalBottom]
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, ← Category.assoc]
    change edgeEndpointPoint originalEdge 1 = (lift (SSet.const (iv 1)) (SSet.const (iv 1)) ≫ fst I I) ≫ originalEdge
    rw [lift_fst]
    rfl
  let : FunctorToTypes.Small.{0} S := small_spanShape
  have hColim (g : S ⟶ C) : ∃ c, IsInfinityColimit g c := by
    obtain ⟨c, hb, hc⟩ := hX g
    exact ⟨(simplicialUndercategoryVertexEquiv g).symm ⟨c, hb⟩, by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hc⟩
  obtain ⟨β, hβ, hβTarget, hβTip, hβPushout⟩ :=
    exists_isCartesianTransformation_isColimitDiagram hU hColim
      (show IsColimitDiagram (e.hom ≫ originalBottom) from originalBottom_pushout) f hf
  let α := e.inv ≫ β
  have hTarget : α ≫ arrowEndpoint C 1 = originalBottom := by
    rw [show α = e.inv ≫ β from rfl, Category.assoc, hβTarget, Iso.inv_hom_id_assoc]
  have hFourth : cartesianPushoutComponent α 1 1 = originalEdge := by
    have he : (SSet.const (cartesianPushoutVertex.{1} 1 1) : P ⟶ I ⊗ I) = squarePoint 1 1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    have ht : (SSet.const (cartesianPushoutVertex.{1} 1 1) : P ⟶ I ⊗ I) ≫ α = f := by
      rw [he, ← squarePoint_apex]
      dsimp only [α]
      change (HigherToposTheory.simplicialJoinInr S P ≫ e.hom) ≫ e.inv ≫ β = f
      rw [Category.assoc, Iso.hom_inv_id_assoc, hβTip]
    have h := congrArg SSet.yonedaEquiv ht
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    change arrowVertexEquiv C (α.app (op ⦋0⦌) (cartesianPushoutVertex 1 1)) = _
    rw [h, Equiv.apply_symm_apply]
  refine ⟨α, fun g ↦ ?_, ?_, hTarget, hFourth, ?_⟩
  · change IsLimitDiagram (arrowCoherentSquare (g ≫ e.inv ≫ β))
    rw [← Category.assoc]
    exact hβ (g ≫ e.inv)
  · change IsColimitDiagram (e.hom ≫ (e.inv ≫ β) ≫ arrowEndpoint C 0)
    rw [← Category.assoc, Iso.hom_inv_id_assoc]
    exact hβPushout
  · intro he
    have hh := congrArg (fun z ↦ (arrowEndpoint C 1).app (op ⦋0⦌) z) he
    change (α ≫ arrowEndpoint C 1).app (op ⦋0⦌) (cartesianPushoutVertex 0 0) =
      (α ≫ arrowEndpoint C 1).app (op ⦋0⦌) (cartesianPushoutVertex 1 1) at hh
    rw [hTarget] at hh
    have H₀ : squareCorner originalBottom 0 0 = squareCorner originalBottom 1 1 := congrArg nerveEquiv hh
    have H : (ULift.up 0 : ULift.{1} (Fin 2)) = ULift.up 1 := by
      simpa only [originalBottom_corner] using H₀
    exact (by decide : (ULift.up 0 : ULift.{1} (Fin 2)) ≠ ULift.up 1) H

set_option backward.isDefEq.respectTransparency false in
/-- The public theorem applies to the actual moving square, with its
displayed fourth edge and the original pullback tests. -/
theorem moving_cartesianPushout_fourth
    {κ τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hPres : IsPresentableQuasicategory.{0, 1} C)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{0,v,1} C κ)
    (hU : HasSmallUniversalColimits.{1,0} C)
    (hAll : ∀ x : C _⦋0⦌, IsKappaCompactObject.{1,v,0} τ x) :
    IsRelativelyKappaCompact.{1,v,0} τ originalEdge := by
  let : FunctorToTypes.Small.{0} SpanShape.{1} := small_spanShape
  obtain ⟨α, hα, hTop, hBottom, hFourth, hMoves⟩ :=
    exists_moving_cartesianPushout hPres.2 (hU SpanShape.{1})
  have hBot : HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 1) := hBottom.symm ▸ originalBottom_pushout
  have hCompactPull : CompactPullbackClosed.{1,v,0} C τ := fun σ _ _ _ _ ↦ hAll (corner σ 0 0)
  have hRel (i j : Fin 2) : IsRelativelyKappaCompact.{1,v,0} τ (cartesianPushoutComponent α i j) :=
    relativelyCompact_of_compact_endpoints hCompactPull _ (hAll _) (hAll _)
  rw [← hFourth]
  exact isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares hκ hτ hκτ hPres hAcc hU
    (fun _ _ _ _ _ ↦ hAll _) α hα ⟨hTop, hBot⟩ (hRel 0 0) (hRel 1 0) (hRel 0 1)
