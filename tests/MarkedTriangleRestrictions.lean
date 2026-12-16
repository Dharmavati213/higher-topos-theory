import HigherToposTheory.Chapter3.MarkedTriangleRestrictions

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.MarkedSSet

noncomputable section

universe u

variable {S : SSet.{u}} (g : Δ[2] ⟶ S) (Y : MarkedSSetOver S) (K : SSet.{u})
  (family : K ⟶ (flatMapOver (MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 1) g) Y : SSet.{u}))

-- These equations test restriction of the entire parameter family.
example :
    (flatMapOverEquiv K _ Y (family ≫ flatMapOverPrecomp (markedTriangleInnerHornOver g) Y)).1 =
      flat.obj K ◁ markedTriangleInnerHornInclusion ≫ (flatMapOverEquiv K _ Y family).1 :=
  flatMapOverEquiv_comp_precomp (markedTriangleInnerHornOver g) Y family

example :
    (flatMapOverEquiv K _ Y (family ≫ flatMapOverPrecomp (markedTriangleLongEdgeOver g) Y)).1 =
      flat.obj K ◁ markedTriangleLongEdgeInclusion ≫ (flatMapOverEquiv K _ Y family).1 :=
  flatMapOverEquiv_comp_precomp (markedTriangleLongEdgeOver g) Y family

private abbrev I : SSet.{0} := Δ[1]

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private abbrev p : I ⨯ I ⟶ I := Limits.prod.fst

private theorem productSquare :
    IsPullback (Limits.prod.snd : I ⨯ I ⟶ I) p (terminal.from I) (terminal.from I) :=
  (IsPullback.of_hasBinaryProduct' I I).flip

private theorem terminalCartesian : IsCartesianFibration (terminal.from I) := by
  let : InnerFibration (terminal.from I) := (quasicategory_iff_innerFibration I).1 inferInstance
  let : Quasicategory (⊤_ SSet.{0}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    terminalIsTerminal.hom_ext _ _, ?_⟩⟩
  · rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · exact isPCartesianEdge_const (terminal.from I) _

private theorem projectionCartesian : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback productSquare terminalCartesian

-- The base triangle has vertices (0,0,1), and the fiber coordinate has vertices (0,1,1).
private abbrev baseTriangle : (Δ[2] : SSet.{0}) ⟶ I := stdSimplex.σ 0

private def exampleTriangle : (Δ[2] : SSet.{0}) ⟶ I ⨯ I :=
  Limits.prod.lift baseTriangle (stdSimplex.σ 1)

private theorem lastFaceSecond :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{0}) ⟶ I) := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (stdSimplex.map _ ≫ stdSimplex.map _) = _
  rw [← stdSimplex.map_comp, SSet.yonedaEquiv_map]
  exact stdSimplex.ext _ _ (by intro i; fin_cases i <;> rfl)

private def markedExampleTriangle : stdSimplexFinalEdgeMarked.{0} 1 ⟶ natural p projectionCartesian :=
  ofEdgesLift _ _ exampleTriangle (by
    rintro _ rfl
    change IsCartesianEdge p (finalEdge 1 ≫ exampleTriangle)
    apply isCartesianEdge_of_isPullback productSquare
    have h : finalEdge.{0} 1 = stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map _ = stdSimplex.map _
      congr 1
      decide
    rw [h, Category.assoc, exampleTriangle, Limits.prod.lift_snd, lastFaceSecond]
    exact terminalCartesian.isCartesianEdge_const _)

private def exampleTriangleOver :
    MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 1) baseTriangle ⟶
      MarkedSSetOver.mk (natural p projectionCartesian) p :=
  Over.homMk markedExampleTriangle (hom_ext (Limits.prod.lift_fst _ _))

-- Restricting the marked triangle to its long edge retains the walking arrow in the fiber.
example :
    ((markedTriangleLongEdgeOver baseTriangle ≫ exampleTriangleOver).left).hom ≫
      (Limits.prod.snd : I ⨯ I ⟶ I) = 𝟙 I := by
  change (stdSimplex.δ (1 : Fin 3) ≫ exampleTriangle) ≫ Limits.prod.snd = _
  rw [Category.assoc, exampleTriangle, Limits.prod.lift_snd]
  change stdSimplex.map _ ≫ stdSimplex.map _ = 𝟙 _
  rw [← stdSimplex.map_comp, ← stdSimplex.map_id]
  congr 1
  decide

-- Keep the named restriction results available to downstream callers.
example : List Lean.Name :=
  [``markedAnodyne_markedTriangleInnerHornInclusion, ``markedAnodyne_markedTriangleLongEdgeInclusion,
    ``trivialKanFibrations_markedTriangleInnerHornRestriction,
    ``trivialKanFibrations_markedTriangleLongEdgeRestriction]

end

end HigherToposTheory.MarkedSSet
