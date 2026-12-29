module

import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SingularWeakEquivalences

/-! Interval reflection is an actual continuous map between realizations.
A path between the endpoint maps out of the realized point also tests the
ordinary simplicial cylinder comparison. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial Topology unitInterval

namespace RealizedWhiteheadExamples

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]
private abbrev point : SSet.{0} := Δ[0]

private def intervalChart : |interval| ≃ₜ I :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

private abbrev reflection : |interval| ⟶ |interval| :=
  (TopCat.isoOfHomeo (intervalChart.trans (unitInterval.symmHomeomorph.trans intervalChart.symm))).hom

private def reflectionEquiv : ContinuousMap.HomotopyEquiv |interval| |interval| :=
  realizedWhitehead reflection (isWeakHomotopyEquivalence_of_isIso reflection)

example :
    (reflectionEquiv.invFun.comp reflection.hom).Homotopic (ContinuousMap.id |interval|) ∧
      (reflection.hom.comp reflectionEquiv.invFun).Homotopic (ContinuousMap.id |interval|) := by
  have h : reflectionEquiv.toFun = reflection.hom :=
    realizedWhitehead_toFun reflection (isWeakHomotopyEquivalence_of_isIso reflection)
  exact ⟨h ▸ reflectionEquiv.left_inv, h ▸ reflectionEquiv.right_inv⟩

private def zeroMap : |point| ⟶ TopCat.of I := TopCat.ofHom (ContinuousMap.const _ 0)
private def oneMap : |point| ⟶ TopCat.of I := TopCat.ofHom (ContinuousMap.const _ 1)

private def pathBetween : zeroMap.hom.Homotopy oneMap.hom :=
  ⟨ContinuousMap.fst, fun _ ↦ rfl, fun _ ↦ rfl⟩

example :
    let H := singularAdjointHomotopy pathBetween
    SSet.ι₀ ≫ H.h = (sSetTopAdj.homEquiv _ _) zeroMap ∧
      SSet.ι₁ ≫ H.h = (sSetTopAdj.homEquiv _ _) oneMap :=
  ⟨(singularAdjointHomotopy pathBetween).h₀, (singularAdjointHomotopy pathBetween).h₁⟩

example :
    (realizedSingularCounitHomotopyEquiv interval).toFun = (sSetTopAdj.counit.app |interval|).hom :=
  realizedSingularCounitHomotopyEquiv_toFun interval

end
end RealizedWhiteheadExamples
