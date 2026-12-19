import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianRightMappingSquare

/-! The nonidentity edge of the nerve of the two-element chain gives a right
mapping-space test over both the identity and the map to a point. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CartesianRightMappingSquareExamples

noncomputable section

private abbrev interval : SSet.{u} := nerve (ULift.{u} (Fin 2))

private def forwardEdge :=
  nerve.edgeMk (homOfLE (show (ULift.up 0 : ULift.{u} (Fin 2)) ≤ ULift.up 1 by decide))

private abbrev forward : (Δ[1] : SSet.{u}) ⟶ interval := yonedaEquiv.symm forwardEdge.edge

private abbrev source : (Δ[0] : SSet.{u}) ⟶ interval :=
  stdSimplex.δ (1 : Fin 2) ≫ forward

private abbrev collapse : interval.{u} ⟶ (Δ[0] : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.from interval

local instance : (Δ[0] : SSet.{u}).Quasicategory :=
  (SSet.quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨SSet.innerFibrations.id_mem _⟩

local instance : SSet.InnerFibration collapse.{u} :=
  (SSet.quasicategory_iff_of_isTerminal collapse stdSimplex.isTerminalObj₀).1 inferInstance

-- Over the identity the nonidentity edge is Cartesian. The sections at its
-- actual source give a homotopy-Cartesian right mapping-space square.
example : ∃ s : CompatibleEdgeConeSections (𝟙 interval.{u}) forward source,
    IsHomotopyCartesian s.upperPostcomp
      (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) (𝟙 interval) forward source)
      (cartesianEdgeFiberSquareRight (𝟙 interval) forward source) s.lowerPostcomp := by
  let : SSet.InnerFibration (𝟙 interval.{u}) := ⟨SSet.innerFibrations.id_mem _⟩
  obtain ⟨s⟩ := nonempty_compatibleEdgeConeSections (𝟙 interval) forward source
  exact ⟨s, (isPCartesianEdge_iff_isHomotopyCartesian_rightMappingSquare _ _).1
    (isCartesianEdge_of_isIso _ _) source s⟩

-- Over the point the same edge cannot be Cartesian. There is no reverse
-- arrow in the two-element chain, so some right mapping-space test fails.
example : ∃ (x : (Δ[0] : SSet.{u}) ⟶ interval) (s : CompatibleEdgeConeSections collapse forward x),
    ¬ IsHomotopyCartesian s.upperPostcomp
      (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) collapse forward x)
      (cartesianEdgeFiberSquareRight collapse forward x) s.lowerPostcomp := by
  have hNot : ¬ IsPCartesianEdge collapse.{u} forward := by
    intro h
    have hi := (isCartesianEdge_iff_isIso_homMk_of_isTerminal collapse
      stdSimplex.isTerminalObj₀ forwardEdge).1 h
    obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct forwardEdge).1 hi
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (ULift.up_le.mp (leOfHom (nerve.homEquiv i.inv)))
  by_contra! h
  exact hNot ((isPCartesianEdge_iff_isHomotopyCartesian_rightMappingSquare _ _).2 h)

end

end CartesianRightMappingSquareExamples
