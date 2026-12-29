import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import HigherToposTheory.Chapter5.TopologicalNerveCommonTarget
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
A topological category with two objects in universe 1 and one-point hom spaces
in universe 0. Its topological nerve is isomorphic to the ordinary codiscrete
nerve. The example checks distinct endpoints, the resulting actual mapping-space
point, and common targets for a pair and for the empty family.
-/

open CategoryTheory Limits EnrichedCategory Opposite HigherToposTheory
open scoped Simplicial

namespace TopologicalNerveCommonTargetTests

noncomputable section

private abbrev Objects := ULift.{1} (Fin 2)

private def T : TopologicalCategory.{0, 1} where
  Obj := Objects
  enrichment :=
    { Hom := fun _ _ ↦ cgPoint
      id := fun _ ↦ cgPointIsTerminal.from _
      comp := fun _ _ _ ↦ cgPointIsTerminal.from _
      id_comp := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ cgPointIsTerminal.hom_ext _ _ }

private abbrev SingT := ForgetEnrichment SSet.{0} (singularEnrichment T)

private def singPointIsTerminal : IsTerminal (cgSingular.obj cgPoint.{0}) :=
  cgPointIsTerminal.isTerminalObj cgSingular

private def simplexEquiv (n : SimplexCategoryᵒᵖ) :
    (topologicalNerve T).obj n ≃ (Fin (n.unop.len + 1) → Objects) where
  toFun s i :=
    (show EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (n.unop.len + 1))))
      SingT from s).obj ⟨ULift.up i⟩
  invFun a := show
      EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (n.unop.len + 1)))) SingT from
    { obj := fun i ↦ a i.as.down
      map := fun _ _ ↦ singPointIsTerminal.from _
      map_id := fun _ ↦ singPointIsTerminal.hom_ext _ _
      map_comp := fun _ _ _ ↦ singPointIsTerminal.hom_ext _ _ }
  left_inv s := by
    change _ = (show EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin (n.unop.len + 1)))) SingT from s)
    exact EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun _ _ ↦ singPointIsTerminal.hom_ext _ _)
  right_inv _ := rfl

private def topologicalNerveIso : topologicalNerve T ≅ nerve (Codiscrete Objects) :=
  NatIso.ofComponents (fun n ↦ ((simplexEquiv n).trans Codiscrete.equivFun.symm).toIso) (by
    intro n m f
    ext s
    rfl)

private theorem filtered : HigherToposTheory.IsFiltered (topologicalNerve T) := by
  let := topologicalNerve_quasicategory T
  let X := topologicalNerve T
  let Y := nerve (Codiscrete Objects)
  let i := simplicialRightConeDiagram.app X
  have sq : CommSq topologicalNerveIso.hom i (terminal.from Y)
      (terminal.from (simplicialRightCone X)) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty i (terminal.from Y) :=
    SSet.rlp_terminal_from_nerveCodiscrete Objects _
      (LeanFormalizations.Quasicategories.mono_rightConeInclusion X)
  exact isKappaFiltered_of_retraction Cardinal.isRegular_aleph0
    (sq.lift ≫ topologicalNerveIso.inv) (by
      rw [← Category.assoc, sq.fac_left, Iso.hom_inv_id]
      rfl)

private def edge : (topologicalNerve T) _⦋1⦌ := (simplexEquiv (op ⦋1⦌)).symm ULift.up

private abbrev directedEdge := SSet.Edge.mk' (X := topologicalNerve T) edge

private theorem sourceLabel :
    topologicalNerveVertexObject ((topologicalNerve T).δ 1 edge) = (ULift.up (0 : Fin 2) : Objects) :=
  rfl

private theorem targetLabel :
    topologicalNerveVertexObject ((topologicalNerve T).δ 0 edge) = (ULift.up (1 : Fin 2) : Objects) :=
  rfl

example : edge ∈ (topologicalNerve T).nonDegenerate 1 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
  simp only [Set.mem_iUnion, Set.mem_range]
  rintro ⟨i, s, hs⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  have hs₀ := (topologicalNerve T).δ_comp_σ_succ_apply (0 : Fin 1) s
  have hs₁ := (topologicalNerve T).δ_comp_σ_self_apply (0 : Fin 1) s
  rw [hs] at hs₀ hs₁
  have h := congrArg topologicalNerveVertexObject (hs₀.trans hs₁.symm)
  change topologicalNerveVertexObject ((topologicalNerve T).δ 1 edge) =
    topologicalNerveVertexObject ((topologicalNerve T).δ 0 edge) at h
  rw [sourceLabel, targetLabel] at h
  exact (by decide : (ULift.up (0 : Fin 2) : Objects) ≠ ULift.up 1) h

example : (sourceLabel ▸ targetLabel ▸ topologicalNerveEdgePoint directedEdge :
    TopologicalCategory.homSpace (C := T) (ULift.up 0) (ULift.up 1)) = PUnit.unit :=
  Subsingleton.elim (α := PUnit.{1}) _ _

example : ∃ z : T, Nonempty (∀ i : Fin 2, TopologicalCategory.homSpace (ULift.up i) z) :=
  exists_topologicalCommonTarget_of_isFiltered filtered 2 ULift.up

example : Nonempty T := by
  obtain ⟨z, _⟩ := exists_topologicalCommonTarget_of_isFiltered filtered 0 Fin.elim0
  exact ⟨z⟩

end

end TopologicalNerveCommonTargetTests
