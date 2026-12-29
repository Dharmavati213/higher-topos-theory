module

import HigherToposTheory.Chapter5.TopologicalNerveSmallLastHorns
import LeanFormalizations.Quasicategories.FinalObjects

open CategoryTheory EnrichedCategory HigherToposTheory TopologicalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace TopologicalNerveSmallLastHornsExamples

noncomputable section

-- The spaces of arrows live in universe 1, while the three objects are small.
private def T : TopologicalCategory.{1, 0} where
  Obj := Fin 3
  enrichment :=
    { Hom := fun _ _ ↦ cgPoint
      id := fun _ ↦ cgPointIsTerminal.from _
      comp := fun _ _ _ ↦ cgPointIsTerminal.from _
      id_comp := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ cgPointIsTerminal.hom_ext _ _ }

private def x : T := (0 : Fin 3)
private def y : T := (1 : Fin 3)
private def z : T := (2 : Fin 3)

private def p : (x ⟶[CompactlyGeneratedWeakHausdorff.{1}] z).obj := PUnit.unit
private def q : (y ⟶[CompactlyGeneratedWeakHausdorff.{1}] z).obj := PUnit.unit

private def b : (∂Δ[1] : SSet.{1}) ⟶ topologicalNerve T :=
  boundaryOneOfVertices (yonedaEquiv ((nerveVertexEquiv T).symm x))
    (yonedaEquiv ((nerveVertexEquiv T).symm y))

private theorem b_left :
    boundary.ι (1 : Fin 2) ≫ b = (nerveVertexEquiv T).symm x := by
  rw [b, boundaryOneOfVertices_face]
  rfl

private theorem b_right :
    boundary.ι (0 : Fin 2) ≫ b = (nerveVertexEquiv T).symm y := by
  rw [b, boundaryOneOfVertices_face]
  rfl

-- The two labels survive the actual inclusion. Each outer edge still has
-- the specified third object as its target.
example :
    let g := lastHornTwo p q
    boundaryToLastHorn 1 ≫ g = b ∧
      nerveVertexEquiv T (boundary.ι (1 : Fin 2) ≫ boundaryToLastHorn 1 ≫ g) = x ∧
      nerveVertexEquiv T (boundary.ι (0 : Fin 2) ≫ boundaryToLastHorn 1 ≫ g) = y ∧
      nerveVertexEquiv T (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ g) = z ∧
      nerveVertexEquiv T (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₁₂ ≫ g) = z ∧ x ≠ y := by
  intro g
  have hg : boundaryToLastHorn 1 ≫ g = b := lastHornTwo_restrict p q b b_left b_right
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg, b_left, Equiv.apply_symm_apply]
  · rw [hg, b_right, Equiv.apply_symm_apply]
  · rw [show horn₂₂.ι₀₂ ≫ g = nerveEdge x z p from lastHornTwo_left p q,
      nerveEdge_target, Equiv.apply_symm_apply]
  · rw [show horn₂₂.ι₁₂ ≫ g = nerveEdge y z q from lastHornTwo_right p q,
      nerveEdge_target, Equiv.apply_symm_apply]
  · change (0 : Fin 3) ≠ 1
    decide

example :
    ∃ g : (Λ[2, Fin.last 2] : SSet.{1}) ⟶ topologicalNerve T,
      boundaryToLastHorn 1 ≫ g = b :=
  extend_boundaryToLastHorn_one (fun _ _ ↦ ⟨z, ⟨PUnit.unit⟩, ⟨PUnit.unit⟩⟩) b

private def emptyBoundary : (∂Δ[0] : SSet.{1}) ⟶ topologicalNerve T :=
  (show Limits.IsInitial (∂Δ[0] : SSet.{1}) by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot).to _

example :
    ∃ g : (Λ[1, Fin.last 1] : SSet.{1}) ⟶ topologicalNerve T,
      boundaryToLastHorn 0 ≫ g = emptyBoundary :=
  extend_boundaryToLastHorn_zero ⟨z⟩ emptyBoundary

end

end TopologicalNerveSmallLastHornsExamples
