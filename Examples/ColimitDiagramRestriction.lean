import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import Examples.InfinityColimits

/-! The full simplicial subcategory contains the colimit cocone on the diagram
of the two distinct propositions `False` and `True`. Restriction recovers the
actual diagram, and apex evaluation recovers its coproduct. -/

open CategoryTheory Opposite SSet HigherToposTheory InfinityColimitsTests
open scoped Simplicial

namespace ColimitDiagramRestrictionTests

noncomputable section

private abbrev diagram : Two ⟶ nerve Prop := pairDiagram False True

private abbrev cone := disjunctionCocone False True

private abbrev extension : simplicialJoin Two (Δ[0] : SSet.{0}) ⟶ nerve Prop :=
  (simplicialUndercategoryVertexEquiv diagram cone).val

private def colimitVertex : (colimitDiagrams Two (nerve Prop) : SSet.{0}) _⦋0⦌ := by
  refine ⟨(functorSimplicialSetVertexEquiv _ _).symm extension,
    (mem_colimitDiagrams_vertex _).mpr ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (isInfinityColimit_iff_isColimitDiagram diagram cone).mp
    (isInfinityColimit_disjunctionCocone False True)

private theorem restriction_colimitVertex :
    functorSimplicialSetVertexEquiv Two (nerve Prop)
      ((colimitDiagramRestriction Two (nerve Prop)).app (op ⦋0⦌) colimitVertex) = diagram := by
  rw [colimitDiagramRestriction_vertex]
  change simplicialJoinInl Two Δ[0] ≫
    functorSimplicialSetVertexEquiv _ _ ((functorSimplicialSetVertexEquiv _ _).symm extension) = _
  rw [Equiv.apply_symm_apply]
  exact (simplicialUndercategoryVertexEquiv diagram cone).property

example : ∀ P : Prop,
    functorSimplicialSetVertexEquiv Two (nerve Prop)
      ((colimitDiagramRestriction Two (nerve Prop)).app (op ⦋0⦌) colimitVertex) ≠
        SSet.const (ComposableArrows.mk₀ P) := by
  rw [restriction_colimitVertex]
  intro P h
  have hValue (b : Bool) := congrArg
    (fun (p : Two ⟶ nerve Prop) ↦ vertexValue (p.app _ (ComposableArrows.mk₀ (Discrete.mk b)))) h
  have hFalse : False = P := hValue true
  have hTrue : True = P := hValue false
  exact hFalse.symm ▸ hTrue ▸ True.intro

example : vertexValue ((colimitDiagramApex Two (nerve Prop)).app (op ⦋0⦌) colimitVertex) =
    (False ∨ True) := by
  rw [colimitDiagramApex_vertex]
  change vertexValue (SSet.yonedaEquiv (simplicialJoinInr Two Δ[0] ≫
    functorSimplicialSetVertexEquiv _ _ ((functorSimplicialSetVertexEquiv _ _).symm extension))) = _
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change vertexValue (extension.app _ ((simplicialJoinInr Two Δ[0]).app _ pt)) = _
  rw [← apex_eq diagram cone]
  exact apex_coconeAt _ _ _

end

end ColimitDiagramRestrictionTests
