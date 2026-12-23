module

import HigherToposTheory

/-! The Book root exposes the original cover predicate and literal outgoing comma test. -/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory PointwiseKanExtension CompactSetSheafDescent
open scoped Simplicial

noncomputable section

private abbrev CompactBool := CompactIndex.{0,0} Bool
private abbrev N := nerve CompactBool
private abbrev F : N.op ⟶ N.op := 𝟙 _
private instance : N.op.Quasicategory := HigherToposTheory.quasicategory_op

private def W (i : Bool) : Opens Bool := ⟨{i}, isOpen_discrete _⟩
private def union : CompactBool := ⟨⟨Set.univ, isCompact_univ⟩⟩
private def singletonTrue : CompactBool := ⟨⟨{true}, isCompact_singleton⟩⟩

example (hF : IsCompactSetSheaf Bool F) :
    IsRelativeLimitDiagram (terminal.from N.op)
      (inducedRightCommaCone (coverObjects Bool W) F
        (SSet.opObjEquiv.symm (nerveVertex union))) ∧
    ¬ Subordinate Bool W union ∧
    coverObjects Bool W (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex singletonTrue))) := by
  have hW : (⋃ i, (W i : Set Bool)) = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ Set.mem_iUnion.2 ⟨i, by simp [W]⟩
  refine ⟨(isPointwiseRightKanExtension_of_openCover Bool W hW F hF).pointwise _, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    cases i
    · exact Bool.noConfusion (show true = false from hi (Set.mem_univ true))
    · exact Bool.noConfusion (show false = true from hi (Set.mem_univ false))
  · exact (coverObjects_mk Bool W singletonTrue).2 ⟨true, le_rfl⟩
