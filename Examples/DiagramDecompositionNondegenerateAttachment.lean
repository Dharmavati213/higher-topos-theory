module

import HigherToposTheory.Chapter4.DiagramDecompositionNondegenerateAttachment
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

open CategoryTheory Limits Opposite SimplexCategory
open HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

namespace DiagramDecompositionNondegenerateAttachmentExamples

noncomputable section

private abbrev K := (Δ[1] : SSet.{0})
private abbrev I := Fin 2
private def diagram : I ⥤ Over K := (Functor.const I).obj (Over.mk (𝟙 K))

private abbrev edge : K _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
private abbrev Lift := SimplexLiftCategory diagram edge

private def first : Lift := (simplexLiftFunctor diagram edge).elementsMk 0 ⟨edge, rfl⟩
private def last : Lift := (simplexLiftFunctor diagram edge).elementsMk 1 ⟨edge, rfl⟩

private def transition : first ⟶ last :=
  Functor.Elements.homMk (homOfLE (show (0 : I) ≤ 1 from by decide)) (Subtype.ext rfl)

private def chain : ComposableArrows Lift 1 := ComposableArrows.mk₁ transition

private def preceding (m : ℕ) : Set (K _⦋m⦌) := Set.ofPred (fun _ ↦ m < 1)

private theorem preceding_closed : PrefixFaceClosed preceding := by
  intro a b f _ x hx
  exact (SimplexCategory.len_le_of_mono f).trans_lt hx

private theorem faces_present {m : ℕ} (f : ⦋m⦌ ⟶ ⦋1⦌) [Mono f] (hm : m < 1) :
    K.map f.op edge ∈ preceding m :=
  hm

private theorem new_edge : edge ∉ preceding 1 := Nat.lt_irrefl _

private theorem nondegenerate_edge : edge ∈ K.nonDegenerate 1 :=
  (SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono (𝟙 ⦋1⦌)).2 inferInstance

private def terminalLift : IsTerminal last :=
  IsTerminal.ofUniqueHom (fun x ↦
    Functor.Elements.homMk (homOfLE (Fin.le_last x.obj)) (Subtype.ext x.val.property))
    (fun _ _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _))

private theorem liftNerve_weaklyContractible : IsWeaklyContractible (nerve Lift) :=
  isWeaklyContractible_nerve_of_isTerminal terminalLift

-- The nondegenerate edge attaches along its two joined vertex faces.
example : IsPushout (prefixAttachmentBoundaryLift diagram edge preceding_closed faces_present)
    (prefixAttachmentBoundary diagram edge)
    (SSet.Subcomplex.homOfLE (prefixFiltration_mono diagram (subset_insertPrefix edge preceding)))
    (prefixAttachmentLift diagram edge preceding_closed faces_present) :=
  isPushout_prefixAttachment_nondegenerate diagram edge preceding_closed faces_present
    nondegenerate_edge new_edge

example : IsRightAnodyne
    (SSet.Subcomplex.homOfLE (prefixFiltration_mono diagram (subset_insertPrefix edge preceding))) :=
  isRightAnodyne_prefixFiltration_insert_nondegenerate diagram edge preceding_closed faces_present
    nondegenerate_edge new_edge liftNerve_weaklyContractible

private abbrev comparison := concreteJoinIso K (nerve Lift)

private def fullMixed : (concreteJoin K (nerve Lift)) _⦋3⦌ :=
  ⟨.mixed 1 1, rfl, (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), chain)⟩

private def actualMixed : (simplicialJoin K (nerve Lift)) _⦋3⦌ :=
  comparison.inv.app (op ⦋3⦌) fullMixed

-- The new mixed simplex keeps the nonidentity lift arrow. It enters
-- exactly at this successor.
example :
    (chain.obj 0).obj ≠ (chain.obj 1).obj ∧
      (simplexLiftJoinMap diagram edge).app (op ⦋3⦌) actualMixed ∉
        (prefixFiltration diagram preceding).obj (op ⦋3⦌) ∧
      (simplexLiftJoinMap diagram edge).app (op ⦋3⦌) actualMixed ∈
        (prefixFiltration diagram (insertPrefix edge preceding)).obj (op ⦋3⦌) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hm
    have h := (mem_prefixFiltration_evaluation_iff_boundary diagram edge preceding_closed
      faces_present nondegenerate_edge new_edge actualMixed).1 hm
    have hb := (mem_range_prefixAttachmentBoundary_iff diagram edge actualMixed).1 h
    have he : (concreteJoinComparison K (nerve Lift)).app (op ⦋3⦌) actualMixed = fullMixed :=
      congrArg (fun f ↦ f.app (op ⦋3⦌) fullMixed) comparison.inv_hom_id
    change PrefixAttachmentBoundaryCut diagram edge
      ((concreteJoinComparison K (nerve Lift)).app (op ⦋3⦌) actualMixed).shape
      ((concreteJoinComparison K (nerve Lift)).app (op ⦋3⦌) actualMixed).data at hb
    rw [he] at hb
    change ¬ Function.Surjective
      (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).toOrderHom at hb
    rw [Equiv.apply_symm_apply] at hb
    exact hb Function.surjective_id
  · exact range_simplexLiftJoinMap_le_insertPrefix diagram edge preceding_closed faces_present _
      ⟨actualMixed, rfl⟩

end

end DiagramDecompositionNondegenerateAttachmentExamples
