module

import HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter1.CoherentRealizationHoms

/-!
The projective Yoneda diagram of the walking arrow moves between distinct vertices.
After strictification, evaluation at its original source is the coherent Hom out of that source.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace ProjectiveYonedaStrictificationExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev source : I _⦋0⦌ := I.δ 1 edge
private abbrev target : I _⦋0⦌ := I.δ 0 edge

private theorem noReverseEdge (e : (U.obj I).Edge (ULift.up target) (ULift.up source)) : False := by
  have h₀ : e.edge.down (0 : Fin 2) = 1 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down) e.src_eq
  have h₁ : e.edge.down (1 : Fin 2) = 0 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down) e.tgt_eq
  have h : e.edge.down (0 : Fin 2) ≤ e.edge.down (1 : Fin 2) :=
    e.edge.down.down.toOrderHom.monotone (by decide)
  rw [h₀, h₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

private theorem strictifiedEndpoints_distinct :
    (projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I).app (op ⦋0⦌) (ULift.up source) ≠
      (projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I).app (op ⦋0⦌) (ULift.up target) := by
  rw [projectiveYonedaDiagram_comp_strictification]
  intro h
  let : (U.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  let g : (mapHomotopyCategory (printedYonedaEmbedding I)).obj (HomotopyCategory.mk (ULift.up target)) ⟶
      (mapHomotopyCategory (printedYonedaEmbedding I)).obj (HomotopyCategory.mk (ULift.up source)) :=
    eqToHom (congrArg HomotopyCategory.mk h.symm)
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage g)
  exact noReverseEdge e

example :
    (projectivePresheafNerve I).δ 1 ((projectiveYonedaDiagram I).app (op ⦋1⦌) (ULift.up edge)) ≠
      (projectivePresheafNerve I).δ 0 ((projectiveYonedaDiagram I).app (op ⦋1⦌) (ULift.up edge)) := by
  intro h
  apply strictifiedEndpoints_distinct
  let e : (U.obj I).Edge (ULift.up source) (ULift.up target) :=
    ⟨ULift.up edge, rfl, rfl⟩
  let a := e.map (projectiveYonedaDiagram I)
  exact congrArg ((projectiveYonedaStrictification I).app (op ⦋0⦌))
    (a.src_eq.symm.trans (h.trans a.tgt_eq))

example :
    (projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I ≫
      evalAtVertex (printedYonedaEvaluationVertex source) spaces.{0}).app (op ⦋1⦌) (ULift.up edge) =
      (U.map (topologicalCoherentRealizationAdjunction.unit.app I) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel source)).app (op ⦋1⦌) (ULift.up edge) := by
  rw [← Category.assoc, projectiveYonedaDiagram_comp_strictification,
    printedYonedaEmbedding_evaluation]

end

end ProjectiveYonedaStrictificationExamples
