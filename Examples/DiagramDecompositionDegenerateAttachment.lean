module

import HigherToposTheory.Chapter4.DiagramDecompositionDegenerateAttachment
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

open CategoryTheory Limits Opposite SimplexCategory
open HigherToposTheory HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

namespace DiagramDecompositionDegenerateAttachmentExamples

noncomputable section

private abbrev point := (Δ[0] : SSet.{0})
private abbrev edge := (Δ[1] : SSet.{0})
private abbrev collapse : edge ⟶ point := SSet.stdSimplex.σ 0

private def diagram : Fin 2 ⥤ Over point :=
  ComposableArrows.mk₁ (Over.homMk collapse (Category.comp_id collapse) :
    Over.mk collapse ⟶ Over.mk (𝟙 point))

private def vertex : point _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev σ : point _⦋1⦌ := point.σ 0 vertex
private abbrev Lift := SimplexLiftCategory diagram σ
private abbrev DegenerateLift := DegenerateSimplexLiftCategory diagram σ

private theorem point_edges_eq (a b : point _⦋1⦌) : a = b := by
  apply SSet.stdSimplex.ext
  intro j
  exact Subsingleton.elim (α := Fin 1) _ _

private def edgeLift : Lift :=
  (simplexLiftFunctor diagram σ).elementsMk 0
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), point_edges_eq _ _⟩

private def pointLift : Lift :=
  (simplexLiftFunctor diagram σ).elementsMk 1 ⟨σ, rfl⟩

private def degeneratePointLift : DegenerateLift :=
  ⟨pointLift, point.σ_mem_degenerate 0 vertex⟩

private def terminalLift : IsTerminal pointLift :=
  IsTerminal.ofUniqueHom (fun x ↦
    Functor.Elements.homMk (homOfLE (Fin.le_last x.obj)) (Subtype.ext (point_edges_eq _ _)))
    (fun _ _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _))

private def terminalDegenerateLift : IsTerminal degeneratePointLift :=
  IsTerminal.ofUniqueHom (fun x ↦ (degenerateLift diagram σ).ι.preimage (terminalLift.from x.obj))
    (fun _ _ ↦ (degenerateLift diagram σ).ι.map_injective (terminalLift.hom_ext _ _))

private theorem lifts_weakEquivalence :
    simplicialGeometricWeakEquivalences (degenerateLiftNerveInclusion diagram σ) := by
  have h₀ := (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1
    (isWeaklyContractible_nerve_of_isTerminal terminalDegenerateLift)
  have h₁ := (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1
    (isWeaklyContractible_nerve_of_isTerminal terminalLift)
  let f := degenerateLiftNerveInclusion diagram σ
  let p := SSet.stdSimplex.isTerminalObj₀.from (nerve Lift)
  have hp : SSet.stdSimplex.isTerminalObj₀.from (nerve DegenerateLift) = f ≫ p :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hp, Functor.map_comp] at h₀
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map p))

private def preceding (m : ℕ) : Set (point _⦋m⦌) := Set.ofPred (fun _ ↦ m < 1)

private theorem preceding_closed : PrefixFaceClosed preceding := by
  intro a b f _ x hx
  exact (SimplexCategory.len_le_of_mono f).trans_lt hx

private theorem faces_present {m : ℕ} (f : ⦋m⦌ ⟶ ⦋1⦌) [Mono f] (hm : m < 1) :
    point.map f.op σ ∈ preceding m :=
  hm

private theorem fresh_edge : σ ∉ preceding 1 := Nat.lt_irrefl _
private theorem degenerate_edge : σ ∈ point.degenerate 1 := point.σ_mem_degenerate 0 vertex

-- Collapsing the edge at the next index gives a terminal lift belonging
-- to both lift categories. This verifies the weak equivalence hypothesis.
example : IsRightAnodyne
    (SSet.Subcomplex.homOfLE (prefixFiltration_mono diagram (subset_insertPrefix σ preceding))) :=
  isRightAnodyne_prefixFiltration_insert_degenerate diagram σ preceding_closed faces_present
    degenerate_edge fresh_edge lifts_weakEquivalence

example : IsPushout (degeneratePrefixAttachmentBoundaryLift diagram σ preceding_closed faces_present
    degenerate_edge) (degeneratePrefixAttachmentBoundary diagram σ).ι
    (SSet.Subcomplex.homOfLE (prefixFiltration_mono diagram (subset_insertPrefix σ preceding)))
    (prefixAttachmentLift diagram σ preceding_closed faces_present) :=
  isPushout_prefixAttachment_degenerate diagram σ preceding_closed faces_present degenerate_edge fresh_edge

private def liftedEdge : MixedData diagram 1 0 :=
  (simplexLiftChainEquiv diagram σ 0 (ComposableArrows.mk₀ edgeLift)).val

private theorem liftedEdge_nondegenerate :
    liftedEdge.simplex ∈ (decompositionSSet diagram).nonDegenerate 2 := by
  refine liftedEdge.simplex_mem_nonDegenerate_iff.2 ⟨?_, ?_⟩
  · exact SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  · rw [SSet.nonDegenerate_zero]
    trivial

-- The lift of the degenerate base edge at the first index is nondegenerate.
-- Its full mixed simplex enters precisely in the successor stage.
example : liftedEdge.simplex ∉ (prefixFiltration diagram preceding).obj (op ⦋2⦌) ∧
    liftedEdge.simplex ∈ (prefixFiltration diagram (insertPrefix σ preceding)).obj (op ⦋2⦌) := by
  have hbase : liftedEdge.base = σ :=
    (simplexLiftChainEquiv diagram σ 0 (ComposableArrows.mk₀ edgeLift)).property
  refine ⟨?_, ?_⟩
  · intro h
    have hprefix : liftedEdge.base ∈ preceding 1 :=
      (nonDegenerate_mem_prefixFiltration_iff diagram preceding_closed ⟨_, liftedEdge_nondegenerate⟩).1 h
    exact fresh_edge (hbase ▸ hprefix)
  · apply mem_prefixFiltration_of_prefixAdmitted diagram
      (prefixFaceClosed_insertPrefix σ preceding_closed faces_present)
    change liftedEdge.base ∈ insertPrefix σ preceding 1
    rw [hbase]
    exact mem_insertPrefix_self σ preceding

end

end DiagramDecompositionDegenerateAttachmentExamples
