module

import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.RightExact
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite Simplicial SSet
open HigherToposTheory HigherToposTheory.ClosedComplementLocality
open HigherToposTheory.ClosedComplementSubtopos
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

namespace HigherToposTheory.Examples.ClosedComplementSubtopos

private abbrev P := nerve (Fin 3)
private abbrev v0 : P _⦋0⦌ := ComposableArrows.mk₀ (0 : Fin 3)
private abbrev v1 : P _⦋0⦌ := ComposableArrows.mk₀ (1 : Fin 3)
private abbrev v2 : P _⦋0⦌ := ComposableArrows.mk₀ (2 : Fin 3)

private def edge01 : P.Edge v0 v1 :=
  SSet.Edge.mk (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

private theorem isWeaklyContractible_of_trivialKan_terminal {A : SSet.{0}}
    (ht : trivialKanFibrations (terminal.from A)) : IsWeaklyContractible A := by
  change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from A)
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  rw [show stdSimplex.isTerminalObj₀.from A = terminal.from A ≫ e.hom from
    stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations ht)
    (simplicialGeometricWeakEquivalences.of_isIso _)

private theorem isInitial_v0 : IsInitial P v0 :=
  (isInitial_nerve_iff_nonempty_isInitial (0 : Fin 3)).2
    ⟨Limits.IsInitial.ofUniqueHom (fun j ↦ homOfLE (Fin.zero_le j))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem isFinal_v2 : IsFinal P v2 :=
  (isFinal_nerve_iff_nonempty_isTerminal (2 : Fin 3)).2
    ⟨Limits.IsTerminal.ofUniqueHom (fun j ↦ homOfLE (Fin.le_last j))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem contractible_from_v0 (X : P _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace v0 X) :=
  isWeaklyContractible_of_trivialKan_terminal
    ((isInitial_iff_trivialKanFibrations_leftMappingSpace v0).1 isInitial_v0 X)

private theorem contractible_to_v2 (V : P _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace V v2) := by
  rw [isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
  have h := (isFinal_iff_rlp_monomorphisms_rightMappingSpace v2).1 isFinal_v2 V
  exact isWeaklyContractible_of_trivialKan_terminal (by simpa only [SSet.rlp_monomorphisms] using h)

private theorem eq_v0_of_edge_to_v0 {V : P _⦋0⦌} (e : P.Edge V v0) : V = v0 := by
  have hle : (e.edge.obj 0 : Fin 3) ≤ (e.edge.obj 1 : Fin 3) :=
    leOfHom (e.edge.map' 0 1)
  have h0 : e.edge.obj 0 = V.obj 0 := by
    have := congrArg (fun x : ComposableArrows (Fin 3) 0 ↦ x.obj 0) e.src_eq
    exact this
  have h1 : e.edge.obj 1 = (0 : Fin 3) := by
    have := congrArg (fun x : ComposableArrows (Fin 3) 0 ↦ x.obj 0) e.tgt_eq
    exact this
  rw [h0, h1] at hle
  exact ComposableArrows.ext₀ (Fin.le_zero_iff.1 hle)

private theorem not_nonempty_edge_v1_v0 : ¬ Nonempty (P.Edge v1 v0) := by
  rintro ⟨e⟩
  have h := eq_v0_of_edge_to_v0 e
  have h' : (1 : Fin 3) = 0 := congrArg (fun x : ComposableArrows (Fin 3) 0 ↦ x.obj 0) h
  exact (by decide : (1 : Fin 3) ≠ 0) h'

private theorem v0_mem_closedSubtopos_v0 :
    v0 ∈ (closedSubtopos P v0).obj (op ⦋0⦌) := by
  rw [mem_closedSubtopos_obj_zero_iff]
  rintro V ⟨e⟩
  rw [eq_v0_of_edge_to_v0 e]
  exact contractible_from_v0 v0

private theorem v0_not_mem_closedSubtopos_v1 :
    v0 ∉ (closedSubtopos P v1).obj (op ⦋0⦌) := by
  intro hv0
  have hwk : IsWeaklyContractible (leftMappingSpace v1 v0) :=
    (mem_closedSubtopos_obj_zero_iff v1 v0).1 hv0 v1 ⟨SSet.Edge.id v1⟩
  obtain ⟨v⟩ := hwk.nonempty
  have hprod : ∃ g : P.Edge v1 v0, True := by
    let f := leftMappingSpaceHomEquiv (Δ[0] : SSet.{0}) v1 v0 (SSet.yonedaEquiv.symm v)
    let i := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{0} 0 0
    let g : (Δ[1] : SSet.{0}) ⟶ P := i.inv ≫ f.val
    have hInl : stdSimplex.δ (1 : Fin 2) =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ i.hom :=
      (congrArg stdSimplex.map (by ext j; fin_cases j; rfl)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
    have hInr : stdSimplex.δ (0 : Fin 2) =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ i.hom :=
      (congrArg stdSimplex.map (by ext j; fin_cases j; rfl)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
    have hs : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const v1 := by
      dsimp only [g]; rw [hInl, Category.assoc, Iso.hom_inv_id_assoc]; exact f.property.1
    have ht : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const v0 := by
      dsimp only [g]; rw [hInr, Category.assoc, Iso.hom_inv_id_assoc]; exact f.property.2
    exact ⟨SSet.Edge.mk (SSet.yonedaEquiv g)
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
        congrArg SSet.yonedaEquiv hs)
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
        congrArg SSet.yonedaEquiv ht), trivial⟩
  obtain ⟨g, _⟩ := hprod
  exact not_nonempty_edge_v1_v0 ⟨g⟩

/-- **HTT Lemma 7.3.2.5 positive + negative control**: on `nerve (Fin 3)`, the edge `0 → 1`
induces the contravariant inclusion `P/1 ≤ P/0` containing the terminal vertex `2`, and this
inclusion is strict (`P/1 ≠ P/0`, witnessed by `0 ∈ P/0 \ P/1`) because `0 → 1` is not an
effective epimorphism. -/
example :
    closedSubtopos P v1 ≤ closedSubtopos P v0 ∧
    v2 ∈ (closedSubtopos P v1).obj (op ⦋0⦌) ∧
    closedSubtopos P v1 ≠ closedSubtopos P v0 := by
  refine ⟨closedSubtopos_le_of_edge edge01,
    (mem_closedSubtopos_obj_zero_iff v1 v2).2 (fun V _ ↦ contractible_to_v2 V), ?_⟩
  intro hEq
  exact v0_not_mem_closedSubtopos_v1 (hEq ▸ v0_mem_closedSubtopos_v0)

/-- **HTT Lemma 7.3.2.5 / Definition 7.3.2.6 equivalence invariance and fully faithfulness**:
the closed subtopos `P/1` is invariant under homotopy isomorphism and embeds fully faithfully
into `P`. -/
example :
    closedSubtopos P v1 = closedSubtopos P v1 ∧
    SimplicialMap.IsFullyFaithful (closedSubtopos P v1).ι :=
  ⟨closedSubtopos_eq_of_iso (Iso.refl _), closedSubtopos_inclusion_isFullyFaithful v1⟩

/-- **HTT Lemma 7.3.2.11 negative control**: for the identity adjunction `𝟙 P ⊣ 𝟙 P`, the vertex
`1 = (𝟙 P)(1)` is not initial in `nerve (Fin 3)` and correspondingly `𝟙 P` does not factor
through `P/1`. -/
example :
    IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) ∧
    ¬ LeanFormalizations.Quasicategories.IsInitial P ((𝟙 P : P ⟶ P).app (op ⦋0⦌) v1) ∧
    ¬ Subcomplex.range (𝟙 P) ≤ closedSubtopos P v1 := by
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) := by
    apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (𝟙 P) (𝟙 P)).2
    let η : AdjunctionUnitTransformation (𝟙 P) (𝟙 P) :=
      { h := CartesianMonoidalCategory.fst P Δ[1]
        h₀ := by
          change SSet.ι₀ ≫ CartesianMonoidalCategory.fst P Δ[1] = 𝟙 P
          simp [SSet.ι₀]
        h₁ := by
          change SSet.ι₁ ≫ CartesianMonoidalCategory.fst P Δ[1] = 𝟙 P ≫ 𝟙 P
          simp [SSet.ι₁]
        rel := ((Subcomplex.isInitialBot (X := P)).isInitialObj
          (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ }
    refine ⟨η, fun a x ↦ ?_⟩
    let : P.op.Quasicategory := quasicategory_op
    have hComp : η.mappingSpaceComparison a x =
        rightMappingSpacePostcompose (SSet.opObjEquiv.symm x) (SSet.Edge.id (SSet.opObjEquiv.symm a)) := by
      have hEdge : η.component a = SSet.Edge.id a := by
        apply SSet.Edge.ext
        apply SSet.yonedaEquiv.symm.injective
        rw [η.component_yoneda]
        change IntervalCorrespondence.intervalEdge a ≫ CartesianMonoidalCategory.fst P Δ[1] = _
        have hFst : IntervalCorrespondence.intervalEdge a ≫ CartesianMonoidalCategory.fst P Δ[1] =
            SSet.const a := by
          simp [IntervalCorrespondence.intervalEdge]
        rw [hFst]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext j; fin_cases j <;> rfl
        change P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a = P.map (SimplexCategory.σ (0 : Fin 1)).op a
        rw [hσ]
      have hMap : LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (𝟙 P))
          (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm a) = 𝟙 _ :=
        LeanFormalizations.Quasicategories.rightMappingSpaceMap_id
          (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm a)
      change LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (𝟙 P))
          (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm a) ≫
          rightMappingSpacePostcompose (SSet.opObjEquiv.symm x) (opEdge (η.component a)) = _
      have hOpId : opEdge (SSet.Edge.id a) = SSet.Edge.id (SSet.opObjEquiv.symm a) :=
        SSet.Edge.ext (SSet.opObjEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
      exact (congrArg (· ≫ rightMappingSpacePostcompose (SSet.opObjEquiv.symm x)
          (opEdge (η.component a))) hMap).trans
        ((Category.id_comp _).trans (by rw [hEdge, hOpId]))
    rw [hComp, rightMappingSpacePostcompose_id_in_homotopyCategory]
    exact IsIso.id _
  refine ⟨hAdj, ?_, ?_⟩
  · intro hInit
    obtain ⟨t⟩ := (isInitial_nerve_iff_nonempty_isInitial (1 : Fin 3)).1 hInit
    have hle : (1 : Fin 3) ≤ 0 := leOfHom (t.to (0 : Fin 3))
    exact (by decide : ¬ (1 : Fin 3) ≤ 0) hle
  · intro hLe
    exact v0_not_mem_closedSubtopos_v1 (hLe (op ⦋0⦌) ⟨v0, rfl⟩)

end HigherToposTheory.Examples.ClosedComplementSubtopos
