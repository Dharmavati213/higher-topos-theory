module

import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.ColimitTransformations
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite Simplicial SSet
open HigherToposTheory HigherToposTheory.ClosedComplementLocality
open HigherToposTheory.ClosedComplementSubtopos
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible rightMappingSpace
  simplicialJoin simplicialJoinInl simplicialJoinInr
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.ClosedComplementSubtopos

noncomputable section

/-! ### Part 1: Poset nerve `nerve (Fin 3)` (strict inclusion & negative controls) -/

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

private theorem isInitial_v0 : LeanFormalizations.Quasicategories.IsInitial P v0 :=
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

private theorem le_of_edge_P {a b : P _⦋0⦌} (e : P.Edge a b) : a.obj 0 ≤ b.obj 0 := by
  have hle : (e.edge.obj 0 : Fin 3) ≤ (e.edge.obj 1 : Fin 3) := leOfHom (e.edge.map' 0 1)
  have h0 : e.edge.obj 0 = a.obj 0 := congrArg (fun x : ComposableArrows (Fin 3) 0 ↦ x.obj 0) e.src_eq
  have h1 : e.edge.obj 1 = b.obj 0 := congrArg (fun x : ComposableArrows (Fin 3) 0 ↦ x.obj 0) e.tgt_eq
  rwa [h0, h1] at hle

private theorem eq_v0_of_edge_to_v0 {V : P _⦋0⦌} (e : P.Edge V v0) : V = v0 :=
  ComposableArrows.ext₀ (Fin.le_zero_iff.1 (le_of_edge_P e))

private theorem not_nonempty_edge_v1_v0 : ¬ Nonempty (P.Edge v1 v0) := by
  rintro ⟨e⟩
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) (le_of_edge_P e)

private theorem nerve_fin3_hom_ext {K : SSet.{0}} {f g : K ⟶ P}
    (h : ∀ v : K _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hobj : ∀ (φ : K ⟶ P), (φ.app n s).obj i =
      (φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)).obj 0 := by
    intro φ
    have hnat := ConcreteCategory.congr_hom
      (φ.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) s
    exact (congrArg (fun x : ComposableArrows (Fin 3) 0 ↦ x.obj 0) hnat).symm
  rw [hobj f, hobj g, h]

private theorem isTruncatedObject_neg_one_P (b : P _⦋0⦌) : IsTruncatedObject (-1) b := by
  intro a
  rw [isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso a b).hom) (-1)]
  let R := LeanFormalizations.Quasicategories.rightMappingSpace a b
  let : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  by_cases hab : a.obj 0 ≤ b.obj 0
  · let eab : P.Edge a b := SSet.Edge.mk (ComposableArrows.mk₁ (homOfLE hab))
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    let v : R _⦋0⦌ := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv a b).symm eab
    let iso : R ≅ (Δ[0] : SSet.{0}) :=
      { hom := stdSimplex.isTerminalObj₀.from R
        inv := SSet.const v
        hom_inv_id := by
          apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv R a b).injective
          apply Subtype.ext
          apply nerve_fin3_hom_ext
          intro w
          rcases simplicialJoin_vertex_mem_range R (Δ[0] : SSet.{0}) w with ⟨r, hr⟩ | ⟨u, hu⟩
          · have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv R a b
                  (stdSimplex.isTerminalObj₀.from R ≫ SSet.const v)).property.1 (op ⦋0⦌)) r
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv R a b
                  (𝟙 R)).property.1 (op ⦋0⦌)) r
            change _ = (SSet.const a : R ⟶ P).app (op ⦋0⦌) r at h1 h2
            rw [← hr]
            exact h1.trans h2.symm
          · have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv R a b
                  (stdSimplex.isTerminalObj₀.from R ≫ SSet.const v)).property.2 (op ⦋0⦌)) u
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv R a b
                  (𝟙 R)).property.2 (op ⦋0⦌)) u
            change _ = (SSet.const b : (Δ[0] : SSet.{0}) ⟶ P).app (op ⦋0⦌) u at h1 h2
            rw [← hu]
            exact h1.trans h2.symm
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    let : IsIso iso.hom := Iso.isIso_hom iso
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso iso.hom) (-1)).2
      (isHomotopyTruncated_stdSimplex_zero (-1))
  · have : IsEmpty (R _⦋0⦌) :=
      ⟨fun v ↦ hab (le_of_edge_P (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv a b v))⟩
    exact isHomotopyTruncated_of_isEmpty (by decide : (-1 : ℤ) ≤ -1)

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
  exact not_nonempty_edge_v1_v0 ⟨SSet.Edge.mk (SSet.yonedaEquiv g)
    (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs)
    (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv ht)⟩

/-- **HTT Lemma 7.3.2.5 & Definition 7.3.2.6 (`Sub(1_P)` strict order and strict inclusion
negative control)**: in `nerve (Fin 3)`, `[v0] < [v1]` in `Sub(1_P)`, `closedSubtoposOfSubterminal`
is order-reversing with `v2 ∈ P/[v1] ≤ P/[v0]`, and the inclusion is strict (`P/[v1] ≠ P/[v0]`,
witnessed by `v0 ∈ P/[v0] \ P/[v1]`) because `0 → 1` is not an effective epimorphism. -/
example :
    let u0 : SubterminalObject P := ⟨v0, isTruncatedObject_neg_one_P v0⟩
    let u1 : SubterminalObject P := ⟨v1, isTruncatedObject_neg_one_P v1⟩
    subterminalClassMk u0 < subterminalClassMk u1 ∧
    closedSubtoposOfSubterminal P (subterminalClassMk u1) ≤
      closedSubtoposOfSubterminal P (subterminalClassMk u0) ∧
    v2 ∈ (closedSubtopos P v1).obj (op ⦋0⦌) ∧
    closedSubtopos P v1 ≠ closedSubtopos P v0 := by
  let u0 : SubterminalObject P := ⟨v0, isTruncatedObject_neg_one_P v0⟩
  let u1 : SubterminalObject P := ⟨v1, isTruncatedObject_neg_one_P v1⟩
  have hlt : subterminalClassMk u0 < subterminalClassMk u1 :=
    lt_iff_le_not_ge.2 ⟨(subterminalClassMk_le_iff u0 u1).2 ⟨edge01⟩,
      fun h ↦ not_nonempty_edge_v1_v0 ((subterminalClassMk_le_iff u1 u0).1 h)⟩
  refine ⟨hlt, closedSubtoposOfSubterminal_antitone hlt.le,
    (mem_closedSubtopos_obj_zero_iff v1 v2).2 (fun V _ ↦ contractible_to_v2 V), ?_⟩
  intro hEq
  exact v0_not_mem_closedSubtopos_v1 (hEq ▸ v0_mem_closedSubtopos_v0)

/-- **HTT Lemma 7.3.2.11 negative control on `nerve (Fin 3)`**: for the identity adjunction
`𝟙 P ⊣ 𝟙 P`, `(𝟙 P)(v1) = v1` is not initial in `P`, and `𝟙 P` does not factor through `P/v1`. -/
example :
    IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) ∧
    ¬ LeanFormalizations.Quasicategories.IsInitial P ((𝟙 P : P ⟶ P).app (op ⦋0⦌) v1) ∧
    ¬ Subcomplex.range (𝟙 P) ≤ closedSubtopos P v1 := by
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) := by
    apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (𝟙 P) (𝟙 P)).2
    let η : AdjunctionUnitTransformation (𝟙 P) (𝟙 P) :=
      { h := CartesianMonoidalCategory.fst P Δ[1]
        h₀ := by change SSet.ι₀ ≫ CartesianMonoidalCategory.fst P Δ[1] = 𝟙 P; simp [SSet.ι₀]
        h₁ := by change SSet.ι₁ ≫ CartesianMonoidalCategory.fst P Δ[1] = 𝟙 P ≫ 𝟙 P; simp [SSet.ι₁]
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
      have hOpId : opEdge (SSet.Edge.id a) = SSet.Edge.id (SSet.opObjEquiv.symm a) :=
        SSet.Edge.ext (SSet.opObjEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
      change LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (𝟙 P))
          (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm a) ≫
          rightMappingSpacePostcompose (SSet.opObjEquiv.symm x) (opEdge (η.component a)) = _
      exact (congrArg (· ≫ rightMappingSpacePostcompose (SSet.opObjEquiv.symm x)
          (opEdge (η.component a))) hMap).trans
        ((Category.id_comp _).trans (by rw [hEdge, hOpId]))
    rw [hComp, rightMappingSpacePostcompose_id_in_homotopyCategory]
    exact IsIso.id _
  refine ⟨hAdj, ?_, ?_⟩
  · intro hInit
    obtain ⟨t⟩ := (isInitial_nerve_iff_nonempty_isInitial (1 : Fin 3)).1 hInit
    exact (by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom (t.to (0 : Fin 3)))
  · intro hLe
    exact v0_not_mem_closedSubtopos_v1 (hLe (op ⦋0⦌) ⟨v0, rfl⟩)

/-! ### Part 2: Walking isomorphism `J` (`x₀ ≠ x₁`) — positive witnesses for 7.3.2.5, 7.3.2.6, 7.3.2.11 -/

private abbrev J := SSet.coherentIso.{0}

private theorem kanComplex_J : J.KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      SSet.coherentIso.rlp_terminal_from)

private theorem quasicategory_J : J.Quasicategory := by
  let : J.KanComplex := kanComplex_J
  infer_instance

private theorem extends_to_J {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ J) :
    ∃ g : B ⟶ J, i ≫ g = f := by
  have sq : CommSq f i (terminal.from J) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (coherentIso.rlp_terminal_from i inferInstance).sq_hasLift sq |>.exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem final_J (x : J _⦋0⦌) : IsFinal J x :=
  fun _ f _ ↦ extends_to_J _ f

private theorem initial_J (x : J _⦋0⦌) : LeanFormalizations.Quasicategories.IsInitial J x :=
  (LeanFormalizations.Quasicategories.isInitial_iff_boundary).2 fun _ f _ ↦ extends_to_J _ f

private theorem mono_inl_J (X Y : SSet.{0}) :
    Mono (LeanFormalizations.Quasicategories.simplicialJoinInl X Y) := by
  let i := initial.to Y
  let : Mono i := inferInstanceAs (Mono (initial.to Y))
  let : IsIso (LeanFormalizations.Quasicategories.simplicialJoinInl X (⊥_ SSet.{0})) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial X
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 X ×ₘ i)) :=
    simplicialJoin_map_mono (𝟙 X) i
  have h := LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 X) i
  rw [Category.id_comp] at h
  rw [← h]
  exact mono_comp _ _

private theorem mono_inr_J (X Y : SSet.{0}) :
    Mono (LeanFormalizations.Quasicategories.simplicialJoinInr X Y) := by
  let i := initial.to X
  let : Mono i := inferInstanceAs (Mono (initial.to X))
  let : IsIso (LeanFormalizations.Quasicategories.simplicialJoinInr (⊥_ SSet.{0}) Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (i ×ₘ 𝟙 Y)) :=
    simplicialJoin_map_mono i (𝟙 Y)
  have h := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality i (𝟙 Y)
  rw [Category.id_comp] at h
  rw [← h]
  exact mono_comp _ _

private theorem colimitDiagram_J {K : SSet.{0}} (q : simplicialRightCone K ⟶ J) :
    IsColimitDiagram q := by
  change IsInfinityColimit _ _
  rw [IsInfinityColimit, LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f _
  let d : K ⟶ J := simplicialRightConeDiagram.app K ≫ q
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι
  let j : LeanFormalizations.Quasicategories.simplicialJoin K (∂Δ[n + 1] : SSet.{0}) ⟶
      LeanFormalizations.Quasicategories.simplicialJoin K Δ[n + 1] :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ i)
  let : Mono j := simplicialJoin_map_mono (𝟙 K) i
  let fJoin := simplicialUndercategoryHomEquiv d (∂Δ[n + 1]) f
  obtain ⟨l, hl⟩ := extends_to_J j fJoin.val
  have hBase : LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[n + 1] ≫ l = d := by
    have hi : LeanFormalizations.Quasicategories.simplicialJoinInl K (∂Δ[n + 1]) ≫ j =
        LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[n + 1] :=
      (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 K) i).trans
        (Category.id_comp _)
    exact (congrArg (· ≫ l) hi.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (LeanFormalizations.Quasicategories.simplicialJoinInl K (∂Δ[n + 1]) ≫ ·) hl).trans
        fJoin.property))
  let g := (simplicialUndercategoryHomEquiv d (Δ[n + 1] : SSet.{0})).symm ⟨l, hBase⟩
  refine ⟨g, (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext ?_)⟩
  exact (simplicialUndercategoryHomEquiv_naturality d i g).trans
    ((congrArg (j ≫ ·) (congrArg Subtype.val (Equiv.apply_symm_apply _ _))).trans hl)

private theorem limitDiagram_J {K : SSet.{0}} (q : simplicialLeftCone K ⟶ J) :
    IsLimitDiagram q := by
  change IsInfinityLimit _ _
  intro n f _
  let d : K ⟶ J := simplicialLeftConeDiagram.app K ≫ q
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι
  let j : LeanFormalizations.Quasicategories.simplicialJoin (∂Δ[n + 1] : SSet.{0}) K ⟶
      LeanFormalizations.Quasicategories.simplicialJoin Δ[n + 1] K :=
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)
  let : Mono j := simplicialJoin_map_mono i (𝟙 K)
  let fJoin := simplicialOvercategoryHomEquiv d (∂Δ[n + 1]) f
  obtain ⟨l, hl⟩ := extends_to_J j fJoin.val
  have hBase : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[n + 1] K ≫ l = d := by
    have hIn : LeanFormalizations.Quasicategories.simplicialJoinInr (∂Δ[n + 1]) K ≫ j =
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[n + 1] K :=
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality i (𝟙 K)).trans
        (Category.id_comp _)
    exact (congrArg (· ≫ l) hIn.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr (∂Δ[n + 1]) K ≫ ·) hl).trans
        fJoin.property))
  let g := (simplicialOvercategoryHomEquiv d (Δ[n + 1] : SSet.{0})).symm ⟨l, hBase⟩
  refine ⟨g, (simplicialOvercategoryHomEquiv d _).injective (Subtype.ext ?_)⟩
  exact (simplicialOvercategoryHomEquiv_naturality d i g).trans
    ((congrArg (j ≫ ·) (congrArg Subtype.val (Equiv.apply_symm_apply _ _))).trans hl)

private theorem colimitExistence_J {K : SSet.{0}} (d : K ⟶ J) :
    ∃ x, IsInfinityColimit d x := by
  let : J.Quasicategory := quasicategory_J
  let i := LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{0})
  let : Mono i := mono_inl_J K _
  obtain ⟨q, hq⟩ := extends_to_J i d
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨x, (isInfinityColimit_iff_isColimitDiagram d x).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact colimitDiagram_J q

private theorem limitExistence_J {K : SSet.{0}} (d : K ⟶ J) :
    ∃ x, IsInfinityLimit d x := by
  let : J.Quasicategory := quasicategory_J
  let i := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{0}) K
  let : Mono i := mono_inr_J _ _
  obtain ⟨q, hq⟩ := extends_to_J i d
  let x := (simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨x, (isInfinityLimit_iff_isLimitDiagram d x).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact limitDiagram_J q

private theorem pullbacks_J : IsCartesianFibration (arrowEndpoint J 1) := by
  let : J.Quasicategory := quasicategory_J
  exact isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦ limitExistence_J d

private theorem universal_J (K : SSet.{0}) : HasUniversalColimitsOfShape K J := by
  let : J.Quasicategory := quasicategory_J
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation pullbacks_J
    colimitExistence_J).2 fun α _ _ ↦ colimitDiagram_J (α ≫ arrowEndpoint J 0)

private theorem isTruncatedObject_neg_one_J (x : J _⦋0⦌) : IsTruncatedObject (-1) x := by
  let : J.Quasicategory := quasicategory_J
  have h2 : IsTruncatedObject (-2) x := (isTruncatedObject_neg_two_iff_isFinal x).2 (final_J x)
  intro y
  let : (HigherToposTheory.rightMappingSpace y x).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex y x
  exact (h2 y).mono (by decide : (-2 : ℤ) ≤ -1)

private theorem closedSubtopos_J_eq_top (U : J _⦋0⦌) : closedSubtopos J U = ⊤ := by
  let : J.Quasicategory := quasicategory_J
  apply le_antisymm le_top
  have h : Subcomplex.range (𝟙 J) ≤ closedSubtopos J U := by
    apply range_le_fullSubcategory_of_vertices
    intro x V _
    exact isWeaklyContractible_of_trivialKan_terminal
      ((isInitial_iff_trivialKanFibrations_leftMappingSpace V).1 (initial_J V) _)
  simpa only [Subfunctor.range_id] using h

private theorem isGeometricMorphism_closedSubtopos_J_ι (U : J _⦋0⦌) :
    IsGeometricMorphism (closedSubtopos J U).ι := by
  let : J.Quasicategory := quasicategory_J
  let : J.op.Quasicategory := quasicategory_op
  let F := closedSubtopos J U
  have hTop : F = ⊤ := closedSubtopos_J_eq_top U
  let invF : J ⟶ (F : SSet.{0}) := Subcomplex.lift (𝟙 J) (by rw [hTop]; exact le_top)
  have hInv_ι : invF ≫ F.ι = 𝟙 J := Subcomplex.lift_ι _ _
  have hι_Inv : F.ι ≫ invF = 𝟙 (F : SSet.{0}) :=
    (cancel_mono F.ι).1 (by rw [Category.assoc, hInv_ι, Category.comp_id, Category.id_comp])
  let eIso : (F : SSet.{0}) ≅ J := ⟨F.ι, invF, hι_Inv, hInv_ι⟩
  let : IsIso eIso.inv := Iso.isIso_inv eIso
  have hCatEq : SSet.categoricalEquivalences invF :=
    SSet.categoricalEquivalences.of_isIso eIso.inv
  have hLex : IsLeftExact invF := by
    let : (F : SSet.{0}).Quasicategory := closedSubtopos_quasicategory U
    let : (SSet.opFunctor.obj (F : SSet.{0})).Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op invF _).2
      (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff invF).2 hCatEq))
  have hAdj : IsQuasicategoryLeftAdjoint invF F.ι := by
    apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation invF F.ι).2
    let η : AdjunctionUnitTransformation invF F.ι :=
      { h := CartesianMonoidalCategory.fst J Δ[1]
        h₀ := by change SSet.ι₀ ≫ CartesianMonoidalCategory.fst J Δ[1] = 𝟙 J; simp [SSet.ι₀]
        h₁ := by
          change SSet.ι₁ ≫ CartesianMonoidalCategory.fst J Δ[1] = invF ≫ F.ι
          rw [hInv_ι]
          simp [SSet.ι₁]
        rel := ((Subcomplex.isInitialBot (X := J)).isInitialObj
          (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ }
    refine ⟨η, fun a x ↦ ?_⟩
    let : (F : SSet.{0}).Quasicategory := closedSubtopos_quasicategory U
    let : (F : SSet.{0}).op.Quasicategory := quasicategory_op
    have hTerminal (p q : J.op _⦋0⦌) :
        SSet.categoricalEquivalences
          (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace p q)) :=
      SSet.categoricalEquivalence_of_rlp_monomorphisms
        (SSet.rlp_monomorphisms.symm ▸
          (LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial p q
            (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal
              (final_J (opObjEquiv p)))))
    have hTerminalF (p q : (F : SSet.{0}).op _⦋0⦌) :
        SSet.categoricalEquivalences
          (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace p q)) := by
      have hFinalF : IsFinal (F : SSet.{0}) (opObjEquiv p) := fun n f _ ↦ by
        obtain ⟨g, hg⟩ := extends_to_J (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι (f ≫ F.ι)
        refine ⟨g ≫ invF, ?_⟩
        rw [← Category.assoc, hg, Category.assoc, hι_Inv, Category.comp_id]
      exact SSet.categoricalEquivalence_of_rlp_monomorphisms
        (SSet.rlp_monomorphisms.symm ▸
          (LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial p q
            (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal hFinalF)))
    apply LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    have hTarget := hTerminal (opObjEquiv.symm (F.ι.app (op ⦋0⦌) x)) (opObjEquiv.symm a)
    have hSource := hTerminalF (opObjEquiv.symm x) (opObjEquiv.symm (invF.app (op ⦋0⦌) a))
    refine SSet.categoricalEquivalences.of_postcomp (η.mappingSpaceComparison a x) _ hTarget ?_
    rwa [terminalIsTerminal.hom_ext ((η.mappingSpaceComparison a x) ≫ terminal.from _)
      (terminal.from _)]
  exact ⟨invF, hAdj, hLex⟩

private theorem isGeometricMorphism_id_J : IsGeometricMorphism (𝟙 J) := by
  let : J.Quasicategory := quasicategory_J
  let : J.op.Quasicategory := quasicategory_op
  have hCatEq : SSet.categoricalEquivalences (𝟙 J) := SSet.categoricalEquivalences.of_isIso (𝟙 J)
  have hLex : IsLeftExact (𝟙 J) :=
    (isKappaLeftExact_iff_op (𝟙 J) _).2
      (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff (𝟙 J)).2 hCatEq))
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 J) (𝟙 J) := by
    apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (𝟙 J) (𝟙 J)).2
    let η : AdjunctionUnitTransformation (𝟙 J) (𝟙 J) :=
      { h := CartesianMonoidalCategory.fst J Δ[1]
        h₀ := by change SSet.ι₀ ≫ CartesianMonoidalCategory.fst J Δ[1] = 𝟙 J; simp [SSet.ι₀]
        h₁ := by change SSet.ι₁ ≫ CartesianMonoidalCategory.fst J Δ[1] = 𝟙 J ≫ 𝟙 J; simp [SSet.ι₁]
        rel := ((Subcomplex.isInitialBot (X := J)).isInitialObj
          (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ }
    refine ⟨η, fun a x ↦ ?_⟩
    have hTerminal (p q : J.op _⦋0⦌) :
        SSet.categoricalEquivalences
          (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace p q)) :=
      SSet.categoricalEquivalence_of_rlp_monomorphisms
        (SSet.rlp_monomorphisms.symm ▸
          (LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial p q
            (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal
              (final_J (opObjEquiv p)))))
    apply LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    have hTarget := hTerminal (opObjEquiv.symm ((𝟙 J : J ⟶ J).app (op ⦋0⦌) x)) (opObjEquiv.symm a)
    have hSource := hTerminal (opObjEquiv.symm x) (opObjEquiv.symm ((𝟙 J : J ⟶ J).app (op ⦋0⦌) a))
    refine SSet.categoricalEquivalences.of_postcomp (η.mappingSpaceComparison a x) _ hTarget ?_
    rwa [terminalIsTerminal.hom_ext ((η.mappingSpaceComparison a x) ≫ terminal.from _)
      (terminal.from _)]
  exact ⟨𝟙 J, hAdj, hLex⟩

/-- **HTT Lemma 7.3.2.5 (effective epimorphism & support invariance) and Definition 7.3.2.6
(`Sub(1_J)` quotient collapse & `IsClosedImmersion`) on the walking isomorphism `J`**:
for the two distinct vertices `x₀ ≠ x₁` joined by the equivalence `coherentIso.hom : x₀ → x₁`:
1. `coherentIso.hom` is an effective epimorphism, so `closedSubtopos_eq_of_isEffectiveEpimorphism`
   and `closedSubtopos_eq_closedSubtoposOfSubterminal_of_isEffectiveEpimorphism` equate
   `J/x₀ = J/x₁ = J/[x₁]`;
2. `x₀` and `x₁` represent the same element of `Sub(1_J)` despite `x₀ ≠ x₁`;
3. `J/x₀ ↪ J` is a closed immersion (`IsClosedImmersion` and
   `isClosedImmersion_iff_exists_subterminalClass`). -/
example :
    let : J.Quasicategory := quasicategory_J
    let u0 : SubterminalObject J := ⟨SSet.coherentIso.x₀, isTruncatedObject_neg_one_J _⟩
    let u1 : SubterminalObject J := ⟨SSet.coherentIso.x₁, isTruncatedObject_neg_one_J _⟩
    SSet.coherentIso.x₀ ≠ SSet.coherentIso.x₁ ∧
    IsEffectiveEpimorphism.{0} SSet.coherentIso.hom ∧
    closedSubtopos J SSet.coherentIso.x₀ = closedSubtoposOfSubterminal J (subterminalClassMk u1) ∧
    subterminalClassMk u0 = subterminalClassMk u1 ∧
    IsClosedImmersion (closedSubtopos J SSet.coherentIso.x₀).ι := by
  let : J.Quasicategory := quasicategory_J
  let u0 : SubterminalObject J := ⟨SSet.coherentIso.x₀, isTruncatedObject_neg_one_J _⟩
  let u1 : SubterminalObject J := ⟨SSet.coherentIso.x₁, isTruncatedObject_neg_one_J _⟩
  have hIsoHom : IsIso (SSet.HomotopyCategory.homMk SSet.coherentIso.hom) :=
    (isIso_homMk_iff_nonempty_invStruct SSet.coherentIso.hom).2 ⟨SSet.coherentIso.invStructHom⟩
  have hEff : IsEffectiveEpimorphism SSet.coherentIso.hom :=
    isEffectiveEpimorphism_of_isIso SSet.coherentIso.hom hIsoHom
  have hSubEq : subterminalClassMk u0 = subterminalClassMk u1 :=
    (subterminalClassMk_eq_iff u0 u1).2 ⟨asIso (SSet.HomotopyCategory.homMk SSet.coherentIso.hom)⟩
  refine ⟨coherentIso_x₀_ne_x₁, hEff,
    closedSubtopos_eq_closedSubtoposOfSubterminal_of_isEffectiveEpimorphism
      colimitExistence_J (universal_J _) u1 hEff,
    hSubEq,
    isClosedImmersion_closedSubtopos_ι (isTruncatedObject_neg_one_J _)
      (isGeometricMorphism_closedSubtopos_J_ι _)⟩

/-- **HTT Lemma 7.3.2.11 positive witness on the walking isomorphism `J`**:
`closedSubtoposGeometricPostcompIso` exhibits an isomorphism between `Fun_*(J, J/x₀)` and the
full subcategory of `Fun_*(J, J)` spanned by geometric morphisms sending `x₀` to an initial object,
and `closedSubtoposGeometricPostcompIso_hom_comp_ι` identifies it with postcomposition. -/
example :
    let : J.Quasicategory := quasicategory_J
    let e := closedSubtoposGeometricPostcompIso (X := J) (Y := J) SSet.coherentIso.x₀
      (universal_J (⊥_ SSet.{0}))
      (fun _ _ d ↦ limitExistence_J d)
      (isGeometricMorphism_closedSubtopos_J_ι SSet.coherentIso.x₀)
    e.hom ≫ (closedSubtoposGeometricSubcomplex J J SSet.coherentIso.x₀).ι =
      closedSubtoposGeometricPostcomp (X := J) SSet.coherentIso.x₀
        (isGeometricMorphism_closedSubtopos_J_ι SSet.coherentIso.x₀) ∧
    Subcomplex.range (𝟙 J) ≤ closedSubtopos J SSet.coherentIso.x₀ := by
  let : J.Quasicategory := quasicategory_J
  refine ⟨closedSubtoposGeometricPostcompIso_hom_comp_ι _ _ _ _, ?_⟩
  obtain ⟨π_upper, hAdj, _⟩ := isGeometricMorphism_id_J
  exact (range_le_closedSubtopos_iff_isInitial (universal_J (⊥_ SSet.{0}))
    SSet.coherentIso.x₀ hAdj).2 (initial_J _)

end
end HigherToposTheory.Examples.ClosedComplementSubtopos
