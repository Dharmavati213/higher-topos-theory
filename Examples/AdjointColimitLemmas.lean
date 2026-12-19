import HigherToposTheory.Chapter5.AdjointColimitLemmas
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# Examples and negative controls for HTT Lemmas 5.2.3.1–5.2.3.4

1. **Positive witness (`q = 𝟙 Δ[1]`)**: The identity correspondence `𝟙 Δ[1] : Δ[1] ⟶ Δ[1]` is a
   Cartesian fibration in which every edge is both Cartesian and coCartesian. We instantiate
   HTT Lemmas 5.2.3.1, 5.2.3.2, 5.2.3.3, 5.2.3.4, and `isColimitDiagram_of_cocartesianNatTrans`
   on explicit diagrams (including the empty diagram `⊥_ SSet`, witnessing that `0` is an initial
   object of `Δ[1]`).
2. **Negative control (`q : discreteBool ⟶ Δ[1]`)**: The discrete two-point simplicial set
   `discreteBool` (with `false ↦ 0` and `true ↦ 1`) maps to `Δ[1]` by an inner fibration whose
   fiber `q⁻¹{0}` is terminal, so the empty diagram has a colimit diagram
   `pBar : (⊥_ SSet) ⋆ Δ[0] ⟶ q⁻¹{0}`. However, `q` is **not** a Cartesian fibration and the
   fiber inclusion `q⁻¹{0} ↪ discreteBool` fails to preserve this colimit
   (`¬ IsColimitDiagram (pBar ≫ pullback.fst q v0)`), witnessing that the `IsCartesianFibration`
   hypothesis in HTT Lemma 5.2.3.4 is essential.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace AdjointColimitLemmasExamples

noncomputable section

private abbrev v0 : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
private abbrev v1 : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)

/-- Any cone into a terminal simplicial set is a colimit diagram. -/
private theorem isColimitDiagram_of_isTerminal {K X : SSet.{0}} (hX : IsTerminal X)
    (pBar : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ X) :
    IsColimitDiagram pBar := by
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations, trivialKanFibrations_iff]
  intro n
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p := simplicialJoinInl K Δ[0] ≫ pBar
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let u : simplicialJoin (Δ[0] : SSet.{0}) Δ[n] ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] Δ[n])).symm
      ⟨hX.from _, hX.hom_ext _ _⟩
  let ℓ : Δ[n] ⟶ simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory p) :=
    (simplicialUndercategoryHomEquiv (SSet.const c) Δ[n]).symm
      ⟨u, by
        apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
        apply Subtype.ext
        exact hX.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨ℓ, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv (SSet.const c) _).injective
    apply Subtype.ext
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    exact hX.hom_ext _ _
  · apply (simplicialUndercategoryHomEquiv p Δ[n]).injective
    apply Subtype.ext
    exact hX.hom_ext _ _

/-! ### Part 1: Positive witness on `q = 𝟙 Δ[1]` -/

private theorem innerFibration_id_deltaOne : InnerFibration (𝟙 (Δ[1] : SSet.{0})) := by
  rw [innerFibration_iff]
  exact MorphismProperty.rlp_of_isIso _ _

private theorem isCartesianEdge_id_deltaOne (e : (Δ[1] : SSet.{0}) ⟶ Δ[1]) :
    IsCartesianEdge (𝟙 (Δ[1] : SSet.{0})) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d c sq _
  refine CommSq.HasLift.mk' ⟨c, ?_, Category.comp_id c⟩
  have hw := sq.w
  rw [Category.comp_id] at hw
  exact hw.symm

private theorem isCocartesianEdge_id_deltaOne (e : (Δ[1] : SSet.{0}) ⟶ Δ[1]) :
    IsCocartesianEdge (𝟙 (Δ[1] : SSet.{0})) e := by
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn]
  intro n d c sq _
  refine CommSq.HasLift.mk' ⟨c, ?_, Category.comp_id c⟩
  have hw := sq.w
  rw [Category.comp_id] at hw
  exact hw.symm

private theorem isCartesianFibration_id_deltaOne :
    IsCartesianFibration (𝟙 (Δ[1] : SSet.{0})) := by
  refine ⟨innerFibration_id_deltaOne,
    fun f y hy ↦ ⟨f, ?_, Category.comp_id f, isCartesianEdge_id_deltaOne f⟩⟩
  rw [Category.comp_id] at hy
  exact hy.symm

/-- Positive witness for HTT Lemma 5.2.3.1 on `q = 𝟙 Δ[1]` and `P = snd Δ[0] Δ[1]`. -/
example :
    let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
    trivialKanFibrations
      (simplicialUndercategoryFiberOneRestrict (q := 𝟙 (Δ[1] : SSet.{0}))
        (snd (Δ[0] : SSet.{0}) Δ[1])) := by
  let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  exact trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne
    (q := 𝟙 (Δ[1] : SSet.{0})) (snd (Δ[0] : SSet.{0}) Δ[1])
    (fun _ ↦ isCocartesianEdge_id_deltaOne _)

/-- Positive witness for HTT Lemma 5.2.3.2 (1) & (2) on `q = 𝟙 Δ[1]` with the nondegenerate edge
`𝟙 Δ[1] : 0 → 1`: lifting the terminal object of `(Δ[1])_{0/}` yields an `r`-Cartesian edge in
`(Δ[1])_{0/}` over `𝟙 Δ[1]`. -/
example :
    let r := simplicialUndercategoryProjection v0
    ∃ fBar : (Δ[1] : SSet.{0}) ⟶ simplicialUndercategory v0,
      fBar ≫ r = 𝟙 (Δ[1] : SSet.{0}) ∧ IsCartesianEdge r fBar := by
  let : InnerFibration (𝟙 (Δ[1] : SSet.{0})) := innerFibration_id_deltaOne
  have hp : v0 ≫ 𝟙 (Δ[1] : SSet.{0}) = v0 := Category.comp_id _
  let dBar : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory v0 :=
    (simplicialUndercategoryHomEquiv v0 Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 0).hom, by
        rw [simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j; fin_cases j; rfl⟩
  have hdBar : dBar ≫ simplicialUndercategoryProjection v0 = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1] := by
    rw [simplicialUndercategoryProjection_homEquiv, Category.comp_id]
    dsimp only [dBar]
    rw [Equiv.apply_symm_apply, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  obtain ⟨fBar, _, hfBar_r⟩ := exists_simplicialUndercategory_lift_of_isCartesianEdge
    (q := 𝟙 (Δ[1] : SSet.{0})) v0 hp (isCartesianEdge_id_deltaOne (𝟙 Δ[1])) dBar hdBar
  exact ⟨fBar, hfBar_r, isCartesianEdge_simplicialUndercategoryProjection_of_isCartesianEdge
    (q := 𝟙 (Δ[1] : SSet.{0})) v0 hp (by rw [hfBar_r]; exact isCartesianEdge_id_deltaOne _)⟩

/-- Positive witness for HTT Lemma 5.2.3.3 on `q = 𝟙 Δ[1]` with the nondegenerate edge
`𝟙 Δ[1] : 0 → 1`. -/
example :
    let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
    let f := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    trivialKanFibrations
        (LeanFormalizations.Quasicategories.KanHomotopyCategory.edgeTargetEvaluation
          (simplicialUndercategoryProjection v0) f) ∧
      IsIso ((leftFibrationTransport (simplicialUndercategoryProjection v0)
        (isLeftFibration_simplicialUndercategoryProjection v0)).map
          (SSet.HomotopyCategory.homMk f)) := by
  let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (𝟙 (Δ[1] : SSet.{0})) := innerFibration_id_deltaOne
  dsimp only
  let f := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
  have hp : v0 ≫ 𝟙 (Δ[1] : SSet.{0}) = v0 := Category.comp_id _
  have hf : IsCartesianEdge (𝟙 (Δ[1] : SSet.{0})) (SSet.yonedaEquiv.symm f.edge) :=
    isCartesianEdge_id_deltaOne _
  exact ⟨trivialKanFibrations_edgeTargetEvaluation_simplicialUndercategory
      (q := 𝟙 (Δ[1] : SSet.{0})) v0 hp f hf,
    isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge
      (q := 𝟙 (Δ[1] : SSet.{0})) v0 hp f hf⟩

/-- Positive witness for HTT Lemma 5.2.3.4 and `isColimitDiagram_of_cocartesianNatTrans` on
`q = 𝟙 Δ[1]`: the unique cone over the empty diagram `⊥_ SSet` in `q⁻¹{0}` is a colimit diagram
whose image in `Δ[1]` (via `ιC`) and in `q⁻¹{1}` (via the coCartesian transport `f`) are both
colimit diagrams. -/
example :
    ∃ (pBar : simplicialJoin (⊥_ SSet.{0}) (Δ[0] : SSet.{0}) ⟶ pullback (𝟙 (Δ[1] : SSet.{0})) v0)
      (f : pullback (𝟙 (Δ[1] : SSet.{0})) v0 ⟶ pullback (𝟙 (Δ[1] : SSet.{0})) v1),
      IsColimitDiagram pBar ∧
      IsColimitDiagram (pBar ≫ pullback.fst (𝟙 (Δ[1] : SSet.{0})) v0) ∧
      IsColimitDiagram (pBar ≫ f) := by
  let h0 : IsTerminal (pullback (𝟙 (Δ[1] : SSet.{0})) v0) :=
    stdSimplex.isTerminalObj₀.ofIso
      { hom := pullback.lift v0 (𝟙 Δ[0]) (Category.comp_id v0)
        inv := pullback.snd (𝟙 Δ[1]) v0
        hom_inv_id := pullback.lift_snd _ _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition,
              Category.comp_id]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let pBar : simplicialJoin (⊥_ SSet.{0}) (Δ[0] : SSet.{0}) ⟶ pullback (𝟙 (Δ[1] : SSet.{0})) v0 :=
    h0.from _
  let f : pullback (𝟙 (Δ[1] : SSet.{0})) v0 ⟶ pullback (𝟙 (Δ[1] : SSet.{0})) v1 :=
    pullback.lift (pullback.snd _ _ ≫ v1) (pullback.snd _ _) (by rw [Category.comp_id])
  let F : pullback (𝟙 (Δ[1] : SSet.{0})) v0 ⊗ (Δ[1] : SSet.{0}) ⟶ Δ[1] := snd _ Δ[1]
  have hpBar : IsColimitDiagram pBar := isColimitDiagram_of_isTerminal h0 pBar
  have hF₀ : SSet.ι₀ ≫ F = pullback.fst (𝟙 (Δ[1] : SSet.{0})) v0 := by
    rw [SSet.ι₀_snd]
    have hcond := (pullback.condition (f := 𝟙 (Δ[1] : SSet.{0})) (g := v0)).symm
    rw [Category.comp_id] at hcond
    rw [← hcond, SSet.comp_const]
  have hF₁ : SSet.ι₁ ≫ F = f ≫ pullback.fst (𝟙 (Δ[1] : SSet.{0})) v1 := by
    rw [SSet.ι₁_snd, pullback.lift_fst, SSet.comp_const]
  refine ⟨pBar, f, hpBar,
    isCartesianFibration_id_deltaOne.isColimitDiagram_comp_fiberZeroInclusion pBar hpBar,
    isCartesianFibration_id_deltaOne.isColimitDiagram_of_cocartesianNatTrans f F hF₀ hF₁
      (fun _ ↦ isCocartesianEdge_id_deltaOne _) pBar hpBar⟩

/-! ### Part 2: Negative control — `IsCartesianFibration` is necessary in HTT Lemma 5.2.3.4 -/

/-- The discrete two-point simplicial set `{false, true}`. -/
private abbrev discreteBool : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The projection `q : discreteBool ⟶ Δ[1]` sending `false ↦ 0` and `true ↦ 1`. -/
private def discreteBoolToDeltaOne : discreteBool ⟶ (Δ[1] : SSet.{0}) where
  app n := TypeCat.ofHom fun b ↦
    match b with
    | true => stdSimplex.const 1 1 n
    | false => stdSimplex.const 1 0 n
  naturality _ _ _ := by
    ext b
    cases b <;> rfl

/-- The two vertices `false` and `true` of `discreteBool`. -/
private def boolVertex (b : Bool) : (Δ[0] : SSet.{0}) ⟶ discreteBool :=
  SSet.yonedaEquiv.symm b

private theorem boolVertex_comp_discreteBoolToDeltaOne_false :
    boolVertex false ≫ discreteBoolToDeltaOne = v0 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, boolVertex, Equiv.apply_symm_apply, v0, SSet.yonedaEquiv_const]
  rfl

private theorem boolVertex_comp_discreteBoolToDeltaOne_true :
    boolVertex true ≫ discreteBoolToDeltaOne = v1 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, boolVertex, Equiv.apply_symm_apply, v1, SSet.yonedaEquiv_const]
  rfl

private theorem eq_false_of_discreteBoolToDeltaOne_eq_zero {k : SimplexCategoryᵒᵖ} (b : Bool)
    (hb : discreteBoolToDeltaOne.app k b = stdSimplex.const 1 0 k) : b = false := by
  cases b with
  | false => rfl
  | true =>
    have h := congrArg (fun s : (Δ[1] : SSet.{0}).obj k ↦ stdSimplex.asOrderHom s 0) hb
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h)

/-- Every map `e : Δ[1] ⟶ discreteBool` has the same source and target vertex, so no edge goes
from `false` to `true`. -/
private theorem no_edge_false_to_true (e : (Δ[1] : SSet.{0}) ⟶ discreteBool)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = boolVertex false)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ e = boolVertex true) : False := by
  have hsrc : SSet.yonedaEquiv e = false := by
    have h := congrArg SSet.yonedaEquiv h0
    rw [stdSimplex.yonedaEquiv_δ_comp, boolVertex, Equiv.apply_symm_apply] at h
    exact h
  have htgt : SSet.yonedaEquiv e = true := by
    have h := congrArg SSet.yonedaEquiv h1
    rw [stdSimplex.yonedaEquiv_δ_comp, boolVertex, Equiv.apply_symm_apply] at h
    exact h
  exact Bool.false_ne_true (hsrc.symm.trans htgt)

/-- `discreteBoolToDeltaOne : discreteBool ⟶ Δ[1]` is an inner fibration: every inner horn
`Λ[m + 2, i] ⟶ discreteBool` is constant on the Boolean value of its `i`-th vertex. -/
private theorem innerFibration_discreteBoolToDeltaOne :
    InnerFibration discreteBoolToDeltaOne := by
  refine ⟨fun {A B} j hj ↦ ?_⟩
  cases hj with
  | @intro m i h0 h1 =>
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hvi : stdSimplex.const (m + 2) i (op ⦋0⦌) ∈ (horn (m + 2) i).obj (op ⦋0⦌) := by
    rw [SSet.horn_obj, Set.mem_ofPred_eq]
    intro h
    have hm : (0 : Fin (m + 3)) ∈
        Set.range (stdSimplex.asOrderHom (stdSimplex.const (m + 2) i (op ⦋0⦌))) ∪ {i} :=
      h ▸ Set.mem_univ 0
    rcases hm with ⟨_, h0i⟩ | h0i
    · exact h0.ne' h0i
    · exact h0.ne h0i
  let b : Bool := f.app (op ⦋0⦌) ⟨stdSimplex.const (m + 2) i (op ⦋0⦌), hvi⟩
  let ℓ : (Δ[m + 2] : SSet.{0}) ⟶ discreteBool := SSet.const b
  have hf_const : ∀ (k : SimplexCategoryᵒᵖ) (x : (Λ[m + 2, i] : SSet.{0}).obj k),
      f.app k x = b := by
    intro k x
    have hv_eq : ∀ (r : Fin (m + 3))
        (hr : stdSimplex.const (m + 2) r (op ⦋0⦌) ∈ (horn (m + 2) i).obj (op ⦋0⦌)),
        f.app (op ⦋0⦌) ⟨stdSimplex.const (m + 2) r (op ⦋0⦌), hr⟩ = b := by
      intro r hr
      by_cases hri : r ≤ i
      · let e : (Δ[m + 2] : SSet.{0}) _⦋1⦌ := stdSimplex.edge (m + 2) r i hri
        have he : e ∈ (horn (m + 2) i).obj (op ⦋1⦌) := by
          rw [SSet.horn_obj, Set.mem_ofPred_eq]
          intro h
          have hm : Fin.last (m + 2) ∈ Set.range (stdSimplex.asOrderHom e) ∪ {i} :=
            h ▸ Set.mem_univ _
          rcases hm with ⟨t, ht⟩ | hlast
          · fin_cases t
            · exact (lt_of_le_of_lt hri h1).ne ht
            · exact h1.ne ht
          · exact h1.ne' hlast
        have h1' := NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op ⟨e, he⟩
        have h0' := NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op ⟨e, he⟩
        have e1 : ((horn (m + 2) i).toSSet.map (SimplexCategory.δ (1 : Fin 2)).op) ⟨e, he⟩ =
            ⟨stdSimplex.const (m + 2) r (op ⦋0⦌), hr⟩ := by
          apply Subtype.ext; ext t; fin_cases t; rfl
        have e0 : ((horn (m + 2) i).toSSet.map (SimplexCategory.δ (0 : Fin 2)).op) ⟨e, he⟩ =
            ⟨stdSimplex.const (m + 2) i (op ⦋0⦌), hvi⟩ := by
          apply Subtype.ext; ext t; fin_cases t; rfl
        rw [e1] at h1'; rw [e0] at h0'
        exact h1'.trans h0'.symm
      · have hir : i ≤ r := le_of_not_ge hri
        let e : (Δ[m + 2] : SSet.{0}) _⦋1⦌ := stdSimplex.edge (m + 2) i r hir
        have he : e ∈ (horn (m + 2) i).obj (op ⦋1⦌) := by
          rw [SSet.horn_obj, Set.mem_ofPred_eq]
          intro h
          have hm : (0 : Fin (m + 3)) ∈ Set.range (stdSimplex.asOrderHom e) ∪ {i} :=
            h ▸ Set.mem_univ _
          rcases hm with ⟨t, ht⟩ | hzero
          · fin_cases t
            · exact h0.ne' ht
            · exact (lt_of_lt_of_le h0 hir).ne' ht
          · exact h0.ne hzero
        have h1' := NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op ⟨e, he⟩
        have h0' := NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op ⟨e, he⟩
        have e1 : ((horn (m + 2) i).toSSet.map (SimplexCategory.δ (1 : Fin 2)).op) ⟨e, he⟩ =
            ⟨stdSimplex.const (m + 2) i (op ⦋0⦌), hvi⟩ := by
          apply Subtype.ext; ext t; fin_cases t; rfl
        have e0 : ((horn (m + 2) i).toSSet.map (SimplexCategory.δ (0 : Fin 2)).op) ⟨e, he⟩ =
            ⟨stdSimplex.const (m + 2) r (op ⦋0⦌), hr⟩ := by
          apply Subtype.ext; ext t; fin_cases t; rfl
        rw [e1] at h1'; rw [e0] at h0'
        exact h0'.trans h1'.symm
    let pt : (⦋0⦌ : SimplexCategory) ⟶ k.unop :=
      SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
    have hnat := NatTrans.naturality_apply f pt.op x
    have hx0 : ((horn (m + 2) i).toSSet.map pt.op) x =
        ⟨stdSimplex.const (m + 2) (stdSimplex.asOrderHom x.1 0) (op ⦋0⦌),
          ((horn (m + 2) i).toSSet.map pt.op x).2⟩ := by
      apply Subtype.ext; ext t; fin_cases t; rfl
    rw [hx0] at hnat
    exact hnat.symm.trans (hv_eq (stdSimplex.asOrderHom x.1 0) _)
  refine CommSq.HasLift.mk' ⟨ℓ, ?_, ?_⟩
  · ext k x
    exact (hf_const k x).symm
  · ext k x
    obtain ⟨k⟩ := k
    apply stdSimplex.ext
    intro t
    let vt : (⦋0⦌ : SimplexCategory) ⟶ k :=
      SimplexCategory.Hom.mk ⟨fun _ ↦ t, fun _ _ _ ↦ le_rfl⟩
    let r : Fin (m + 3) := stdSimplex.asOrderHom x t
    have hr : stdSimplex.const (m + 2) r (op ⦋0⦌) ∈ (horn (m + 2) i).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj, Set.mem_ofPred_eq]
      intro h
      by_cases h0r : r = 0
      · have hm : Fin.last (m + 2) ∈
            Set.range (stdSimplex.asOrderHom (stdSimplex.const (m + 2) r (op ⦋0⦌))) ∪ {i} :=
          h ▸ Set.mem_univ _
        rcases hm with ⟨_, hlast⟩ | hlast
        · exact (lt_trans h0 h1).ne (h0r ▸ hlast)
        · exact h1.ne' hlast
      · have hm : (0 : Fin (m + 3)) ∈
            Set.range (stdSimplex.asOrderHom (stdSimplex.const (m + 2) r (op ⦋0⦌))) ∪ {i} :=
          h ▸ Set.mem_univ _
        rcases hm with ⟨_, hzero⟩ | hzero
        · exact h0r hzero
        · exact h0.ne hzero
    have hgw := congrArg (fun u : (Λ[m + 2, i] : SSet.{0}) ⟶ Δ[1] ↦
      u.app (op ⦋0⦌) ⟨stdSimplex.const (m + 2) r (op ⦋0⦌), hr⟩) sq.w
    have hgnat := NatTrans.naturality_apply g vt.op x
    have hxv : (Δ[m + 2] : SSet.{0}).map vt.op x = stdSimplex.const (m + 2) r (op ⦋0⦌) := by
      ext s; fin_cases s; rfl
    rw [hxv] at hgnat
    have hval := congrArg (fun s : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ stdSimplex.asOrderHom s 0)
      (hgnat.symm.trans hgw.symm)
    have hfb := hf_const (op ⦋0⦌) ⟨stdSimplex.const (m + 2) r (op ⦋0⦌), hr⟩
    cases hb : b with
    | false =>
      have hl : (stdSimplex.asOrderHom ((ℓ ≫ discreteBoolToDeltaOne).app (op k) x)) t = 0 := by
        simp only [ℓ, SSet.const_comp, discreteBoolToDeltaOne, hb]
        rfl
      have hr' : (stdSimplex.asOrderHom (g.app (op k) x)) t = 0 := by
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, discreteBoolToDeltaOne,
          hfb, hb] at hval
        exact hval
      exact hl.trans hr'.symm
    | true =>
      have hl : (stdSimplex.asOrderHom ((ℓ ≫ discreteBoolToDeltaOne).app (op k) x)) t = 1 := by
        simp only [ℓ, SSet.const_comp, discreteBoolToDeltaOne, hb]
        rfl
      have hr' : (stdSimplex.asOrderHom (g.app (op k) x)) t = 1 := by
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, discreteBoolToDeltaOne,
          hfb, hb] at hval
        exact hval
      exact hl.trans hr'.symm

/-- Negative control for HTT Lemma 5.2.3.4: `discreteBoolToDeltaOne : discreteBool ⟶ Δ[1]` is an
inner fibration that is **not** a Cartesian fibration, its fiber `q⁻¹{0}` has a colimit diagram
`pBar : (⊥_ SSet) ⋆ Δ[0] ⟶ q⁻¹{0}`, and the fiber inclusion `q⁻¹{0} ↪ discreteBool` fails to
preserve that colimit. -/
example :
    ∃ (pBar : simplicialJoin (⊥_ SSet.{0}) (Δ[0] : SSet.{0}) ⟶
        pullback discreteBoolToDeltaOne v0),
      InnerFibration discreteBoolToDeltaOne ∧
      ¬ IsCartesianFibration discreteBoolToDeltaOne ∧
      IsColimitDiagram pBar ∧
      ¬ IsColimitDiagram (pBar ≫ pullback.fst discreteBoolToDeltaOne v0) := by
  have hNotCart : ¬ IsCartesianFibration discreteBoolToDeltaOne := by
    intro hq
    have ht : boolVertex true ≫ discreteBoolToDeltaOne = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1] := by
      rw [Category.comp_id, stdSimplex.δ_zero_eq_const,
        boolVertex_comp_discreteBoolToDeltaOne_true]
    obtain ⟨f, hf_tgt, hf_q, _⟩ := hq.2 (𝟙 Δ[1]) (boolVertex true) ht
    have hf_src : stdSimplex.δ (1 : Fin 2) ≫ f = boolVertex false := by
      have hq0 : (stdSimplex.δ (1 : Fin 2) ≫ f) ≫ discreteBoolToDeltaOne = v0 := by
        rw [Category.assoc, hf_q, Category.comp_id, stdSimplex.δ_one_eq_const]
      have hval := congrArg SSet.yonedaEquiv hq0
      rw [SSet.yonedaEquiv_comp, v0, SSet.yonedaEquiv_const] at hval
      apply SSet.yonedaEquiv.injective
      rw [boolVertex, Equiv.apply_symm_apply]
      exact eq_false_of_discreteBoolToDeltaOne_eq_zero _ hval
    exact no_edge_false_to_true f hf_src hf_tgt
  let F0 := pullback discreteBoolToDeltaOne v0
  have hF0_term : IsTerminal F0 := by
    refine IsTerminal.ofUniqueHom
      (fun X ↦ pullback.lift
        (stdSimplex.isTerminalObj₀.from X ≫ boolVertex false)
        (stdSimplex.isTerminalObj₀.from X)
        (by rw [Category.assoc, boolVertex_comp_discreteBoolToDeltaOne_false, SSet.comp_const]))
      (fun X g ↦ ?_)
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      ext n x
      have hcond := congrArg (fun h : X ⟶ Δ[1] ↦ h.app n x)
        (congrArg (g ≫ ·) (pullback.condition (f := discreteBoolToDeltaOne) (g := v0)))
      change discreteBoolToDeltaOne.app n ((g ≫ pullback.fst discreteBoolToDeltaOne v0).app n x) =
        stdSimplex.const 1 0 n at hcond
      exact eq_false_of_discreteBoolToDeltaOne_eq_zero _ hcond
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let pBar : simplicialJoin (⊥_ SSet.{0}) (Δ[0] : SSet.{0}) ⟶ F0 := hF0_term.from _
  have hpBar : IsColimitDiagram pBar := isColimitDiagram_of_isTerminal hF0_term pBar
  have hNotColim : ¬ IsColimitDiagram (pBar ≫ pullback.fst discreteBoolToDeltaOne v0) := by
    intro hColim
    rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations,
      trivialKanFibrations_iff] at hColim
    let pM := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ pBar ≫ pullback.fst discreteBoolToDeltaOne v0
    let cM := (simplicialUndercategoryVertexEquiv pM).symm ⟨pBar ≫ pullback.fst _ _, rfl⟩
    let : IsIso (simplicialJoinInr (⊥_ SSet.{0}) (Δ[0] : SSet.{0})) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Δ[0]
    let dTrue : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory pM :=
      (simplicialUndercategoryHomEquiv pM Δ[0]).symm
        ⟨(asIso (simplicialJoinInr (⊥_ SSet.{0}) (Δ[0] : SSet.{0}))).inv ≫ boolVertex true,
          initial.hom_ext _ _⟩
    have hBot : IsInitial ((boundary 0 : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) :=
      (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).ofIso
        (Subcomplex.eqToIso SSet.boundary_zero.symm)
    have hLift := (hColim 0).sq_hasLift
      (CommSq.mk (f := hBot.to _)
        (g := (boundary 0 : (Δ[0] : SSet.{0}).Subcomplex).ι)
        (h := simplicialUndercategoryProjection (SSet.const cM))
        (i := dTrue) (hBot.hom_ext _ _))
    obtain ⟨ℓ⟩ := hLift.exists_lift
    let u : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ simplicialUndercategory pM :=
      (simplicialUndercategoryHomEquiv (SSet.const cM) Δ[0] ℓ.l).val
    have hu_inl : simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ u = SSet.const cM :=
      (simplicialUndercategoryHomEquiv (SSet.const cM) Δ[0] ℓ.l).property
    have hu_inr : simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ u = dTrue := by
      have h := ℓ.fac_right
      rw [simplicialUndercategoryProjection_homEquiv] at h
      exact h
    let e : (Δ[1] : SSet.{0}) ⟶ discreteBool :=
      (simplicialJoinStdIso 0 0).inv ≫ u ≫ simplicialUndercategoryProjection pM
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ e = boolVertex false := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j; fin_cases j; rfl
      dsimp only [e]
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, reassoc_of% hu_inl]
      have hproj : SSet.const cM ≫ simplicialUndercategoryProjection pM =
          simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ pBar ≫ pullback.fst discreteBoolToDeltaOne v0 := by
        rw [simplicialUndercategoryProjection_homEquiv]
        have hc : SSet.const cM = (simplicialUndercategoryHomEquiv pM Δ[0]).symm
            ⟨pBar ≫ pullback.fst discreteBoolToDeltaOne v0, rfl⟩ := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          exact simplicialUndercategoryVertexEquiv_symm_apply pM _
        rw [hc, Equiv.apply_symm_apply]
      rw [hproj]
      have hcond : (simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ pBar ≫
          pullback.fst discreteBoolToDeltaOne v0) ≫ discreteBoolToDeltaOne = v0 := by
        rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          SSet.comp_const]
      have hval := congrArg SSet.yonedaEquiv hcond
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hval
      apply SSet.yonedaEquiv.injective
      rw [boolVertex, Equiv.apply_symm_apply]
      exact eq_false_of_discreteBoolToDeltaOne_eq_zero _ hval
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ e = boolVertex true := by
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j; fin_cases j; rfl
      dsimp only [e]
      rw [← Category.assoc, ← Category.assoc, h0, Category.assoc, reassoc_of% hu_inr]
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [dTrue]
      rw [Equiv.apply_symm_apply, ← Category.assoc, asIso_inv, IsIso.hom_inv_id, Category.id_comp]
    exact no_edge_false_to_true e hsrc htgt
  exact ⟨pBar, innerFibration_discreteBoolToDeltaOne, hNotCart, hpBar, hNotColim⟩

end

end AdjointColimitLemmasExamples
