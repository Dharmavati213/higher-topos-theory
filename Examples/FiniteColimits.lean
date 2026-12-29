module

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
Concrete witnesses and genuine negative controls for **HTT Corollaries 4.4.2.4 and 4.4.2.5**
(`HigherToposTheory.Chapter4.FiniteColimits`):

1. **Positive witness (Corollary 4.4.2.4):** `Δ[0]` has an initial object and admits pushouts,
   hence admits all finite colimits (`admitsFiniteColimits_deltaZero`).
2. **Positive witness (Corollary 4.4.2.5):** `𝟙 Δ[0]` preserves initial objects and pushouts,
   hence preserves all finite colimits (`preservesFiniteColimits_id_deltaZero`).
3. **Negative control 1 (Corollary 4.4.2.4 — pushouts without an initial object):**
   The empty ∞-category `E := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)` vacuously admits pushouts,
   has no initial object, and fails to admit all finite colimits.
4. **Negative control 2 (Corollary 4.4.2.4 — initial object without pushouts):**
   The nerve of the walking span `nerve SpanIdx.{u}` has an initial object (`.mid`), fails to
   admit pushouts (the identity span `Λ[2, 0] ⟶ nerve SpanIdx.{u}` has no cone), and fails to
   admit all finite colimits.
5. **Negative control 3 (Corollary 4.4.2.5 — preserves pushouts without preserving initial
   objects):** The final-vertex inclusion `δ 0 : Δ[0] ⟶ Δ[1]` preserves all pushouts (every
   undercategory of a constant diagram at `1 ∈ Δ[1]` is terminal), fails to preserve initial
   objects (`1` is not initial in `Δ[1]`), and therefore fails to preserve finite colimits.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace FiniteColimitsExamples

noncomputable section

/-- Helper: any vertex of a simplicial set whose `n`-simplices are all subsingleton and nonempty is
strongly initial. -/
private theorem isInitial_of_unique (X : SSet.{u}) (hU : ∀ n, Nonempty (Unique (X.obj n)))
    (x : X _⦋0⦌) : IsInitial X x := by
  have hSub : ∀ n, Subsingleton (X.op.obj n) := fun n ↦ by
    obtain ⟨h⟩ := hU n
    refine ⟨fun a b ↦ ?_⟩
    exact SSet.opObjEquiv.injective (h.uniq _ |>.trans (h.uniq _).symm)
  intro n f hf
  refine ⟨{ app := fun m ↦ TypeCat.ofHom fun _ ↦
              SSet.opObjEquiv.symm (Classical.choice (hU m)).default
            naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
              (hSub _).elim _ _ }, ?_⟩
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro s
  exact (hSub _).elim _ _

/-- Helper: for any `p : K ⟶ Δ[0]`, every simplex set `(simplicialUndercategory p).obj n` is
uniquely inhabited. -/
private theorem unique_simplicialUndercategory_deltaZero {K : SSet.{u}} (p : K ⟶ (Δ[0] : SSet.{u}))
    (n : SimplexCategoryᵒᵖ) : Nonempty (Unique ((simplicialUndercategory p).obj n)) := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n
  let e := SSet.yonedaEquiv.symm.trans (simplicialUndercategoryHomEquiv p (Δ[n] : SSet.{u}))
  have hterm : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
  exact ⟨{ default := e.symm ⟨hterm.from _, hterm.hom_ext _ _⟩
           uniq := fun a ↦ by
             apply e.injective
             apply Subtype.ext
             exact hterm.hom_ext _ _ }⟩

/-- **Positive witness 1 (HTT Corollary 4.4.2.4):** `Δ[0]` has an initial object, admits pushouts,
and therefore admits all finite colimits. -/
theorem admitsFiniteColimits_deltaZero : AdmitsFiniteColimits (Δ[0] : SSet.{u}) := by
  rw [admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts]
  have hterm : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
  constructor
  · refine ⟨SSet.stdSimplex.obj₀Equiv.symm 0, isInitial_of_unique (Δ[0] : SSet.{u}) (fun n ↦ ?_) _⟩
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n
    exact ⟨{ default := SSet.yonedaEquiv (hterm.from (Δ[n] : SSet.{u}))
             uniq := fun a ↦ by
               apply SSet.yonedaEquiv.symm.injective
               exact hterm.hom_ext _ _ }⟩
  · intro p
    refine ⟨hterm.from _, hterm.hom_ext _ _, ?_⟩
    have hc : IsColimitDiagram (hterm.from (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}))) ↔
        IsInfinityColimit p ((simplicialUndercategoryVertexEquiv p).symm
          ⟨hterm.from _, hterm.hom_ext _ _⟩) := by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    rw [hc]
    exact isInitial_of_unique _ (unique_simplicialUndercategory_deltaZero p) _

/-- **Positive witness 2 (HTT Corollary 4.4.2.5):** `𝟙 Δ[0]` preserves initial objects and
pushouts, and therefore preserves all finite colimits. -/
theorem preservesFiniteColimits_id_deltaZero :
    PreservesFiniteColimits (𝟙 (Δ[0] : SSet.{u})) := by
  rw [preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    admitsFiniteColimits_deltaZero]
  exact ⟨fun x hx ↦ hx, fun pBar hpBar ↦ by simpa using hpBar⟩

/-! ### Negative control 1 (HTT Corollary 4.4.2.4): pushouts without an initial object -/

private abbrev EmptySSet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)

private instance quasicategory_emptySSet : (EmptySSet.{u}).Quasicategory := by
  refine ⟨fun n i σ₀ h0 hn ↦ ?_⟩
  have hv : (SSet.horn (n + 2) i : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
      rw [SSet.horn_obj]
      refine (Set.ne_univ_iff_exists_notMem _).2 ⟨Fin.last (n + 2), ?_⟩
      rintro (⟨k, hk⟩ | hlast)
      · have h0' : (0 : Fin (n + 3)) = Fin.last (n + 2) := by
          simp [SSet.stdSimplex.asOrderHom, SSet.stdSimplex.obj₀Equiv] at hk
        have hpos : (0 : Fin (n + 3)) < Fin.last (n + 2) := lt_trans h0 hn
        rw [h0'] at hpos
        exact lt_irrefl _ hpos
      · have heq : Fin.last (n + 2) = i := hlast
        rw [heq] at hn
        exact lt_irrefl _ hn⟩
  exact False.elim (σ₀.app (op ⦋0⦌) hv).property

/-- Negative control 1a: the empty ∞-category vacuously admits pushouts. -/
theorem admitsPushouts_emptySSet : AdmitsPushouts EmptySSet.{u} := by
  intro p
  have hv : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
      rw [SSet.horn_obj]
      refine (Set.ne_univ_iff_exists_notMem _).2 ⟨1, ?_⟩
      rintro (⟨k, hk⟩ | h1)
      · simp [SSet.stdSimplex.asOrderHom, SSet.stdSimplex.obj₀Equiv] at hk
      · exact absurd (show (1 : Fin 3) = 0 from h1) (by decide)⟩
  exact False.elim (p.app (op ⦋0⦌) hv).property

/-- Negative control 1b: the empty ∞-category has no initial object. -/
theorem not_hasInitialObject_emptySSet : ¬ HasInitialObject EmptySSet.{u} := by
  rintro ⟨⟨_, hx⟩, _⟩
  exact hx

/-- Negative control 1c: consequently, the empty ∞-category does not admit all finite colimits. -/
theorem not_admitsFiniteColimits_emptySSet : ¬ AdmitsFiniteColimits EmptySSet.{u} := by
  rw [admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts]
  exact fun h ↦ not_hasInitialObject_emptySSet h.1

/-! ### Negative control 2 (HTT Corollary 4.4.2.4): initial object without pushouts -/

/-- Negative control 2a: `nerve SpanIdx` has an initial object (`.mid`). -/
theorem hasInitialObject_nerveSpanIdx : HasInitialObject (nerve SpanIdx.{u}) := by
  rw [hasInitialObject_iff_exists_isHInitial]
  refine ⟨nerveEquiv.symm SpanIdx.mid, ?_⟩
  exact SimplicialMap.isHInitial_nerve_of_forall_le fun b ↦ Or.inr rfl

/-- Negative control 2b: `nerve SpanIdx` does not admit pushouts. -/
theorem not_admitsPushouts_nerveSpanIdx : ¬ AdmitsPushouts (nerve SpanIdx.{u}) := by
  intro hPush
  let p : (Λ[2, 0] : SSet.{u}) ⟶ nerve SpanIdx.{u} := nerveSpanIsoHorn20.inv
  obtain ⟨pBar, hpBar, _⟩ := hPush p
  -- Pull `pBar` back to the concrete join `Λ[2, 0] ⋆ Δ[0]`.
  let G : concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u} :=
    inv (concreteJoinComparison (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) ≫ pBar
  have hGl : concreteJoinInl ≫ G = p := by
    dsimp only [G]
    rw [← Category.assoc, concreteJoinInl_comp_inv, hpBar]
  let y₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
    nerveSpanIsoHorn20.hom.app (op ⦋0⦌) (nerveEquiv.symm SpanIdx.left)
  let v₂ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
    nerveSpanIsoHorn20.hom.app (op ⦋0⦌) (nerveEquiv.symm SpanIdx.right)
  -- Mixed 1-simplices from `v₁` and `v₂` to the cone vertex `y₀`.
  let e₁ : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) _⦋1⦌ :=
    ⟨.mixed 0 0, rfl, (v₁, y₀)⟩
  let e₂ : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) _⦋1⦌ :=
    ⟨.mixed 0 0, rfl, (v₂, y₀)⟩
  let m₁ : ComposableArrows SpanIdx.{u} 1 := G.app (op ⦋1⦌) e₁
  let m₂ : ComposableArrows SpanIdx.{u} 1 := G.app (op ⦋1⦌) e₂
  -- Compute the source and target vertices of `m₁` and `m₂`.
  have hsrc₁ : m₁.obj 0 = SpanIdx.left := by
    have hnat := NatTrans.naturality_apply G (SimplexCategory.δ (1 : Fin 2)).op e₁
    have hface : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).map
        (SimplexCategory.δ (1 : Fin 2)).op e₁ = concreteJoinInl.app (op ⦋0⦌) v₁ := by
      have h1 := CutFamily.Simplex.restrict_inl_mixed (D := joinFamily (Λ[2, 0] : SSet.{u})
        (Δ[0] : SSet.{u})) (v₁, y₀) rfl
      have hδ : (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
          (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom := by
        ext i; fin_cases i; rfl
      change e₁.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom = _
      rw [hδ]
      refine h1.trans ?_
      change (⟨.leftOnly 0, rfl, (Λ[2, 0] : SSet.{u}).map (𝟙 ⦋0⦌).op v₁⟩ :
        (joinFamily (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).Simplex 0) = _
      rw [op_id, Functor.map_id_apply]
      rfl
    have h0 : (nerve SpanIdx.{u}).map (SimplexCategory.δ (1 : Fin 2)).op m₁ =
        nerveEquiv.symm SpanIdx.left := by
      dsimp only [m₁]
      rw [← hnat, hface]
      have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hGl (op ⦋0⦌)) v₁
      dsimp only [p, v₁] at hcomp ⊢
      refine hcomp.trans ?_
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app nerveSpanIsoHorn20.hom_inv_id (op ⦋0⦌)) _
    exact congrArg (fun c : ComposableArrows SpanIdx.{u} 0 ↦ c.obj 0) h0
  have hsrc₂ : m₂.obj 0 = SpanIdx.right := by
    have hnat := NatTrans.naturality_apply G (SimplexCategory.δ (1 : Fin 2)).op e₂
    have hface : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).map
        (SimplexCategory.δ (1 : Fin 2)).op e₂ = concreteJoinInl.app (op ⦋0⦌) v₂ := by
      have h1 := CutFamily.Simplex.restrict_inl_mixed (D := joinFamily (Λ[2, 0] : SSet.{u})
        (Δ[0] : SSet.{u})) (v₂, y₀) rfl
      have hδ : (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
          (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom := by
        ext i; fin_cases i; rfl
      change e₂.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom = _
      rw [hδ]
      refine h1.trans ?_
      change (⟨.leftOnly 0, rfl, (Λ[2, 0] : SSet.{u}).map (𝟙 ⦋0⦌).op v₂⟩ :
        (joinFamily (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).Simplex 0) = _
      rw [op_id, Functor.map_id_apply]
      rfl
    have h0 : (nerve SpanIdx.{u}).map (SimplexCategory.δ (1 : Fin 2)).op m₂ =
        nerveEquiv.symm SpanIdx.right := by
      dsimp only [m₂]
      rw [← hnat, hface]
      have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hGl (op ⦋0⦌)) v₂
      dsimp only [p, v₂] at hcomp ⊢
      refine hcomp.trans ?_
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app nerveSpanIsoHorn20.hom_inv_id (op ⦋0⦌)) _
    exact congrArg (fun c : ComposableArrows SpanIdx.{u} 0 ↦ c.obj 0) h0
  have htgt : m₁.obj 1 = m₂.obj 1 := by
    have hface₁ : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).map
        (SimplexCategory.δ (0 : Fin 2)).op e₁ = concreteJoinInr.app (op ⦋0⦌) y₀ := by
      have h1 := CutFamily.Simplex.restrict_inr_mixed (D := joinFamily (Λ[2, 0] : SSet.{u})
        (Δ[0] : SSet.{u})) (v₁, y₀) rfl
      have hδ : (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom := by
        ext i; fin_cases i; rfl
      change e₁.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom = _
      rw [hδ]
      refine h1.trans ?_
      change (⟨.rightOnly 0, rfl, (Δ[0] : SSet.{u}).map (𝟙 ⦋0⦌).op y₀⟩ :
        (joinFamily (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).Simplex 0) = _
      rw [op_id, Functor.map_id_apply]
      rfl
    have hface₂ : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).map
        (SimplexCategory.δ (0 : Fin 2)).op e₂ = concreteJoinInr.app (op ⦋0⦌) y₀ := by
      have h1 := CutFamily.Simplex.restrict_inr_mixed (D := joinFamily (Λ[2, 0] : SSet.{u})
        (Δ[0] : SSet.{u})) (v₂, y₀) rfl
      have hδ : (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom := by
        ext i; fin_cases i; rfl
      change e₂.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom = _
      rw [hδ]
      refine h1.trans ?_
      change (⟨.rightOnly 0, rfl, (Δ[0] : SSet.{u}).map (𝟙 ⦋0⦌).op y₀⟩ :
        (joinFamily (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).Simplex 0) = _
      rw [op_id, Functor.map_id_apply]
      rfl
    have heq : (nerve SpanIdx.{u}).map (SimplexCategory.δ (0 : Fin 2)).op m₁ =
        (nerve SpanIdx.{u}).map (SimplexCategory.δ (0 : Fin 2)).op m₂ := by
      dsimp only [m₁, m₂]
      rw [← NatTrans.naturality_apply G (SimplexCategory.δ (0 : Fin 2)).op e₁,
        ← NatTrans.naturality_apply G (SimplexCategory.δ (0 : Fin 2)).op e₂, hface₁, hface₂]
    exact congrArg (fun c : ComposableArrows SpanIdx.{u} 0 ↦ c.obj 0) heq
  have hle₁ : SpanIdx.le (m₁.obj 0) (m₁.obj 1) := (m₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).down.down
  have hle₂ : SpanIdx.le (m₂.obj 0) (m₂.obj 1) := (m₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).down.down
  rw [hsrc₁] at hle₁
  rw [hsrc₂, ← htgt] at hle₂
  rcases hle₁ with h1 | h
  · rcases hle₂ with h2 | h'
    · exact absurd (h1.trans h2.symm) (by decide)
    · cases h'
  · cases h

/-- Negative control 2c: consequently, `nerve SpanIdx` does not admit all finite colimits. -/
theorem not_admitsFiniteColimits_nerveSpanIdx : ¬ AdmitsFiniteColimits (nerve SpanIdx.{u}) := by
  rw [admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts]
  exact fun h ↦ not_admitsPushouts_nerveSpanIdx h.2

/-! ### Negative control 3 (HTT Corollary 4.4.2.5): preserves pushouts, not initial objects -/

/-- The final-vertex inclusion `δ 0 : Δ[0] ⟶ Δ[1]` sending `0 ↦ 1`. -/
abbrev finalVertexDeltaOne : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ 0

/-- Negative control 3a: `finalVertexDeltaOne : Δ[0] ⟶ Δ[1]` preserves all pushouts. -/
theorem preservesPushouts_finalVertexDeltaOne :
    PreservesPushouts finalVertexDeltaOne.{u} := by
  intro pBar _
  let p : (Λ[2, 0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
    simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ pBar
  have hUnique : ∀ n, Nonempty (Unique ((simplicialUndercategory (p ≫ finalVertexDeltaOne.{u})).obj n)) := by
    intro n
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n
    let e := SSet.yonedaEquiv.symm.trans
      (simplicialUndercategoryHomEquiv (p ≫ finalVertexDeltaOne.{u}) (Δ[n] : SSet.{u}))
    have hterm : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
    have hconst : simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        (hterm.from _ ≫ finalVertexDeltaOne.{u}) = p ≫ finalVertexDeltaOne.{u} := by
      rw [← Category.assoc]
      exact congrArg (· ≫ finalVertexDeltaOne.{u}) (hterm.hom_ext _ _)
    refine ⟨
      { default := e.symm ⟨hterm.from _ ≫ finalVertexDeltaOne.{u}, hconst⟩
        uniq := fun a ↦ by
          apply e.injective
          apply Subtype.ext
          -- Pull `e a` back along `inv (concreteJoinComparison _ _)` and check every simplex
          -- maps to the constant simplex at `1 : Fin 2`.
          let F : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
            (e a).val
          have hFl : simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ F =
              p ≫ finalVertexDeltaOne.{u} := (e a).property
          have hAllOne : ∀ (m : ℕ) (σ : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) _⦋m⦌)
              (k : Fin (m + 1)),
              ((inv (concreteJoinComparison (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) ≫ F).app
                (op ⦋m⦌) σ) k = 1 := by
            intro m σ k
            -- Evaluate at the `k`-th vertex `v : Δ[0] ⟶ concreteJoin _ _`.
            let G := inv (concreteJoinComparison (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) ≫ F
            have hGl : concreteJoinInl ≫ G = p ≫ finalVertexDeltaOne.{u} := by
              dsimp only [G]; rw [← Category.assoc, concreteJoinInl_comp_inv, hFl]
            have hvertex : ∀ (w : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) _⦋0⦌),
                (G.app (op ⦋0⦌) w) 0 = 1 := by
              intro w
              obtain ⟨sh, hsh, d⟩ := w
              cases sh with
              | leftOnly k' =>
                dsimp only [DiagramDecompositionRetraction.Assembly.Shape.total,
                  DiagramDecompositionRetraction.Assembly.Shape.frontCount,
                  DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
                obtain rfl : k' = 0 := by omega
                have hcomp : G.app (op ⦋0⦌) (concreteJoinInl.app (op ⦋0⦌) d) =
                    (p ≫ finalVertexDeltaOne.{u}).app (op ⦋0⦌) d :=
                  ConcreteCategory.congr_hom (NatTrans.congr_app hGl (op ⦋0⦌)) d
                have hpt : (⟨.leftOnly 0, hsh, d⟩ :
                    (joinFamily (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})).Simplex 0) =
                    concreteJoinInl.app (op ⦋0⦌) d := rfl
                rw [hpt, hcomp]
                change Fin.succAbove (0 : Fin 2) ((p.app (op ⦋0⦌) d) 0) = 1
                rw [Fin.eq_zero ((p.app (op ⦋0⦌) d) 0)]
                rfl
              | rightOnly l' =>
                dsimp only [DiagramDecompositionRetraction.Assembly.Shape.total,
                  DiagramDecompositionRetraction.Assembly.Shape.frontCount,
                  DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
                obtain rfl : l' = 0 := by omega
                have hv₀ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
                  nerveSpanIsoHorn20.hom.app (op ⦋0⦌) (nerveEquiv.symm SpanIdx.mid)
                let edge : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) _⦋1⦌ :=
                  ⟨.mixed 0 0, rfl, (hv₀, d)⟩
                have hmono : (G.app (op ⦋1⦌) edge) 0 ≤ (G.app (op ⦋1⦌) edge) 1 :=
                  (SSet.stdSimplex.asOrderHom (G.app (op ⦋1⦌) edge)).monotone
                    (by decide : (0 : Fin 2) ≤ 1)
                have h0 : (G.app (op ⦋1⦌) edge) 0 = 1 := by
                  have hnat := NatTrans.naturality_apply G (SimplexCategory.δ (1 : Fin 2)).op edge
                  have hface : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})).map
                      (SimplexCategory.δ (1 : Fin 2)).op edge =
                      concreteJoinInl.app (op ⦋0⦌) hv₀ := by
                    have h1 := CutFamily.Simplex.restrict_inl_mixed
                      (D := joinFamily (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) (hv₀, d) rfl
                    have hδ : (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
                        (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom := by
                      ext i; fin_cases i; rfl
                    change edge.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom = _
                    rw [hδ]
                    refine h1.trans ?_
                    exact congrArg (CutFamily.Simplex.mk
                      (D := joinFamily (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) (.leftOnly 0) rfl)
                      (by
                        change (Λ[2, 0] : SSet.{u}).map (𝟙 ⦋0⦌).op hv₀ = hv₀
                        rw [op_id, Functor.map_id_apply])
                  have hcomp : G.app (op ⦋0⦌) (concreteJoinInl.app (op ⦋0⦌) hv₀) =
                      (p ≫ finalVertexDeltaOne.{u}).app (op ⦋0⦌) hv₀ :=
                    ConcreteCategory.congr_hom (NatTrans.congr_app hGl (op ⦋0⦌)) hv₀
                  have hLHS : ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
                      (G.app (op ⦋1⦌) edge)) 0 = (G.app (op ⦋1⦌) edge) 0 := rfl
                  rw [← hLHS, ← hnat, hface, hcomp]
                  change Fin.succAbove (0 : Fin 2) ((p.app (op ⦋0⦌) hv₀) 0) = 1
                  rw [Fin.eq_zero ((p.app (op ⦋0⦌) hv₀) 0)]
                  rfl
                have h1 : (G.app (op ⦋1⦌) edge) 1 = (G.app (op ⦋0⦌) ⟨.rightOnly 0, hsh, d⟩) 0 := by
                  have hnat := NatTrans.naturality_apply G (SimplexCategory.δ (0 : Fin 2)).op edge
                  have hface : (concreteJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})).map
                      (SimplexCategory.δ (0 : Fin 2)).op edge =
                      ⟨.rightOnly 0, hsh, d⟩ := by
                    have h1' := CutFamily.Simplex.restrict_inr_mixed
                      (D := joinFamily (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) (hv₀, d) rfl
                    have hδ : (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
                        (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom := by
                      ext i; fin_cases i; rfl
                    change edge.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom = _
                    rw [hδ]
                    refine h1'.trans ?_
                    exact congrArg (CutFamily.Simplex.mk
                      (D := joinFamily (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) (.rightOnly 0) hsh)
                      (Functor.map_id_apply (Δ[n] : SSet.{u}) (op ⦋0⦌) (d : (Δ[n] : SSet.{u}) _⦋0⦌))
                  have hLHS : ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
                      (G.app (op ⦋1⦌) edge)) 0 = (G.app (op ⦋1⦌) edge) 1 := rfl
                  rw [← hLHS, ← hnat, hface]
                rw [h0, h1] at hmono
                exact le_antisymm (Fin.le_last _) hmono
              | mixed k' l' =>
                change k' + 1 + (l' + 1) = 1 at hsh
                omega
            let ck : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ k
            have hnat := NatTrans.naturality_apply G ck.op σ
            have hLHS : ((Δ[1] : SSet.{u}).map ck.op (G.app (op ⦋m⦌) σ)) 0 =
                (G.app (op ⦋m⦌) σ) k := rfl
            rw [← hLHS, ← hnat]
            exact hvertex _
          apply (cancel_epi (inv (concreteJoinComparison (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})))).1
          apply SSet.hom_ext
          intro m
          obtain ⟨m⟩ := m
          induction m using SimplexCategory.rec with | _ m
          apply ConcreteCategory.hom_ext
          intro σ
          rw [Equiv.apply_symm_apply]
          ext k
          have hrhs : (1 : Fin 2) =
              ((inv (concreteJoinComparison (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) ≫
                hterm.from (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) ≫
                finalVertexDeltaOne.{u}).app (op ⦋m⦌) σ) k := by
            let z : Fin 1 :=
              ((inv (concreteJoinComparison (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u})) ≫
                hterm.from (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[n] : SSet.{u}))).app (op ⦋m⦌) σ) k
            change (1 : Fin 2) = Fin.succAbove (0 : Fin 2) z
            rw [Fin.eq_zero z]
            rfl
          exact congrArg Fin.val ((hAllOne m σ k).trans hrhs) }⟩
  have hc : IsColimitDiagram (pBar ≫ finalVertexDeltaOne.{u}) ↔
      IsInfinityColimit (p ≫ finalVertexDeltaOne.{u})
        ((simplicialUndercategoryVertexEquiv (p ≫ finalVertexDeltaOne.{u})).symm
          ⟨pBar ≫ finalVertexDeltaOne.{u}, by simp [p]⟩) := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  rw [hc]
  exact isInitial_of_unique _ hUnique _

/-- Negative control 3b: `finalVertexDeltaOne : Δ[0] ⟶ Δ[1]` does not preserve initial objects. -/
theorem not_preservesInitialObjects_finalVertexDeltaOne :
    ¬ PreservesInitialObjects finalVertexDeltaOne.{u} := by
  intro hPres
  have hInit0 : IsInitial (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    have hterm : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
    exact isInitial_of_unique (Δ[0] : SSet.{u}) (fun n ↦ by
      obtain ⟨n⟩ := n
      induction n using SimplexCategory.rec with | _ n
      exact ⟨{ default := SSet.yonedaEquiv (hterm.from (Δ[n] : SSet.{u}))
               uniq := fun a ↦ by
                 apply SSet.yonedaEquiv.symm.injective
                 exact hterm.hom_ext _ _ }⟩) _
  have hInit1 : IsInitial (Δ[1] : SSet.{u})
      (finalVertexDeltaOne.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
    hPres _ hInit0
  have hEq : finalVertexDeltaOne.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      SSet.stdSimplex.obj₀Equiv.symm 1 := by
    ext k; fin_cases k; rfl
  rw [hEq] at hInit1
  exact not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_isInitial _).2 hInit1)

/-- Negative control 3c: consequently, `finalVertexDeltaOne : Δ[0] ⟶ Δ[1]` does not preserve all
finite colimits. -/
theorem not_preservesFiniteColimits_finalVertexDeltaOne :
    ¬ PreservesFiniteColimits finalVertexDeltaOne.{u} := by
  rw [preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    admitsFiniteColimits_deltaZero]
  exact fun h ↦ not_preservesInitialObjects_finalVertexDeltaOne h.1

end

end FiniteColimitsExamples
