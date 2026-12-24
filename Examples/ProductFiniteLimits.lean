module

import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
Concrete witnesses and genuine negative controls for **HTT Lemma 7.3.3.4**
(`HigherToposTheory.Chapter7.ProductFiniteLimits`), using the ∞-category `Δ[1]` (nerve of the
two-element lattice `{0 < 1}`), which admits all finite limits:

1. **Positive witness (`minMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`):** Binary meet preserves all finite limits,
   and satisfies all three equivalent characterizations of HTT Lemma 7.3.3.4:
   `IsLeftExact minMap`, slice left-exactness + binary product spans, and slice left-exactness +
   `IsPointwiseRightKanFromBoundary minMap`.
2. **Negative control 1 (`maxMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`):** Binary join has constant-at-`1`
   restrictions on both `C₀ ⊗ D` and `C ⊗ D₀`, so BOTH slice restrictions are `IsLeftExact`.
   Yet the product span for `u = 𝟙 Δ[1], v = 𝟙 Δ[1]` has apex `0` over `(1, 1)`, hence is NOT a
   limit diagram. Consequently `maxMap` is neither `IsLeftExact` nor a pointwise right Kan
   extension from `productFinalBoundary Δ[1] Δ[1]`. This proves slice left-exactness alone is
   strictly weaker than conditions (1)–(3).
3. **Negative control 2 (`constZeroMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`):** Constant functor at the
   non-final object `0`. Already its slice restriction to `C₀ ⊗ D` fails to preserve final objects,
   hence is not `IsLeftExact`, and `constZeroMap` is not `IsLeftExact`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.ProductFiniteLimits

noncomputable section

private abbrev v0 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem quasicategory_tensor (A B : SSet.{0}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory :=
  quasicategory_of_innerFibration (snd A B)

/-- Any two morphisms into `Δ[1]` agreeing on all `0`-simplices are equal (since `Δ[1]` is the
nerve of the poset `Fin 2`). -/
private theorem deltaOne_hom_ext {X : SSet.{0}} {f g : X ⟶ (Δ[1] : SSet.{0})}
    (h0 : ∀ v : X _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  intro ⟨m⟩
  induction m using SimplexCategory.rec with | _ m
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext i
  have hnat : ∀ (φ : X ⟶ (Δ[1] : SSet.{0})),
      (stdSimplex.objEquiv (φ.app (op ⦋m⦌) x)).toOrderHom i =
        stdSimplex.obj₀Equiv (φ.app (op ⦋0⦌) (X.map (⦋0⦌.const ⦋m⦌ i).op x)) := by
    intro φ
    have h := congrArg (fun k ↦ k x) (φ.naturality (⦋0⦌.const ⦋m⦌ i).op)
    change φ.app (op ⦋0⦌) (X.map (⦋0⦌.const ⦋m⦌ i).op x) =
      ((Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋m⦌ i).op) (φ.app (op ⦋m⦌) x) at h
    rw [h]
    rfl
  rw [hnat f, hnat g, h0]

/-- Every vertex of `Δ[1]` is either `v0` or `v1`. -/
private theorem deltaOne_vertex_cases (x : (Δ[1] : SSet.{0}) _⦋0⦌) : x = v0 ∨ x = v1 := by
  rcases h : stdSimplex.obj₀Equiv x with ⟨k, hk⟩
  match k, hk with
  | 0, _ => left; exact stdSimplex.obj₀Equiv.injective h
  | 1, _ => right; exact stdSimplex.obj₀Equiv.injective h
  | n + 2, hlt => exact absurd hlt (by omega)

/-- In `Δ[1]`, every edge `e : Δ[1] ⟶ Δ[1]` satisfies `e(0) ≤ e(1)`. -/
private theorem deltaOne_edge_mono (e : (Δ[1] : SSet.{0}) ⟶ Δ[1]) :
    stdSimplex.obj₀Equiv (e.app (op ⦋0⦌) v0) ≤ stdSimplex.obj₀Equiv (e.app (op ⦋0⦌) v1) := by
  have hmono := (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom.monotone
    (show (0 : Fin 2) ≤ (1 : Fin 2) by decide)
  have h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom 0 =
      stdSimplex.obj₀Equiv (e.app (op ⦋0⦌) v0) := by
    have h := congrArg (fun k ↦ k (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))
      (e.naturality (⦋0⦌.const ⦋1⦌ 0).op)
    change e.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋1⦌ 0).op (SSet.yonedaEquiv (𝟙 Δ[1]))) =
      ((Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋1⦌ 0).op) (SSet.yonedaEquiv e) at h
    have hv : (Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋1⦌ 0).op (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = v0 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hv] at h
    rw [h]; rfl
  have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom 1 =
      stdSimplex.obj₀Equiv (e.app (op ⦋0⦌) v1) := by
    have h := congrArg (fun k ↦ k (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))
      (e.naturality (⦋0⦌.const ⦋1⦌ 1).op)
    change e.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋1⦌ 1).op (SSet.yonedaEquiv (𝟙 Δ[1]))) =
      ((Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋1⦌ 1).op) (SSet.yonedaEquiv e) at h
    have hv : (Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋1⦌ 1).op (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = v1 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hv] at h
    rw [h]; rfl
  rw [← h0, ← h1]
  exact hmono

private theorem boundary_vertex_mem (n : ℕ) (i : Fin (n + 2)) :
    stdSimplex.obj₀Equiv.symm i ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  refine ⟨if i = 0 then 1 else 0, ?_⟩
  rintro ⟨a, ha⟩
  rw [Fin.eq_zero a] at ha
  change i = (if i = 0 then (1 : Fin (n + 2)) else 0) at ha
  split_ifs at ha with h
  · rw [h] at ha; exact absurd (congrArg Fin.val ha) (by simp)
  · exact h ha

/-- Every simplex in `∂Δ[1]` is constant on vertices. -/
private theorem boundary1_const {m : ℕ} (s : (∂Δ[1] : SSet.{0}) _⦋m⦌) (i j : Fin (m + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom i = (stdSimplex.objEquiv s.1).toOrderHom j := by
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
  have hi : (stdSimplex.objEquiv s.1).toOrderHom i ≠ k := fun h ↦ hk ⟨i, h⟩
  have hj : (stdSimplex.objEquiv s.1).toOrderHom j ≠ k := fun h ↦ hk ⟨j, h⟩
  generalize (stdSimplex.objEquiv s.1).toOrderHom i = a at hi ⊢
  generalize (stdSimplex.objEquiv s.1).toOrderHom j = b at hj ⊢
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all

/-- Vertex `1` is final in `Δ[1]`. -/
private theorem isFinal_v1 : IsFinal (Δ[1] : SSet.{0}) v1 := by
  intro n f hf
  let val : Fin (n + 2) → Fin 2 := fun i ↦
    stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, boundary_vertex_mem n i⟩)
  have hval_last : val (Fin.last (n + 1)) = 1 := by
    change stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) _) = 1
    have hpt : (⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)),
        boundary_vertex_mem n (Fin.last (n + 1))⟩ : (∂Δ[n + 1] : SSet.{0}) _⦋0⦌) =
        LeanFormalizations.Quasicategories.boundaryLastVertex n := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hpt, hf]
    rfl
  have hval_mono : Monotone val := by
    intro i j hij
    by_cases hj : j = Fin.last (n + 1)
    · rw [hj, hval_last]; exact Fin.le_last _
    · let edgeHom : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
        SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then i else j, by
          intro a b hab; fin_cases a <;> fin_cases b
          · simp
          · simpa using hij
          · exact absurd hab (by decide)
          · simp⟩
      have hedge_mem : stdSimplex.objEquiv.symm edgeHom ∈
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨Fin.last (n + 1), ?_⟩
        rintro ⟨t, ht⟩
        fin_cases t
        · have hi : i = Fin.last (n + 1) := ht
          exact hj (le_antisymm (Fin.le_last j) (hi ▸ hij))
        · exact hj ht
      let e : (Δ[1] : SSet.{0}) ⟶ (∂Δ[n + 1] : SSet.{0}) :=
        SSet.yonedaEquiv.symm ⟨stdSimplex.objEquiv.symm edgeHom, hedge_mem⟩
      have h0 : (e ≫ f).app (op ⦋0⦌) v0 =
          f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, boundary_vertex_mem n i⟩ := by
        change f.app (op ⦋0⦌) (e.app (op ⦋0⦌) v0) = _
        congr 1
      have h1 : (e ≫ f).app (op ⦋0⦌) v1 =
          f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, boundary_vertex_mem n j⟩ := by
        change f.app (op ⦋0⦌) (e.app (op ⦋0⦌) v1) = _
        congr 1
      have hm := deltaOne_edge_mono (e ≫ f)
      rw [h0, h1] at hm
      exact hm
  let g : (Δ[n + 1] : SSet.{0}) ⟶ Δ[1] :=
    stdSimplex.map (SimplexCategory.Hom.mk ⟨val, hval_mono⟩)
  refine ⟨g, deltaOne_hom_ext fun v ↦ ?_⟩
  have hv_eq : v = ⟨stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v.1),
      boundary_vertex_mem n (stdSimplex.obj₀Equiv v.1)⟩ := by
    apply Subtype.ext; exact (Equiv.symm_apply_apply _ _).symm
  rw [hv_eq]
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- Vertex `0` is NOT final in `Δ[1]`. -/
private theorem not_isFinal_v0 : ¬ IsFinal (Δ[1] : SSet.{0}) v0 := by
  intro hfin
  let f : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] :=
    { app := fun d ↦ TypeCat.ofHom fun s ↦
        stdSimplex.objEquiv.symm
          (d.unop.const ⦋1⦌ (if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then 1 else 0))
      naturality := fun {d₁ d₂} α ↦ by
        apply ConcreteCategory.hom_ext
        intro s
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        ext k
        change (if (stdSimplex.objEquiv s.1).toOrderHom (α.unop.toOrderHom 0) = 0 then (1 : Fin 2) else 0).val =
          (if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then (1 : Fin 2) else 0).val
        rw [boundary1_const s (α.unop.toOrderHom 0) 0] }
  have hf : f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex 0) = v0 := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  obtain ⟨g, hg⟩ := hfin 0 f hf
  have hg0 : g.app (op ⦋0⦌) v0 = v1 :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨v0, boundary_vertex_mem 0 0⟩) hg
  have hg1 : g.app (op ⦋0⦌) v1 = v0 :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨v1, boundary_vertex_mem 0 1⟩) hg
  have hm := deltaOne_edge_mono g
  rw [hg0, hg1] at hm
  exact absurd hm (by decide)

/-- The canonical cone with apex `v0` over any diagram `p : K ⟶ Δ[1]` from any base `A`. -/
private def coneZero (A : SSet.{0}) {K : SSet.{0}} (p : K ⟶ (Δ[1] : SSet.{0})) :
    simplicialJoin A K ⟶ (Δ[1] : SSet.{0}) :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from A ×ₘ p) ≫
    (simplicialJoinStdIso 0 1).hom ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2))

private theorem coneZero_inl (A : SSet.{0}) {K : SSet.{0}} (p : K ⟶ (Δ[1] : SSet.{0})) :
    simplicialJoinInl A K ≫ coneZero A p = SSet.const v0 := by
  dsimp only [coneZero]
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl, ← Functor.map_comp]
  apply deltaOne_hom_ext
  intro x
  apply stdSimplex.obj₀Equiv.injective; rfl

private theorem coneZero_inr (A : SSet.{0}) {K : SSet.{0}} (p : K ⟶ (Δ[1] : SSet.{0})) :
    simplicialJoinInr A K ≫ coneZero A p = p := by
  dsimp only [coneZero]
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr, ← Functor.map_comp]
  have hid : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i; fin_cases i <;> rfl
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Every vertex of a join `A ⋆ K` lies in the image of `A` or `K`, and the two images are
disjoint on `0`-simplices. -/
private theorem join_vertex_cases {A K : SSet.{0}} (z : (simplicialJoin A K) _⦋0⦌) :
    (∃ a : A _⦋0⦌, (simplicialJoinInl A K).app (op ⦋0⦌) a = z) ∨
    (∃ v : K _⦋0⦌, (simplicialJoinInr A K).app (op ⦋0⦌) v = z) := by
  let e := asIso (DiagramDecomposition.concreteJoinComparison A K)
  rcases h : e.hom.app (op ⦋0⦌) z with ⟨sh, hsh, data⟩
  cases sh with
  | leftOnly m =>
    have hm : m = 0 := by
      dsimp [DiagramDecompositionRetraction.Assembly.Shape.total,
        DiagramDecompositionRetraction.Assembly.Shape.frontCount,
        DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
      omega
    subst hm
    left
    refine ⟨data, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⦋0⦌))).1
    have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) data)
      (DiagramDecomposition.simplicialJoinInl_concreteJoinComparison (L := A) (Y := K))
    exact h1.trans h.symm
  | rightOnly m =>
    have hm : m = 0 := by
      dsimp [DiagramDecompositionRetraction.Assembly.Shape.total,
        DiagramDecompositionRetraction.Assembly.Shape.frontCount,
        DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
      omega
    subst hm
    right
    refine ⟨data, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⦋0⦌))).1
    have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) data)
      (DiagramDecomposition.simplicialJoinInr_concreteJoinComparison (L := A) (Y := K))
    exact h1.trans h.symm
  | mixed p r =>
    dsimp [DiagramDecompositionRetraction.Assembly.Shape.total,
      DiagramDecompositionRetraction.Assembly.Shape.frontCount,
      DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
    omega

private theorem join_inl_ne_inr {A K : SSet.{0}} (a : A _⦋0⦌) (v : K _⦋0⦌) :
    (simplicialJoinInl A K).app (op ⦋0⦌) a ≠ (simplicialJoinInr A K).app (op ⦋0⦌) v := by
  intro h
  have h1 := congrArg (fun x ↦ (DiagramDecomposition.concreteJoinComparison A K).app (op ⦋0⦌) x) h
  have hL := congrArg (fun f ↦ f.app (op ⦋0⦌) a)
    (DiagramDecomposition.simplicialJoinInl_concreteJoinComparison (L := A) (Y := K))
  have hR := congrArg (fun f ↦ f.app (op ⦋0⦌) v)
    (DiagramDecomposition.simplicialJoinInr_concreteJoinComparison (L := A) (Y := K))
  have h2 : (DiagramDecomposition.concreteJoinInl (L := A) (Y := K)).app (op ⦋0⦌) a =
      (DiagramDecomposition.concreteJoinInr (L := A) (Y := K)).app (op ⦋0⦌) v :=
    hL.symm.trans (h1.trans hR)
  exact DiagramDecompositionRetraction.Assembly.Shape.noConfusion (congrArg (·.shape) h2)

/-- Exact characterization of limit diagrams in `Δ[1]`:
a cone `q : Δ[0] ⋆ K ⟶ Δ[1]` is a limit diagram iff its apex is `1` precisely when every vertex
of `K` maps to `1`. -/
private theorem isLimitDiagram_deltaOne_iff {K : SSet.{0}}
    (q : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ (Δ[1] : SSet.{0})) :
    IsLimitDiagram q ↔
      (q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = v1 ↔
        ∀ v : K _⦋0⦌, q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) v) = v1) := by
  let p : K ⟶ (Δ[1] : SSet.{0}) := simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ q
  have hle : ∀ v : K _⦋0⦌,
      stdSimplex.obj₀Equiv
        (q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) ≤
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) v) := by
    intro v
    let e : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const v) ≫ q
    have h0 : e.app (op ⦋0⦌) v0 =
        q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) := by
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ e =
          simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ q := by
        dsimp only [e]
        have hl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
        rw [← Category.assoc, ← Category.assoc, hl, simplicialJoinInl_naturality, Category.id_comp]
      have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hδ1
      have hδ1_0 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = v0 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      change e.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _ at h
      rwa [hδ1_0] at h
    have h1 : e.app (op ⦋0⦌) v1 = p.app (op ⦋0⦌) v := by
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const v ≫ p := by
        dsimp only [e, p]
        have hr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
        rw [← Category.assoc, ← Category.assoc, hr, simplicialJoinInr_naturality, Category.assoc]
      have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hδ0
      have hδ0_0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = v1 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      change e.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        p.app (op ⦋0⦌) ((SSet.const v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) at h
      have hcv : (SSet.const v : (Δ[0] : SSet.{0}) ⟶ K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = v := by
        simp
      rw [hδ0_0, hcv] at h
      exact h
    have hm := deltaOne_edge_mono e
    rw [h0, h1] at hm
    exact hm
  by_cases hall : ∀ v : K _⦋0⦌, p.app (op ⦋0⦌) v = v1
  · rcases deltaOne_vertex_cases (q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))) with h0 | h1
    · constructor
      · intro hLim
        exfalso
        have hp_const : p = SSet.const v1 := deltaOne_hom_ext fun v ↦ hall v
        let q1 : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ (Δ[1] : SSet.{0}) := SSet.const v1
        have hq1_inr : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ q1 = p := by
          rw [hp_const]; exact SSet.comp_const _ _
        let vq : (simplicialOvercategory p) _⦋0⦌ :=
          (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
        let vq1 : (simplicialOvercategory p) _⦋0⦌ :=
          (simplicialOvercategoryVertexEquiv p).symm ⟨q1, hq1_inr⟩
        have hFin : IsFinal (simplicialOvercategory p) vq :=
          (isInfinityLimit_iff_isLimitDiagram p vq).2 (by simpa [vq] using hLim)
        let fBdry : (∂Δ[1] : SSet.{0}) ⟶ simplicialOvercategory p :=
          { app := fun d ↦ TypeCat.ofHom fun s ↦
              if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then
                (simplicialOvercategory p).map (d.unop.const ⦋0⦌ 0).op vq1
              else
                (simplicialOvercategory p).map (d.unop.const ⦋0⦌ 0).op vq
            naturality := fun {d₁ d₂} α ↦ by
              apply ConcreteCategory.hom_ext; intro s
              have hc := boundary1_const s 0 (α.unop.toOrderHom 0)
              change (if (stdSimplex.objEquiv s.1).toOrderHom (α.unop.toOrderHom 0) = 0 then
                  (simplicialOvercategory p).map (d₂.unop.const ⦋0⦌ 0).op vq1
                else
                  (simplicialOvercategory p).map (d₂.unop.const ⦋0⦌ 0).op vq) =
                (simplicialOvercategory p).map α
                  (if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then
                    (simplicialOvercategory p).map (d₁.unop.const ⦋0⦌ 0).op vq1
                  else
                    (simplicialOvercategory p).map (d₁.unop.const ⦋0⦌ 0).op vq)
              split_ifs with hA hB hB
              · change ((simplicialOvercategory p).map _) vq1 =
                  ((simplicialOvercategory p).map _ ≫ (simplicialOvercategory p).map α) vq1
                rw [← Functor.map_comp]; congr 1
              · exact absurd (hc.trans hA) hB
              · exact absurd (hc.symm.trans hB) hA
              · change ((simplicialOvercategory p).map _) vq =
                  ((simplicialOvercategory p).map _ ≫ (simplicialOvercategory p).map α) vq
                rw [← Functor.map_comp]; congr 1 }
        have hfBdry : fBdry.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex 0) = vq := by
          change (if (1 : Fin 2) = 0 then
            (simplicialOvercategory p).map (⦋0⦌.const ⦋0⦌ 0).op vq1 else
            (simplicialOvercategory p).map (⦋0⦌.const ⦋0⦌ 0).op vq) = vq
          rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
          simp
        obtain ⟨g, hg⟩ := hFin 0 fBdry hfBdry
        let gCone : simplicialJoin (Δ[1] : SSet.{0}) K ⟶ (Δ[1] : SSet.{0}) :=
          (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{0}) g).val
        let edge : (Δ[1] : SSet.{0}) ⟶ Δ[1] := simplicialJoinInl (Δ[1] : SSet.{0}) K ≫ gCone
        have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.yonedaEquiv.symm vq1 := by
          have hcomp : stdSimplex.δ (1 : Fin 2) ≫ g =
              SSet.yonedaEquiv.symm (⟨v0, boundary_vertex_mem 0 0⟩ : (∂Δ[1] : SSet.{0}) _⦋0⦌) ≫ fBdry := by
            rw [← hg, ← Category.assoc]
            congr 1
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            apply stdSimplex.obj₀Equiv.injective; rfl
          rw [hcomp]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change (if (0 : Fin 2) = 0 then
            (simplicialOvercategory p).map (⦋0⦌.const ⦋0⦌ 0).op vq1 else
            (simplicialOvercategory p).map (⦋0⦌.const ⦋0⦌ 0).op vq) = vq1
          rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
          simp
        have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.yonedaEquiv.symm vq := by
          have hcomp : stdSimplex.δ (0 : Fin 2) ≫ g =
              SSet.yonedaEquiv.symm (⟨v1, boundary_vertex_mem 0 1⟩ : (∂Δ[1] : SSet.{0}) _⦋0⦌) ≫ fBdry := by
            rw [← hg, ← Category.assoc]
            congr 1
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            apply stdSimplex.obj₀Equiv.injective; rfl
          rw [hcomp]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change (if (1 : Fin 2) = 0 then
            (simplicialOvercategory p).map (⦋0⦌.const ⦋0⦌ 0).op vq1 else
            (simplicialOvercategory p).map (⦋0⦌.const ⦋0⦌ 0).op vq) = vq
          rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
          simp
        have hedge0 : edge.app (op ⦋0⦌) v0 = v1 := by
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ edge = SSet.const v1 := by
            dsimp only [edge, gCone]
            rw [← Category.assoc, ← simplicialJoinInl_naturality, Category.assoc]
            have hn := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2)) g
            have hn' : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫
                (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{0}) g).val = q1 := by
              rw [← hn, hδ1]
              have h := simplicialOvercategoryVertexEquiv_apply p vq1
              dsimp only [vq1] at h ⊢
              rw [Equiv.apply_symm_apply] at h
              exact (congrArg Subtype.val h).symm
            rw [hn']
            exact SSet.comp_const _ _
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
          have hδ1_0 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v0 := by
            apply stdSimplex.obj₀Equiv.injective; rfl
          change edge.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = v1 at h
          rwa [hδ1_0] at h
        have hedge1 : edge.app (op ⦋0⦌) v1 = v0 := by
          have h1 : stdSimplex.δ (0 : Fin 2) ≫ edge =
              simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ q := by
            dsimp only [edge, gCone]
            rw [← Category.assoc, ← simplicialJoinInl_naturality, Category.assoc]
            have hn := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2)) g
            have hn' : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫
                (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{0}) g).val = q := by
              rw [← hn, hδ0]
              have h := simplicialOvercategoryVertexEquiv_apply p vq
              dsimp only [vq] at h ⊢
              rw [Equiv.apply_symm_apply] at h
              exact (congrArg Subtype.val h).symm
            rw [hn']
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
          have hδ0_0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v1 := by
            apply stdSimplex.obj₀Equiv.injective; rfl
          change edge.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = _ at h
          rw [hδ0_0] at h
          exact h.trans h0
        have hm := deltaOne_edge_mono edge
        rw [hedge0, hedge1] at hm
        exact absurd hm (by decide)
      · intro hiff
        have := hiff.2 hall
        rw [h0] at this
        exact absurd (congrArg stdSimplex.obj₀Equiv this) (by decide)
    · refine ⟨fun _ ↦ ⟨fun _ ↦ hall, fun _ ↦ h1⟩, fun _ ↦ ?_⟩
      apply isLimitDiagram_of_all_isFinal
      intro z
      rcases join_vertex_cases z with ⟨a, rfl⟩ | ⟨v, rfl⟩
      · have ha : a = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
        rw [ha, h1]; exact isFinal_v1
      · rw [show q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) v) =
          p.app (op ⦋0⦌) v from rfl, hall v]
        exact isFinal_v1
  · push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    have hv₀_eq : p.app (op ⦋0⦌) v₀ = v0 := by
      rcases deltaOne_vertex_cases (p.app (op ⦋0⦌) v₀) with h | h
      · exact h
      · exact absurd h hv₀
    have hapex : q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = v0 := by
      have hm := hle v₀
      rw [hv₀_eq] at hm
      apply stdSimplex.obj₀Equiv.injective
      exact Fin.le_zero_iff.1 hm
    have hRHS : (q.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = v1 ↔
        ∀ v : K _⦋0⦌, q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) v) = v1) := by
      constructor
      · intro h; rw [hapex] at h; exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
      · intro h; exact absurd (h v₀) hv₀
    refine ⟨fun _ ↦ hRHS, fun _ ↦ ?_⟩
    let vq : (simplicialOvercategory p) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
    have hLimEq : IsInfinityLimit p vq ↔ IsLimitDiagram q := by
      simpa [vq] using isInfinityLimit_iff_isLimitDiagram p vq
    rw [← hLimEq]
    intro n f _
    let g : (Δ[n + 1] : SSet.{0}) ⟶ simplicialOvercategory p :=
      (simplicialOvercategoryHomEquiv p (Δ[n + 1] : SSet.{0})).symm
        ⟨coneZero (Δ[n + 1] : SSet.{0}) p, coneZero_inr _ p⟩
    refine ⟨g, ?_⟩
    apply (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0})).injective
    apply Subtype.ext
    apply deltaOne_hom_ext
    intro z
    rcases join_vertex_cases z with ⟨a, rfl⟩ | ⟨v, rfl⟩
    · have hLHS : ((simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) (∂Δ[n + 1].ι ≫ g)).val).app (op ⦋0⦌)
          ((simplicialJoinInl (∂Δ[n + 1] : SSet.{0}) K).app (op ⦋0⦌) a) = v0 := by
        rw [simplicialOvercategoryHomEquiv_naturality]
        dsimp only [g]
        rw [Equiv.apply_symm_apply]
        have hcomp : simplicialJoinInl (∂Δ[n + 1] : SSet.{0}) K ≫
            simplicialJoinBifunctor.map (∂Δ[n + 1].ι ×ₘ 𝟙 K) ≫ coneZero (Δ[n + 1] : SSet.{0}) p =
            SSet.const v0 := by
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneZero_inl, SSet.comp_const]
        exact congrArg (fun m ↦ m.app (op ⦋0⦌) a) hcomp
      have hRHS : ((simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).val).app (op ⦋0⦌)
          ((simplicialJoinInl (∂Δ[n + 1] : SSet.{0}) K).app (op ⦋0⦌) a) = v0 := by
        let e : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const a ×ₘ SSet.const v₀) ≫
            (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).val
        have h0 : e.app (op ⦋0⦌) v0 =
            ((simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).val).app (op ⦋0⦌)
              ((simplicialJoinInl (∂Δ[n + 1] : SSet.{0}) K).app (op ⦋0⦌) a) := by
          have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ e =
              SSet.const a ≫ simplicialJoinInl (∂Δ[n + 1] : SSet.{0}) K ≫
              (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).val := by
            dsimp only [e]
            have hl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
            rw [← Category.assoc, ← Category.assoc, hl, simplicialJoinInl_naturality, Category.assoc]
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hδ1
          have hδ1_0 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v0 := by
            apply stdSimplex.obj₀Equiv.injective; rfl
          have hca : (SSet.const a : (Δ[0] : SSet.{0}) ⟶ (∂Δ[n + 1] : SSet.{0})).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = a := by simp
          change e.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
            ((simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).val).app (op ⦋0⦌)
              ((simplicialJoinInl (∂Δ[n + 1] : SSet.{0}) K).app (op ⦋0⦌)
                ((SSet.const a).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) at h
          rwa [hδ1_0, hca] at h
        have h1 : e.app (op ⦋0⦌) v1 = v0 := by
          have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const v₀ ≫ p := by
            dsimp only [e]
            have hr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
            rw [← Category.assoc, ← Category.assoc, hr, simplicialJoinInr_naturality, Category.assoc,
              (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).property]
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hδ0
          have hδ0_0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v1 := by
            apply stdSimplex.obj₀Equiv.injective; rfl
          have hcv0 : (SSet.const v₀ : (Δ[0] : SSet.{0}) ⟶ K).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v₀ := by simp
          change e.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
            p.app (op ⦋0⦌) ((SSet.const v₀).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) at h
          rw [hδ0_0, hcv0] at h
          exact h.trans hv₀_eq
        have hm := deltaOne_edge_mono e
        rw [h0, h1] at hm
        apply stdSimplex.obj₀Equiv.injective
        exact Fin.le_zero_iff.1 hm
      rw [hLHS, hRHS]
    · have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) v)
        (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) (∂Δ[n + 1].ι ≫ g)).property
      have h2 := congrArg (fun m ↦ m.app (op ⦋0⦌) v)
        (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0}) f).property
      exact h1.trans h2.symm

/-- `Δ[1]` admits all finite limits (`AdmitsFiniteColimits Δ[1].op`). -/
theorem admitsFiniteColimits_op_deltaOne : AdmitsFiniteColimits (Δ[1] : SSet.{0}).op := by
  rw [admitsFiniteColimits_op_iff_exists_isInfinityLimit]
  intro K _ p
  by_cases hall : ∀ v : K _⦋0⦌, p.app (op ⦋0⦌) v = v1
  · have hp_const : p = SSet.const v1 := deltaOne_hom_ext fun v ↦ hall v
    let q : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ (Δ[1] : SSet.{0}) := SSet.const v1
    have hq_inr : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ q = p := by
      rw [hp_const]; exact SSet.comp_const _ _
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq_inr⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply, isLimitDiagram_deltaOne_iff]
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  · refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨coneZero (Δ[0] : SSet.{0}) p, coneZero_inr _ p⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply, isLimitDiagram_deltaOne_iff]
    have h0 : (coneZero (Δ[0] : SSet.{0}) p).app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = v0 :=
      congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (coneZero_inl (Δ[0] : SSet.{0}) p)
    constructor
    · intro h; rw [h0] at h; exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
    · intro h; exact absurd (fun v ↦ by
        have := congrArg (fun m ↦ m.app (op ⦋0⦌) v) (coneZero_inr (Δ[0] : SSet.{0}) p)
        exact this.symm.trans (h v)) hall

/-- Pointwise meet `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def minMap : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv p.1).toOrderHom i) ((stdSimplex.objEquiv p.2).toOrderHom i),
       fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
         ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- Pointwise join `max : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def maxMap : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ max ((stdSimplex.objEquiv p.1).toOrderHom i) ((stdSimplex.objEquiv p.2).toOrderHom i),
       fun _ _ h ↦ max_le_max ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
         ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- Constant functor at the non-final vertex `0`. -/
def constZeroMap : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] := SSet.const v0

private theorem minMap_app_zero_eq_v1 (a b : (Δ[1] : SSet.{0}) _⦋0⦌) :
    minMap.app (op ⦋0⦌) (a, b) = v1 ↔ a = v1 ∧ b = v1 := by
  rcases deltaOne_vertex_cases a with rfl | rfl <;>
    rcases deltaOne_vertex_cases b with rfl | rfl <;>
    constructor <;> intro h
  · exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  · exact absurd (congrArg stdSimplex.obj₀Equiv h.1) (by decide)
  · exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  · exact absurd (congrArg stdSimplex.obj₀Equiv h.1) (by decide)
  · exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  · exact absurd (congrArg stdSimplex.obj₀Equiv h.2) (by decide)
  · exact ⟨rfl, rfl⟩
  · apply stdSimplex.obj₀Equiv.injective; rfl

private theorem maxMap_app_zero_eq_v1 (a b : (Δ[1] : SSet.{0}) _⦋0⦌) :
    maxMap.app (op ⦋0⦌) (a, b) = v1 ↔ a = v1 ∨ b = v1 := by
  rcases deltaOne_vertex_cases a with rfl | rfl <;>
    rcases deltaOne_vertex_cases b with rfl | rfl <;>
    constructor <;> intro h
  · exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  · rcases h with h | h <;> exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  · exact Or.inr rfl
  · apply stdSimplex.obj₀Equiv.injective; rfl
  · exact Or.inl rfl
  · apply stdSimplex.obj₀Equiv.injective; rfl
  · exact Or.inl rfl
  · apply stdSimplex.obj₀Equiv.injective; rfl

private theorem finalSub_admitsFiniteLimits :
    AdmitsFiniteColimits (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}).op := by
  have hSubFin : ∀ x : (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) _⦋0⦌, x.1 = v1 := by
    intro ⟨x, hx⟩
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hx
    rcases deltaOne_vertex_cases x with rfl | rfl
    · exact absurd hx not_isFinal_v0
    · rfl
  rw [admitsFiniteColimits_op_iff_exists_isInfinityLimit]
  intro K _ p
  have hv1_mem : v1 ∈ (finalObjectsSubcategory (Δ[1] : SSet.{0})).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact isFinal_v1
  let v1Sub : (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) _⦋0⦌ := ⟨v1, hv1_mem⟩
  have hp : p = SSet.const v1Sub := by
    apply (cancel_mono (finalObjectsSubcategory (Δ[1] : SSet.{0})).ι).1
    apply deltaOne_hom_ext
    intro v
    exact hSubFin (p.app (op ⦋0⦌) v)
  let q : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) :=
    SSet.const v1Sub
  have hq_inr : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ q = p := by
    rw [hp]; exact SSet.comp_const _ _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq_inr⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  apply isLimitDiagram_of_all_isFinal
  intro z
  have hFin_sub : IsFinal (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) v1Sub := by
    intro n f _
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling ⟨v1, isFinal_v1⟩
      (n + 1) (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal (Δ[1] : SSet.{0}))).hom)
    refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal (Δ[1] : SSet.{0}))).inv, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hFin_sub

/-- **Positive witness (HTT Lemma 7.3.3.4):** `minMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` preserves all finite
limits (`IsLeftExact`), and therefore satisfies all three equivalent conditions of
`productFiniteLimits_isLeftExact_tfae`. -/
theorem isLeftExact_minMap : IsLeftExact minMap := by
  let : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).Quasicategory := quasicategory_tensor _ _
  have hCD : AdmitsFiniteColimits ((Δ[1] : SSet.{0}) ⊗ Δ[1]).op :=
    admitsFiniteColimits_op_prod admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hCD minMap]
  intro K _ q hq
  rw [isLimitDiagram_prod_iff] at hq
  rcases hq with ⟨hq1, hq2⟩
  rw [isLimitDiagram_deltaOne_iff] at hq1 hq2 ⊢
  have hmin : ∀ z : (simplicialJoin (Δ[0] : SSet.{0}) K) _⦋0⦌,
      (q ≫ minMap).app (op ⦋0⦌) z = v1 ↔
        (q ≫ fst _ _).app (op ⦋0⦌) z = v1 ∧ (q ≫ snd _ _).app (op ⦋0⦌) z = v1 := fun z ↦
    minMap_app_zero_eq_v1 ((q ≫ fst _ _).app (op ⦋0⦌) z) ((q ≫ snd _ _).app (op ⦋0⦌) z)
  rw [hmin]
  simp only [hmin]
  rw [hq1, hq2]
  exact ⟨fun ⟨h1, h2⟩ v ↦ ⟨h1 v, h2 v⟩, fun h ↦ ⟨fun v ↦ (h v).1, fun v ↦ (h v).2⟩⟩

/-- By HTT Lemma 7.3.3.4 (`productFiniteLimits_isLeftExact_tfae`), `minMap` satisfies both
conditions (2) and (3) as well. -/
theorem minMap_satisfies_all_conditions :
    IsLeftExact minMap ∧
    (IsLeftExact (((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ minMap) ∧
      IsLeftExact ((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ (finalObjectsSubcategory Δ[1]).ι) ≫ minMap) ∧
      (∀ (u : (Δ[1] : SSet.{0}) ⟶ Δ[1]) (v : (Δ[1] : SSet.{0}) ⟶ Δ[1]),
        IsFinal (Δ[1] : SSet.{0}) (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
        IsFinal (Δ[1] : SSet.{0}) (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) →
        IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ minMap)))) ∧
    (IsLeftExact (((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ minMap) ∧
      IsLeftExact ((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ (finalObjectsSubcategory Δ[1]).ι) ≫ minMap) ∧
      IsPointwiseRightKanFromBoundary minMap) := by
  have hTFAE := productFiniteLimits_isLeftExact_tfae
    admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne
    admitsFiniteColimits_op_deltaOne minMap
  exact ⟨isLeftExact_minMap, (hTFAE.out 1 2).1 isLeftExact_minMap,
    (hTFAE.out 1 3).1 isLeftExact_minMap⟩

/-- **Negative control 1 (HTT Lemma 7.3.3.4):** Both slice restrictions of `maxMap` are constant
at the final vertex `1`, hence BOTH are `IsLeftExact`. -/
theorem isLeftExact_maxMap_slices :
    IsLeftExact (((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ maxMap) ∧
    IsLeftExact ((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ (finalObjectsSubcategory Δ[1]).ι) ≫ maxMap) := by
  have hSubFin : ∀ x : (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) _⦋0⦌, x.1 = v1 := by
    intro ⟨x, hx⟩
    rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at hx
    rcases deltaOne_vertex_cases x with rfl | rfl
    · exact absurd hx not_isFinal_v0
    · rfl
  let : SSet.KanComplex (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) :=
    (fullSubcategory_stronglyFinal_contractibleKan
      ⟨SSet.HomotopyCategory.mk v1, (stronglyFinal_iff_isFinal _).2 isFinal_v1⟩).1
  let : ((finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) ⊗ Δ[1]).Quasicategory :=
    quasicategory_tensor _ _
  let : ((Δ[1] : SSet.{0}) ⊗ (finalObjectsSubcategory Δ[1] : SSet.{0})).Quasicategory :=
    quasicategory_tensor _ _
  have hL_adm : AdmitsFiniteColimits ((finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) ⊗ Δ[1]).op :=
    admitsFiniteColimits_op_prod finalSub_admitsFiniteLimits admitsFiniteColimits_op_deltaOne
  have hR_adm : AdmitsFiniteColimits ((Δ[1] : SSet.{0}) ⊗ (finalObjectsSubcategory Δ[1] : SSet.{0})).op :=
    admitsFiniteColimits_op_prod admitsFiniteColimits_op_deltaOne finalSub_admitsFiniteLimits
  constructor
  · rw [isLeftExact_iff_preservesFiniteLimitDiagrams hL_adm]
    intro K _ q _
    apply isLimitDiagram_of_all_isFinal
    intro z
    have h1 : (((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ maxMap).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) z) = v1 := by
      change maxMap.app (op ⦋0⦌) ((q.app (op ⦋0⦌) z).1.1, (q.app (op ⦋0⦌) z).2) = v1
      rw [maxMap_app_zero_eq_v1]
      left
      exact hSubFin ((q.app (op ⦋0⦌) z).1)
    change IsFinal (Δ[1] : SSet.{0})
      ((((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ maxMap).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) z))
    rw [h1]; exact isFinal_v1
  · rw [isLeftExact_iff_preservesFiniteLimitDiagrams hR_adm]
    intro K _ q _
    apply isLimitDiagram_of_all_isFinal
    intro z
    have h1 : ((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ (finalObjectsSubcategory Δ[1]).ι) ≫ maxMap).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) z) = v1 := by
      change maxMap.app (op ⦋0⦌) ((q.app (op ⦋0⦌) z).1, (q.app (op ⦋0⦌) z).2.1) = v1
      rw [maxMap_app_zero_eq_v1]
      right
      exact hSubFin ((q.app (op ⦋0⦌) z).2)
    change IsFinal (Δ[1] : SSet.{0})
      (((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ (finalObjectsSubcategory Δ[1]).ι) ≫ maxMap).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) z))
    rw [h1]; exact isFinal_v1

/-- Yet `maxMap` fails the binary product span condition at `u = 𝟙 Δ[1], v = 𝟙 Δ[1]`, and therefore
is neither `IsLeftExact` nor a pointwise right Kan extension from `productFinalBoundary Δ[1] Δ[1]`. -/
theorem not_isLeftExact_maxMap :
    ¬ IsLimitDiagram (productSpanOfSquare ((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ 𝟙 Δ[1]) ≫ maxMap)) ∧
    ¬ IsLeftExact maxMap ∧
    ¬ IsPointwiseRightKanFromBoundary maxMap := by
  have hNotProd : ¬ IsLimitDiagram (productSpanOfSquare ((𝟙 (Δ[1] : SSet.{0}) ⊗ₘ 𝟙 Δ[1]) ≫ maxMap)) := by
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    have hFin11 : IsFinal (Δ[1] : SSet.{0}) (maxMap.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      have h11 : maxMap.app (op ⦋0⦌) (squareShapeVertex 1 1) = v1 :=
        (maxMap_app_zero_eq_v1 v1 v1).2 (Or.inl rfl)
      rw [h11]; exact isFinal_v1
    rw [← isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal maxMap hFin11]
    change ¬ IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ maxMap)
    rw [isLimitDiagram_deltaOne_iff]
    intro hiff
    let a₀ : (simplicialJoin (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})) _⦋0⦌ :=
      (simplicialJoinInl (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
    have hApexSq : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌) a₀ = (v0, v0) := by
      rcases join_vertex_cases (horn22LeftConeIsoSquare.{0}.inv.app (op ⦋0⦌) (v0, v0)) with
        ⟨a, ha⟩ | ⟨v, hv⟩
      · have ha0 : a = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
        rw [ha0] at ha
        have h := congrArg (fun f ↦ f.app (op ⦋0⦌) (v0, v0)) horn22LeftConeIsoSquare.{0}.inv_hom_id
        change horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
          (horn22LeftConeIsoSquare.{0}.inv.app (op ⦋0⦌) (v0, v0)) = (v0, v0) at h
        rw [← ha] at h
        exact h
      · let edge : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1] :=
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const v) ≫
            horn22LeftConeIsoSquare.{0}.hom
        have h0 : edge.app (op ⦋0⦌) v0 = horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌) a₀ := by
          have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ edge =
              simplicialJoinInl (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0}) ≫
                horn22LeftConeIsoSquare.{0}.hom := by
            dsimp only [edge]
            have hl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
            rw [← Category.assoc, ← Category.assoc, hl, simplicialJoinInl_naturality,
              Category.id_comp]
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hδ1
          have hδ1_0 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v0 := by
            apply stdSimplex.obj₀Equiv.injective; rfl
          change edge.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = _ at h
          rwa [hδ1_0] at h
        have h1 : edge.app (op ⦋0⦌) v1 = (v0, v0) := by
          have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ edge =
              SSet.const v ≫ simplicialJoinInr (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0}) ≫
                horn22LeftConeIsoSquare.{0}.hom := by
            dsimp only [edge]
            have hr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
            rw [← Category.assoc, ← Category.assoc, hr, simplicialJoinInr_naturality, Category.assoc]
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hδ0
          have hδ0_0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v1 := by
            apply stdSimplex.obj₀Equiv.injective; rfl
          change edge.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) =
            horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
              ((simplicialJoinInr (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌)
                ((SSet.const v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) at h
          have hcv : (SSet.const v : (Δ[0] : SSet.{0}) ⟶ (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = v := by
            simp
          rw [hδ0_0, hcv, hv] at h
          exact h.trans (congrArg (fun f ↦ f.app (op ⦋0⦌) (v0, v0))
            horn22LeftConeIsoSquare.{0}.inv_hom_id)
        have hm1 := deltaOne_edge_mono (edge ≫ fst (Δ[1] : SSet.{0}) Δ[1])
        have hm2 := deltaOne_edge_mono (edge ≫ snd (Δ[1] : SSet.{0}) Δ[1])
        change stdSimplex.obj₀Equiv ((edge.app (op ⦋0⦌) v0).1) ≤
          stdSimplex.obj₀Equiv ((edge.app (op ⦋0⦌) v1).1) at hm1
        change stdSimplex.obj₀Equiv ((edge.app (op ⦋0⦌) v0).2) ≤
          stdSimplex.obj₀Equiv ((edge.app (op ⦋0⦌) v1).2) at hm2
        rw [h0, h1] at hm1 hm2
        exact Prod.ext
          (stdSimplex.obj₀Equiv.injective (Fin.le_zero_iff.1 hm1))
          (stdSimplex.obj₀Equiv.injective (Fin.le_zero_iff.1 hm2))
    have hBase : ∀ v : (horn 2 (2 : Fin 3) : SSet.{0}) _⦋0⦌,
        (horn22LeftConeIsoSquare.hom ≫ maxMap).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌) v) = v1 := by
      intro v
      have hne : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌) v) ≠
          (v0, v0) := by
        intro heq
        have hinj := (ConcreteCategory.bijective_of_isIso
          (horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌))).1 (heq.trans hApexSq.symm)
        exact join_inl_ne_inr (stdSimplex.obj₀Equiv.symm 0) v hinj.symm
      change maxMap.app (op ⦋0⦌) (horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌) v)) = v1
      rcases hpt : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{0}) (horn 2 (2 : Fin 3) : SSet.{0})).app (op ⦋0⦌) v) with ⟨p₁, p₂⟩
      rw [maxMap_app_zero_eq_v1]
      rcases deltaOne_vertex_cases p₁ with rfl | rfl
      · rcases deltaOne_vertex_cases p₂ with rfl | rfl
        · exact absurd hpt hne
        · exact Or.inr rfl
      · exact Or.inl rfl
    have hApex : (horn22LeftConeIsoSquare.hom ≫ maxMap).app (op ⦋0⦌) a₀ = v0 := by
      change maxMap.app (op ⦋0⦌) (horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌) a₀) = v0
      rw [hApexSq]
      apply stdSimplex.obj₀Equiv.injective; rfl
    have h := hiff.2 hBase
    rw [hApex] at h
    exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)
  have hTFAE := productFiniteLimits_isLeftExact_tfae
    admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne
    admitsFiniteColimits_op_deltaOne maxMap
  have hNotLE : ¬ IsLeftExact maxMap := by
    intro hLE
    have h2 := (hTFAE.out 1 2).1 hLE
    exact hNotProd (h2.2.2 (𝟙 Δ[1]) (𝟙 Δ[1]) isFinal_v1 isFinal_v1)
  have hNotKan : ¬ IsPointwiseRightKanFromBoundary maxMap := by
    intro hKan
    have h13 := hTFAE.out 1 3
    exact hNotLE (h13.2 ⟨isLeftExact_maxMap_slices.1, isLeftExact_maxMap_slices.2, hKan⟩)
  exact ⟨hNotProd, hNotLE, hNotKan⟩

/-- **Negative control 2 (HTT Lemma 7.3.3.4):** `constZeroMap` fails slice preservation (sending
the final object `(1, 1)` to `0`), hence neither its slice restriction nor `constZeroMap` itself
is `IsLeftExact`. -/
theorem not_isLeftExact_constZeroMap :
    ¬ IsLeftExact (((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ constZeroMap) ∧
    ¬ IsLeftExact constZeroMap := by
  let : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).Quasicategory := quasicategory_tensor _ _
  have hNotLE : ¬ IsLeftExact constZeroMap := by
    intro hLE
    have hCD : AdmitsFiniteColimits ((Δ[1] : SSet.{0}) ⊗ Δ[1]).op :=
      admitsFiniteColimits_op_prod admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne
    have hPres := (isLeftExact_iff_preservesFiniteLimitDiagrams hCD constZeroMap).1 hLE
    have hFin : IsFinal (Δ[1] : SSet.{0}) (constZeroMap.app (op ⦋0⦌) (v1, v1)) :=
      isFinal_map_of_preservesFiniteLimitDiagrams hPres
        ((isFinal_prod_iff v1 v1).2 ⟨isFinal_v1, isFinal_v1⟩)
    exact not_isFinal_v0 hFin
  have hNotSlice : ¬ IsLeftExact (((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1]) ≫ constZeroMap) := by
    intro hSlice
    let : SSet.KanComplex (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) :=
      (fullSubcategory_stronglyFinal_contractibleKan
        ⟨SSet.HomotopyCategory.mk v1, (stronglyFinal_iff_isFinal _).2 isFinal_v1⟩).1
    let : ((finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) ⊗ Δ[1]).Quasicategory :=
      quasicategory_tensor _ _
    have hv1_mem : v1 ∈ (finalObjectsSubcategory (Δ[1] : SSet.{0})).obj (op ⦋0⦌) := by
      rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact isFinal_v1
    have hL_adm : AdmitsFiniteColimits ((finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) ⊗ Δ[1]).op :=
      admitsFiniteColimits_op_prod finalSub_admitsFiniteLimits admitsFiniteColimits_op_deltaOne
    have hPres := (isLeftExact_iff_preservesFiniteLimitDiagrams hL_adm _).1 hSlice
    have hFin_sub : IsFinal (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) ⟨v1, hv1_mem⟩ := by
      intro n f _
      obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.finalVertices_boundaryFilling ⟨v1, isFinal_v1⟩
        (n + 1) (f ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal (Δ[1] : SSet.{0}))).hom)
      refine ⟨g ≫ (SSet.Subcomplex.eqToIso (fullSubcategory_stronglyFinal (Δ[1] : SSet.{0}))).inv, ?_⟩
      rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hFin := isFinal_map_of_preservesFiniteLimitDiagrams hPres
      ((isFinal_prod_iff (⟨v1, hv1_mem⟩ : (finalObjectsSubcategory (Δ[1] : SSet.{0}) : SSet.{0}) _⦋0⦌) v1).2
        ⟨hFin_sub, isFinal_v1⟩)
    exact not_isFinal_v0 hFin
  exact ⟨hNotSlice, hNotLE⟩

end

end HigherToposTheory.Examples.ProductFiniteLimits
