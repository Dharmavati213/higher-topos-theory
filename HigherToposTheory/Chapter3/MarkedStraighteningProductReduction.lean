module

public import HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import HigherToposTheory.Chapter3.MarkedAnodyne
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Order.Prod.Lex.Basic

/-!
# Spine inclusions and cellular reduction for marked straightening products

This file supplies the cellular reduction of **HTT Proposition 3.2.1.13**
(April 9, 2017, printed pp. 176–177,
[PDF pp. 194–195](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194)):

* The spine subcomplex `spineSubcomplex n ⊆ Δ[n]`, which is 1-dimensional
  (`hasDimensionLT_spineSubcomplex`) and whose inclusion into `Δ[n]` is inner anodyne
  (`innerAnodyneExtensions_spineSubcomplex_ι`) via a single regular inner pairing.
* General cellular induction in `MarkedSSetOver S`
  (`MarkedSSet.absoluteCartesianEquivalences_markedOver_of_edge`), reducing a natural
  transformation between colimit-preserving, cofibration-preserving, and
  marked-anodyne-preserving functors `MarkedSSetOver S ⥤ MarkedSSet` to the point
  `Δ[0]♭` and the unmarked and marked edges `Δ[1]♭`, `Δ[1]♯`.
* Two-variable reduction of `coherentMarkedStraighteningProductComparison` to pairs of
  points and edges
  (`coherentMarkedStraighteningProductComparison_cartesianEquivalence_of_point_and_edge`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Spine subcomplex of `Δ[n]` and its inner-anodyne inclusion -/

section Spine

/-- The spine subcomplex `Δ^{0,1} ∪ Δ^{1,2} ∪ … ∪ Δ^{n-1,n} ⊆ Δ[n]`, consisting of
simplices whose vertices span at most two consecutive elements of `Fin (n + 1)`. -/
@[expose] def spineSubcomplex (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex where
  obj d := {α | ∀ i j : Fin (d.unop.len + 1),
    ((stdSimplex.objEquiv α).toOrderHom j).val ≤ ((stdSimplex.objEquiv α).toOrderHom i).val + 1}
  map {_ _} f _ hα i j := hα (f.unop.toOrderHom i) (f.unop.toOrderHom j)

/-- The spine of `Δ[n]` has dimension `< 2` (i.e. at most 1-dimensional). -/
instance hasDimensionLT_spineSubcomplex (n : ℕ) :
    (spineSubcomplex.{u} n : SSet.{u}).HasDimensionLT 2 where
  degenerate_eq_top d hd := by
    ext ⟨α, hα⟩
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    by_contra hnd
    have hnd' : α ∈ (Δ[n] : SSet.{u}).nonDegenerate d :=
      ((spineSubcomplex n).mem_nonDegenerate_iff (⟨α, hα⟩ : (spineSubcomplex n : SSet.{u}) _⦋d⦌)).1 hnd
    have hmono : StrictMono (stdSimplex.objEquiv α).toOrderHom :=
      (stdSimplex.mem_nonDegenerate_iff_strictMono α).1 hnd'
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    let i2 : Fin (d + 1) := ⟨2, by omega⟩
    have h01 : ((stdSimplex.objEquiv α).toOrderHom i0).val <
        ((stdSimplex.objEquiv α).toOrderHom i1).val :=
      hmono (Fin.mk_lt_mk.2 (by omega))
    have h12 : ((stdSimplex.objEquiv α).toOrderHom i1).val <
        ((stdSimplex.objEquiv α).toOrderHom i2).val :=
      hmono (Fin.mk_lt_mk.2 (by omega))
    have hle := hα i0 i2
    omega

private def spineVertexSet {n : ℕ} (x : (spineSubcomplex.{u} n).N) : Finset (Fin (n + 1)) :=
  (stdSimplex.nonDegenerateEquiv' ⟨x.simplex, x.nonDegenerate⟩).val

private theorem spineVertexSet_card {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    (spineVertexSet x).card = x.dim + 1 :=
  (stdSimplex.nonDegenerateEquiv' ⟨x.simplex, x.nonDegenerate⟩).property

private theorem spineVertexSet_nonempty {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    (spineVertexSet x).Nonempty :=
  Finset.card_pos.1 (by rw [spineVertexSet_card]; omega)

private theorem mem_spineVertexSet_iff {n : ℕ} (x : (spineSubcomplex.{u} n).N) (k : Fin (n + 1)) :
    k ∈ spineVertexSet x ↔ ∃ i : Fin (x.dim + 1), (stdSimplex.objEquiv x.simplex).toOrderHom i = k :=
  stdSimplex.nonDegenerateEquiv'_iff ⟨x.simplex, x.nonDegenerate⟩ k

private theorem spineVertexSet_strictMono {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    StrictMono (stdSimplex.objEquiv x.simplex).toOrderHom :=
  (stdSimplex.mem_nonDegenerate_iff_strictMono x.simplex).1 x.nonDegenerate

private theorem spineVertexSet_min'_eq {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    (spineVertexSet x).min' (spineVertexSet_nonempty x) =
      (stdSimplex.objEquiv x.simplex).toOrderHom 0 := by
  apply (Finset.min'_eq_iff _ _ _).2
  refine ⟨(mem_spineVertexSet_iff x _).2 ⟨0, rfl⟩, fun k hk ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_spineVertexSet_iff x k).1 hk
  exact (spineVertexSet_strictMono x).monotone (Fin.zero_le i)

private theorem spineVertexSet_max'_eq {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    (spineVertexSet x).max' (spineVertexSet_nonempty x) =
      (stdSimplex.objEquiv x.simplex).toOrderHom (Fin.last x.dim) := by
  apply (Finset.max'_eq_iff _ _ _).2
  refine ⟨(mem_spineVertexSet_iff x _).2 ⟨Fin.last x.dim, rfl⟩, fun k hk ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_spineVertexSet_iff x k).1 hk
  exact (spineVertexSet_strictMono x).monotone (Fin.le_last i)

private theorem spineVertexSet_gap {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    ((spineVertexSet x).min' (spineVertexSet_nonempty x)).val + 2 ≤
      ((spineVertexSet x).max' (spineVertexSet_nonempty x)).val := by
  by_contra h
  apply x.notMem
  intro i j
  have hi : (spineVertexSet x).min' (spineVertexSet_nonempty x) ≤
      (stdSimplex.objEquiv x.simplex).toOrderHom i :=
    Finset.min'_le _ _ ((mem_spineVertexSet_iff x _).2 ⟨i, rfl⟩)
  have hj : (stdSimplex.objEquiv x.simplex).toOrderHom j ≤
      (spineVertexSet x).max' (spineVertexSet_nonempty x) :=
    Finset.le_max' _ _ ((mem_spineVertexSet_iff x _).2 ⟨j, rfl⟩)
  change ((spineVertexSet x).min' _).val ≤ ((stdSimplex.objEquiv x.simplex).toOrderHom i).val at hi
  change ((stdSimplex.objEquiv x.simplex).toOrderHom j).val ≤ ((spineVertexSet x).max' _).val at hj
  omega

private def spineNextVertex {n : ℕ} (x : (spineSubcomplex.{u} n).N) : Fin (n + 1) :=
  ⟨((spineVertexSet x).min' (spineVertexSet_nonempty x)).val + 1, by
    have hgap := spineVertexSet_gap x
    have hmax := ((spineVertexSet x).max' (spineVertexSet_nonempty x)).isLt
    omega⟩

private theorem spineVertexSet_injective {n : ℕ} {x y : (spineSubcomplex.{u} n).N}
    (h : spineVertexSet x = spineVertexSet y) : x = y := by
  have hd : x.dim = y.dim := by
    have hc := congrArg Finset.card h
    rw [spineVertexSet_card, spineVertexSet_card] at hc
    omega
  rw [Subcomplex.N.eq_iff_sMk_eq]
  obtain ⟨dx, ax, hax, hax', rfl⟩ := Subcomplex.N.mk_surjective x
  obtain ⟨dy, ay, hay, hay', rfl⟩ := Subcomplex.N.mk_surjective y
  dsimp at hd
  subst hd
  have heq : (⟨ax, hax⟩ : (Δ[n] : SSet.{u}).nonDegenerate dx) = ⟨ay, hay⟩ :=
    stdSimplex.nonDegenerateEquiv'.injective (Subtype.ext h)
  cases heq
  rfl

private theorem spineVertexSet_subset_of_le {n : ℕ} {x y : (spineSubcomplex.{u} n).N}
    (h : x ≤ y) : spineVertexSet x ⊆ spineVertexSet y := by
  have hS : S.mk x.simplex ≤ S.mk y.simplex := h
  rw [S.le_def, Subfunctor.ofSection_le_iff] at hS
  obtain ⟨f, hf⟩ := hS
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_spineVertexSet_iff x k).1 hk
  rw [← hf]
  exact (mem_spineVertexSet_iff y _).2 ⟨f.unop.toOrderHom i, rfl⟩

private def spineOfFinset {n : ℕ} (s : Finset (Fin (n + 1))) (hne : s.Nonempty)
    (hgap : (s.min' hne).val + 2 ≤ (s.max' hne).val) :
    (spineSubcomplex.{u} n).N := by
  let d : ℕ := s.card - 1
  have hcard : s.card = d + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hne)).symm
  let σ := stdSimplex.nonDegenerateEquiv'.symm ⟨s, hcard⟩
  refine Subcomplex.N.mk (A := spineSubcomplex.{u} n) σ.1 σ.2 ?_
  intro hmem
  have him : ∀ k ∈ s, ∃ i : Fin (d + 1), (stdSimplex.objEquiv σ.1).toOrderHom i = k := by
    intro k hk
    have hk' : k ∈ (stdSimplex.nonDegenerateEquiv' σ).val := by
      simpa only [σ, Equiv.apply_symm_apply] using hk
    exact (stdSimplex.nonDegenerateEquiv'_iff σ k).1 hk'
  obtain ⟨i, hi⟩ := him (s.min' hne) (Finset.min'_mem s hne)
  obtain ⟨j, hj⟩ := him (s.max' hne) (Finset.max'_mem s hne)
  have hle := hmem i j
  rw [hi, hj] at hle
  omega

private theorem spineVertexSet_spineOfFinset {n : ℕ} (s : Finset (Fin (n + 1))) (hne : s.Nonempty)
    (hgap : (s.min' hne).val + 2 ≤ (s.max' hne).val) :
    spineVertexSet (spineOfFinset.{u} s hne hgap) = s := by
  unfold spineVertexSet spineOfFinset
  change (stdSimplex.nonDegenerateEquiv'
    (stdSimplex.nonDegenerateEquiv'.symm ⟨s, _⟩)).val = s
  rw [Equiv.apply_symm_apply]

private theorem min'_insert_spineNext {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    (insert (spineNextVertex x) (spineVertexSet x)).min' (Finset.insert_nonempty _ _) =
      (spineVertexSet x).min' (spineVertexSet_nonempty x) := by
  apply (Finset.min'_eq_iff _ _ _).2
  refine ⟨Finset.mem_insert_of_mem (Finset.min'_mem _ _), fun k hk ↦ ?_⟩
  rcases Finset.mem_insert.1 hk with rfl | hk
  · exact Nat.le_succ _
  · exact Finset.min'_le _ _ hk

private theorem max'_insert_spineNext {n : ℕ} (x : (spineSubcomplex.{u} n).N) :
    (insert (spineNextVertex x) (spineVertexSet x)).max' (Finset.insert_nonempty _ _) =
      (spineVertexSet x).max' (spineVertexSet_nonempty x) := by
  apply (Finset.max'_eq_iff _ _ _).2
  refine ⟨Finset.mem_insert_of_mem (Finset.max'_mem _ _), fun k hk ↦ ?_⟩
  rcases Finset.mem_insert.1 hk with rfl | hk
  · have hgap := spineVertexSet_gap x
    change ((spineVertexSet x).min' _).val + 1 ≤ ((spineVertexSet x).max' _).val
    omega
  · exact Finset.le_max' _ _ hk

private theorem min'_mem_erase_spineNext {n : ℕ} (y : (spineSubcomplex.{u} n).N) :
    (spineVertexSet y).min' (spineVertexSet_nonempty y) ∈
      (spineVertexSet y).erase (spineNextVertex y) := by
  refine Finset.mem_erase.2 ⟨?_, Finset.min'_mem _ _⟩
  intro h
  have hv := congrArg Fin.val h
  simp only [spineNextVertex] at hv
  omega

private theorem max'_mem_erase_spineNext {n : ℕ} (y : (spineSubcomplex.{u} n).N) :
    (spineVertexSet y).max' (spineVertexSet_nonempty y) ∈
      (spineVertexSet y).erase (spineNextVertex y) := by
  refine Finset.mem_erase.2 ⟨?_, Finset.max'_mem _ _⟩
  intro h
  have hv := congrArg Fin.val h
  have hgap := spineVertexSet_gap y
  simp only [spineNextVertex] at hv
  omega

private theorem min'_erase_spineNext {n : ℕ} (y : (spineSubcomplex.{u} n).N) :
    ((spineVertexSet y).erase (spineNextVertex y)).min' ⟨_, min'_mem_erase_spineNext y⟩ =
      (spineVertexSet y).min' (spineVertexSet_nonempty y) :=
  (Finset.min'_eq_iff _ _ _).2 ⟨min'_mem_erase_spineNext y, fun _ hk ↦
    Finset.min'_le _ _ (Finset.mem_of_mem_erase hk)⟩

private theorem max'_erase_spineNext {n : ℕ} (y : (spineSubcomplex.{u} n).N) :
    ((spineVertexSet y).erase (spineNextVertex y)).max' ⟨_, min'_mem_erase_spineNext y⟩ =
      (spineVertexSet y).max' (spineVertexSet_nonempty y) :=
  (Finset.max'_eq_iff _ _ _).2 ⟨max'_mem_erase_spineNext y, fun _ hk ↦
    Finset.le_max' _ _ (Finset.mem_of_mem_erase hk)⟩

private def spinePairing (n : ℕ) : (spineSubcomplex.{u} n).Pairing where
  I := {x | spineNextVertex x ∈ spineVertexSet x}
  II := {x | spineNextVertex x ∉ spineVertexSet x}
  inter := Set.ext fun x ↦ by simp
  union := Set.ext fun x ↦ by simp [em]
  p :=
    { toFun := fun ⟨x, _⟩ ↦
        let s := insert (spineNextVertex x) (spineVertexSet x)
        have hne : s.Nonempty := Finset.insert_nonempty _ _
        have hgap : (s.min' hne).val + 2 ≤ (s.max' hne).val := by
          rw [min'_insert_spineNext, max'_insert_spineNext]; exact spineVertexSet_gap x
        ⟨spineOfFinset s hne hgap, by
          change spineNextVertex (spineOfFinset s hne hgap) ∈ spineVertexSet (spineOfFinset s hne hgap)
          rw [spineVertexSet_spineOfFinset]
          have hnext : spineNextVertex (spineOfFinset s hne hgap) = spineNextVertex x := by
            apply Fin.ext
            change ((spineVertexSet (spineOfFinset s hne hgap)).min' _).val + 1 =
              ((spineVertexSet x).min' _).val + 1
            congr 1
            have hs : spineVertexSet (spineOfFinset s hne hgap) = s := spineVertexSet_spineOfFinset s hne hgap
            exact congrArg Fin.val ((Finset.min'_eq_iff _ _ _).2
              ⟨by rw [hs]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _), fun k hk ↦ by
                rw [hs] at hk
                rcases Finset.mem_insert.1 hk with rfl | hk
                · exact Nat.le_succ _
                · exact Finset.min'_le _ _ hk⟩)
          rw [hnext]
          exact Finset.mem_insert_self _ _⟩
      invFun := fun ⟨y, _⟩ ↦
        let s := (spineVertexSet y).erase (spineNextVertex y)
        have hne : s.Nonempty := ⟨_, min'_mem_erase_spineNext y⟩
        have hgap : (s.min' hne).val + 2 ≤ (s.max' hne).val := by
          rw [min'_erase_spineNext, max'_erase_spineNext]; exact spineVertexSet_gap y
        ⟨spineOfFinset s hne hgap, by
          change spineNextVertex (spineOfFinset s hne hgap) ∉ spineVertexSet (spineOfFinset s hne hgap)
          rw [spineVertexSet_spineOfFinset]
          have hnext : spineNextVertex (spineOfFinset s hne hgap) = spineNextVertex y := by
            apply Fin.ext
            change ((spineVertexSet (spineOfFinset s hne hgap)).min' _).val + 1 =
              ((spineVertexSet y).min' _).val + 1
            congr 1
            have hs : spineVertexSet (spineOfFinset s hne hgap) = s := spineVertexSet_spineOfFinset s hne hgap
            exact congrArg Fin.val ((Finset.min'_eq_iff _ _ _).2
              ⟨by rw [hs]; exact min'_mem_erase_spineNext y, fun k hk ↦ by
                rw [hs] at hk
                exact Finset.min'_le _ _ (Finset.mem_of_mem_erase hk)⟩)
          rw [hnext]
          exact Finset.notMem_erase _ _⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        apply spineVertexSet_injective
        dsimp only
        refine (spineVertexSet_spineOfFinset _ _ _).trans ?_
        let s := insert (spineNextVertex x) (spineVertexSet x)
        let hne : s.Nonempty := Finset.insert_nonempty _ _
        let hgap : (s.min' hne).val + 2 ≤ (s.max' hne).val := by
          rw [min'_insert_spineNext, max'_insert_spineNext]; exact spineVertexSet_gap x
        let z := spineOfFinset s hne hgap
        have hs : spineVertexSet z = s := spineVertexSet_spineOfFinset s hne hgap
        have hnext : spineNextVertex z = spineNextVertex x := by
          apply Fin.ext
          change ((spineVertexSet z).min' _).val + 1 = ((spineVertexSet x).min' _).val + 1
          congr 1
          exact congrArg Fin.val ((Finset.min'_eq_iff _ _ _).2
            ⟨by rw [hs]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _), fun k hk ↦ by
              rw [hs] at hk
              rcases Finset.mem_insert.1 hk with rfl | hk
              · exact Nat.le_succ _
              · exact Finset.min'_le _ _ hk⟩)
        change (spineVertexSet z).erase (spineNextVertex z) = spineVertexSet x
        rw [hnext, hs]
        exact Finset.erase_insert hx
      right_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext
        apply spineVertexSet_injective
        dsimp only
        refine (spineVertexSet_spineOfFinset _ _ _).trans ?_
        let s := (spineVertexSet y).erase (spineNextVertex y)
        let hne : s.Nonempty := ⟨_, min'_mem_erase_spineNext y⟩
        let hgap : (s.min' hne).val + 2 ≤ (s.max' hne).val := by
          rw [min'_erase_spineNext, max'_erase_spineNext]; exact spineVertexSet_gap y
        let z := spineOfFinset s hne hgap
        have hs : spineVertexSet z = s := spineVertexSet_spineOfFinset s hne hgap
        have hnext : spineNextVertex z = spineNextVertex y := by
          apply Fin.ext
          change ((spineVertexSet z).min' _).val + 1 = ((spineVertexSet y).min' _).val + 1
          congr 1
          exact congrArg Fin.val ((Finset.min'_eq_iff _ _ _).2
            ⟨by rw [hs]; exact min'_mem_erase_spineNext y, fun k hk ↦ by
              rw [hs] at hk
              exact Finset.min'_le _ _ (Finset.mem_of_mem_erase hk)⟩)
        change insert (spineNextVertex z) (spineVertexSet z) = spineVertexSet y
        rw [hnext, hs]
        exact Finset.insert_erase hy }

private theorem spineVertexSet_pairing_p {n : ℕ} (x : (spinePairing.{u} n).II) :
    spineVertexSet ((spinePairing n).p x).1 =
      insert (spineNextVertex x.1) (spineVertexSet x.1) :=
  spineVertexSet_spineOfFinset (insert (spineNextVertex x.1) (spineVertexSet x.1))
    (Finset.insert_nonempty _ _)
    (by rw [min'_insert_spineNext, max'_insert_spineNext]; exact spineVertexSet_gap x.1)

private theorem spinePairing_dim_p {n : ℕ} (x : (spinePairing.{u} n).II) :
    ((spinePairing n).p x).1.dim = x.1.dim + 1 := by
  have hc := congrArg Finset.card (spineVertexSet_pairing_p x)
  rw [spineVertexSet_card, Finset.card_insert_of_notMem x.2, spineVertexSet_card] at hc
  omega

private theorem s_cast_eval {n d d' : ℕ} (a : (Δ[n] : SSet.{u}) _⦋d⦌) (h : d = d')
    (i : Fin (d' + 1)) :
    (stdSimplex.objEquiv ((S.mk a).cast h).simplex).toOrderHom i =
      (stdSimplex.objEquiv a).toOrderHom (Fin.cast (congrArg (· + 1) h.symm) i) := by
  subst h
  rfl

private theorem spinePairing_cast_eval {n : ℕ} (x : (spinePairing.{u} n).II)
    (i : Fin (x.1.dim + 2)) :
    let y := ((spinePairing n).p x).1
    (stdSimplex.objEquiv (y.toS.cast (spinePairing_dim_p x)).simplex).toOrderHom i =
      (stdSimplex.objEquiv y.simplex).toOrderHom
        (Fin.cast (congrArg (· + 1) (spinePairing_dim_p x).symm) i) :=
  s_cast_eval _ (spinePairing_dim_p x) i

private theorem spinePairing_face_one {n : ℕ} (x : (spinePairing.{u} n).II) :
    let y := ((spinePairing n).p x).1
    (Δ[n] : SSet.{u}).δ (1 : Fin (x.1.dim + 2))
      (y.toS.cast (spinePairing_dim_p x)).simplex = x.1.simplex := by
  intro y
  let y_cast := (y.toS.cast (spinePairing_dim_p x)).simplex
  have hcast := spinePairing_cast_eval x
  have hmono_y : StrictMono (stdSimplex.objEquiv y_cast).toOrderHom := by
    intro i j hij
    rw [hcast i, hcast j]
    exact spineVertexSet_strictMono y hij
  have hy_set : Finset.univ.image (stdSimplex.objEquiv y_cast).toOrderHom =
      insert (spineNextVertex x.1) (spineVertexSet x.1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← spineVertexSet_pairing_p x, mem_spineVertexSet_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast (congrArg (· + 1) (spinePairing_dim_p x).symm) i, (hcast i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast (congrArg (· + 1) (spinePairing_dim_p x)) i, by
        rw [hcast]; simp⟩
  have h0 : (stdSimplex.objEquiv y_cast).toOrderHom 0 =
      (spineVertexSet x.1).min' (spineVertexSet_nonempty x.1) := by
    rw [hcast 0]
    have hmin_y : (spineVertexSet y).min' (spineVertexSet_nonempty y) =
        (spineVertexSet x.1).min' (spineVertexSet_nonempty x.1) := by
      apply (Finset.min'_eq_iff _ _ _).2
      refine ⟨by rw [spineVertexSet_pairing_p]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _),
        fun k hk ↦ ?_⟩
      rw [spineVertexSet_pairing_p] at hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Nat.le_succ _
      · exact Finset.min'_le _ _ hk
    rw [← hmin_y, spineVertexSet_min'_eq y]
    rfl
  have h1 : (stdSimplex.objEquiv y_cast).toOrderHom (1 : Fin (x.1.dim + 2)) =
      spineNextVertex x.1 := by
    have hmem : spineNextVertex x.1 ∈ Finset.univ.image (stdSimplex.objEquiv y_cast).toOrderHom := by
      rw [hy_set]; exact Finset.mem_insert_self _ _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
    have hgt : (0 : Fin (x.1.dim + 2)) < j := by
      by_contra hle
      have hj0 : j = 0 := Fin.le_zero_iff.1 (not_lt.1 hle)
      subst hj0
      rw [h0] at hj
      have hv := congrArg Fin.val hj
      simp only [spineNextVertex] at hv
      omega
    have h1val : (1 : Fin (x.1.dim + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have h1le : (1 : Fin (x.1.dim + 2)) ≤ j := by
      change (1 : Fin (x.1.dim + 2)).val ≤ j.val
      change 0 < j.val at hgt
      omega
    have hval1 : ((stdSimplex.objEquiv y_cast).toOrderHom 0).val <
        ((stdSimplex.objEquiv y_cast).toOrderHom 1).val :=
      hmono_y (Fin.lt_def.2 (by rw [Fin.val_zero, h1val]; omega))
    have hval2 : ((stdSimplex.objEquiv y_cast).toOrderHom 1).val ≤
        ((stdSimplex.objEquiv y_cast).toOrderHom j).val :=
      hmono_y.monotone h1le
    rw [h0] at hval1
    rw [hj] at hval2
    apply Fin.ext
    simp only [spineNextVertex] at hval2 ⊢
    omega
  have hnd : (Δ[n] : SSet.{u}).δ (1 : Fin (x.1.dim + 2)) y_cast ∈
      (Δ[n] : SSet.{u}).nonDegenerate x.1.dim := by
    rw [stdSimplex.mem_nonDegenerate_iff_strictMono]
    exact hmono_y.comp (Fin.strictMono_succAbove (1 : Fin (x.1.dim + 2)))
  have heq : (⟨(Δ[n] : SSet.{u}).δ (1 : Fin (x.1.dim + 2)) y_cast, hnd⟩ :
      (Δ[n] : SSet.{u}).nonDegenerate x.1.dim) = ⟨x.1.simplex, x.1.nonDegenerate⟩ := by
    apply stdSimplex.nonDegenerateEquiv'.injective
    apply Subtype.ext
    ext k
    rw [stdSimplex.nonDegenerateEquiv'_iff]
    change (∃ i : Fin (x.1.dim + 1),
      (stdSimplex.objEquiv y_cast).toOrderHom ((1 : Fin (x.1.dim + 2)).succAbove i) = k) ↔
      k ∈ spineVertexSet x.1
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : (stdSimplex.objEquiv y_cast).toOrderHom ((1 : Fin (x.1.dim + 2)).succAbove i) ∈
          insert (spineNextVertex x.1) (spineVertexSet x.1) := by
        rw [← hy_set]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_insert.1 hmem with h | h
      · exfalso
        have hinj : ((1 : Fin (x.1.dim + 2)).succAbove i) = 1 :=
          hmono_y.injective (h.trans h1.symm)
        exact Fin.succAbove_ne 1 i hinj
      · exact h
    · intro hk
      have hmem : k ∈ Finset.univ.image (stdSimplex.objEquiv y_cast).toOrderHom := by
        rw [hy_set]; exact Finset.mem_insert_of_mem hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hmem
      have hne : j ≠ 1 := by
        intro hj
        subst hj
        rw [h1] at hk
        exact x.2 hk
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, rfl⟩
  exact congrArg Subtype.val heq

private instance spinePairing_isProper (n : ℕ) : (spinePairing.{u} n).IsProper where
  isUniquelyCodimOneFace x := by
    let y := ((spinePairing n).p x).1
    have hdim : y.dim = x.1.dim + 1 := spinePairing_dim_p x
    rw [← S.cast_eq_self y.toS hdim]
    change S.IsUniquelyCodimOneFace (S.mk x.1.simplex) (S.mk (y.toS.cast hdim).simplex)
    rw [S.IsUniquelyCodimOneFace.iff]
    refine ⟨1, spinePairing_face_one x, fun j hj ↦ ?_⟩
    by_contra hne
    have hcast := spinePairing_cast_eval x
    have hsub : Finset.univ.image (stdSimplex.objEquiv (y.toS.cast hdim).simplex).toOrderHom =
        insert (spineNextVertex x.1) (spineVertexSet x.1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← spineVertexSet_pairing_p x, mem_spineVertexSet_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.cast (congrArg (· + 1) hdim.symm) i, (hcast i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.cast (congrArg (· + 1) hdim) i, by rw [hcast]; simp⟩
    have hmem1 : spineNextVertex x.1 ∈
        Finset.univ.image (stdSimplex.objEquiv (y.toS.cast hdim).simplex).toOrderHom := by
      rw [hsub]; exact Finset.mem_insert_self _ _
    obtain ⟨r, _, hr⟩ := Finset.mem_image.1 hmem1
    have hr_eq : r = 1 := by
      by_contra hr1
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hr1
      have hmx : spineNextVertex x.1 ∈ spineVertexSet x.1 := by
        rw [← hr, ← hk, mem_spineVertexSet_iff]
        refine ⟨k, ?_⟩
        rw [← spinePairing_face_one x]
        rfl
      exact x.2 hmx
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have hmem : spineNextVertex x.1 ∈ spineVertexSet x.1 := by
      rw [← hr, hr_eq, ← hi, mem_spineVertexSet_iff]
      refine ⟨i, ?_⟩
      rw [← hj]
      rfl
    exact x.2 hmem

private instance spinePairing_isInner (n : ℕ) : (spinePairing.{u} n).IsInner where
  ne_zero x {d} hd := by
    subst hd
    have hidx : ((spinePairing n).isUniquelyCodimOneFace x).index rfl = (1 : Fin (x.1.dim + 2)) :=
      (((spinePairing n).isUniquelyCodimOneFace x).δ_eq_iff rfl 1).1
        (spinePairing_face_one x) |>.symm
    rw [hidx]
    intro h
    have hv := congrArg Fin.val h
    have h1 : (1 : Fin (x.1.dim + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, Fin.val_zero] at hv
    omega
  ne_last x {d} hd := by
    subst hd
    have hidx : ((spinePairing n).isUniquelyCodimOneFace x).index rfl = (1 : Fin (x.1.dim + 2)) :=
      (((spinePairing n).isUniquelyCodimOneFace x).δ_eq_iff rfl 1).1
        (spinePairing_face_one x) |>.symm
    rw [hidx]
    have hdim_pos : 1 ≤ x.1.dim := by
      have hgap := spineVertexSet_gap x.1
      have hmin_lt_max : (spineVertexSet x.1).min' (spineVertexSet_nonempty x.1) <
          (spineVertexSet x.1).max' (spineVertexSet_nonempty x.1) := by
        change ((spineVertexSet x.1).min' _).val < ((spineVertexSet x.1).max' _).val
        omega
      have hcard : 2 ≤ (spineVertexSet x.1).card :=
        Finset.one_lt_card.2 ⟨_, Finset.min'_mem _ _, _, Finset.max'_mem _ _, ne_of_lt hmin_lt_max⟩
      rw [spineVertexSet_card] at hcard
      omega
    intro h
    have hv := congrArg Fin.val h
    have h1 : (1 : Fin (x.1.dim + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, Fin.val_last] at hv
    omega

private instance spinePairing_isRegular (n : ℕ) : (spinePairing.{u} n).IsRegular where
  wf := by
    let rank : (spinePairing.{u} n).II → ℕ ×ₗ ℕ := fun x ↦
      toLex (x.1.dim, n - ((spineVertexSet x.1).min' (spineVertexSet_nonempty x.1)).val)
    refine Subrelation.wf (r := InvImage (· < ·) rank) (fun {x y} hxy ↦ ?_)
      (InvImage.wf rank wellFounded_lt)
    have hsub : spineVertexSet x.1 ⊆ insert (spineNextVertex y.1) (spineVertexSet y.1) := by
      rw [← spineVertexSet_pairing_p y]
      exact spineVertexSet_subset_of_le (le_of_lt hxy.2)
    have hdim_le : x.1.dim ≤ y.1.dim := hxy.dim_le
    change Prod.Lex (· < ·) (· < ·)
      (x.1.dim, n - ((spineVertexSet x.1).min' (spineVertexSet_nonempty x.1)).val)
      (y.1.dim, n - ((spineVertexSet y.1).min' (spineVertexSet_nonempty y.1)).val)
    rcases lt_or_eq_of_le hdim_le with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]
      refine Prod.Lex.right _ ?_
      have hcard_x : (spineVertexSet x.1).card = (spineVertexSet y.1).card := by
        rw [spineVertexSet_card, spineVertexSet_card, heq]
      have hne_set : spineVertexSet x.1 ≠ spineVertexSet y.1 := fun h ↦
        hxy.1 (Subtype.ext (spineVertexSet_injective h))
      have hnext_mem : spineNextVertex y.1 ∈ spineVertexSet x.1 := by
        by_contra hnot
        have hsub' : spineVertexSet x.1 ⊆ spineVertexSet y.1 := by
          intro k hk
          rcases Finset.mem_insert.1 (hsub hk) with rfl | hk'
          · exact (hnot hk).elim
          · exact hk'
        exact hne_set (Finset.eq_of_subset_of_card_le hsub' (le_of_eq hcard_x.symm))
      have hmin_not : (spineVertexSet y.1).min' (spineVertexSet_nonempty y.1) ∉ spineVertexSet x.1 := by
        intro hmin_in
        have hmin_eq : (spineVertexSet x.1).min' (spineVertexSet_nonempty x.1) =
            (spineVertexSet y.1).min' (spineVertexSet_nonempty y.1) := by
          apply (Finset.min'_eq_iff _ _ _).2
          refine ⟨hmin_in, fun k hk ↦ ?_⟩
          rcases Finset.mem_insert.1 (hsub hk) with rfl | hk'
          · exact Nat.le_succ _
          · exact Finset.min'_le _ _ hk'
        have hnext_eq : spineNextVertex x.1 = spineNextVertex y.1 := by
          apply Fin.ext
          simp only [spineNextVertex, hmin_eq]
        exact x.2 (hnext_eq.symm ▸ hnext_mem)
      have hmin_gt : ((spineVertexSet y.1).min' (spineVertexSet_nonempty y.1)).val <
          ((spineVertexSet x.1).min' (spineVertexSet_nonempty x.1)).val := by
        have hmem := Finset.min'_mem (spineVertexSet x.1) (spineVertexSet_nonempty x.1)
        rcases Finset.mem_insert.1 (hsub hmem) with h | h
        · rw [h]; exact Nat.lt_succ_self _
        · have hle : (spineVertexSet y.1).min' (spineVertexSet_nonempty y.1) ≤
              (spineVertexSet x.1).min' (spineVertexSet_nonempty x.1) :=
            Finset.min'_le _ _ h
          have hne : (spineVertexSet y.1).min' (spineVertexSet_nonempty y.1) ≠
              (spineVertexSet x.1).min' (spineVertexSet_nonempty x.1) :=
            fun he ↦ hmin_not (he.symm ▸ hmem)
          exact Fin.lt_def.1 (lt_of_le_of_ne hle hne)
      have hlt_n : ((spineVertexSet x.1).min' (spineVertexSet_nonempty x.1)).val ≤ n :=
        Nat.le_of_lt_succ ((spineVertexSet x.1).min' (spineVertexSet_nonempty x.1)).isLt
      omega

/-- The spine inclusion `spineSubcomplex n ↪ Δ[n]` is inner anodyne for every `n : ℕ`. -/
theorem innerAnodyneExtensions_spineSubcomplex_ι (n : ℕ) :
    SSet.innerAnodyneExtensions (spineSubcomplex.{u} n).ι :=
  (spinePairing n).innerAnodyneExtensions

end Spine

/-! ### Cellular induction in `MarkedSSetOver S` -/

namespace MarkedSSet

variable {S : SSet.{u}}

private def isColimit_markedOver_of_forget {J : Type*} [Category J]
    {D : J ⥤ MarkedSSetOver S} {c : Cocone D}
    (hc : IsColimit ((Over.forget (sharp.obj S)).mapCocone c)) : IsColimit c where
  desc s := Over.homMk (hc.desc ((Over.forget (sharp.obj S)).mapCocone s)) (by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, hc.fac]
    exact (Over.w (s.ι.app j)).trans (Over.w (c.ι.app j)).symm)
  fac s j := Over.OverMorphism.ext (hc.fac ((Over.forget (sharp.obj S)).mapCocone s) j)
  uniq s m hm := Over.OverMorphism.ext
    (hc.uniq ((Over.forget (sharp.obj S)).mapCocone s) m.left fun j ↦
      congrArg Over.Hom.left (hm j))

private theorem isPushout_markedOver_of_forget
    {A B C D : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (w : f ≫ i = g ≫ j) (h : IsPushout f.left g.left i.left j.left) :
    IsPushout f g i j :=
  IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s ↦ Over.homMk (h.desc s.inl.left s.inr.left (congrArg Over.Hom.left s.condition)) (by
      apply h.hom_ext
      · rw [← Category.assoc, h.inl_desc, Over.w s.inl, Over.w i]
      · rw [← Category.assoc, h.inr_desc, Over.w s.inr, Over.w j]))
    (fun s ↦ Over.OverMorphism.ext (h.inl_desc _ _ _))
    (fun s ↦ Over.OverMorphism.ext (h.inr_desc _ _ _))
    (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (h.hom_ext
      ((congrArg Over.Hom.left hm₁).trans (h.inl_desc _ _ _).symm)
      ((congrArg Over.Hom.left hm₂).trans (h.inr_desc _ _ _).symm))))

private def flatOverCellDiag {X : SSet.{u}} (p : X ⟶ S) : ULift.{u} ℕ ⥤ MarkedSSetOver S where
  obj n := MarkedSSetOver.mk (flat.obj ((SSet.relativeCellComplex X).F.obj n.down))
    ((SSet.relativeCellComplex X).incl.app n.down ≫ p)
  map {m n} f := Over.homMk (flat.map ((SSet.relativeCellComplex X).F.map (homOfLE f.down.down))) (by
    apply MarkedSSet.hom_ext
    have hnat := (SSet.relativeCellComplex X).incl.naturality (homOfLE f.down.down)
    change (SSet.relativeCellComplex X).F.map (homOfLE f.down.down) ≫
      (SSet.relativeCellComplex X).incl.app n.down ≫ p =
      (SSet.relativeCellComplex X).incl.app m.down ≫ p
    rw [← Category.assoc]
    exact congrArg (· ≫ p) (hnat.trans (Category.comp_id _)))
  map_id n := Over.OverMorphism.ext (MarkedSSet.hom_ext (by
    change (SSet.relativeCellComplex X).F.map (𝟙 n.down) = 𝟙 _
    exact (SSet.relativeCellComplex X).F.map_id n.down))
  map_comp f g := Over.OverMorphism.ext (MarkedSSet.hom_ext (by
    change (SSet.relativeCellComplex X).F.map (homOfLE f.down.down ≫ homOfLE g.down.down) = _
    exact (SSet.relativeCellComplex X).F.map_comp _ _))

private def flatOverCellCocone {X : SSet.{u}} (p : X ⟶ S) :
    Cocone (flatOverCellDiag p) where
  pt := MarkedSSetOver.mk (flat.obj X) p
  ι :=
    { app := fun n ↦ Over.homMk (flat.map ((SSet.relativeCellComplex X).incl.app n.down))
        (MarkedSSet.hom_ext rfl)
      naturality := fun {m n} f ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext (by
        have hnat := (SSet.relativeCellComplex X).incl.naturality (homOfLE f.down.down)
        change (SSet.relativeCellComplex X).F.map (homOfLE f.down.down) ≫
          (SSet.relativeCellComplex X).incl.app n.down =
          (SSet.relativeCellComplex X).incl.app m.down ≫ 𝟙 _
        exact hnat)) }

private def isColimit_flatOverCellCocone {X : SSet.{u}} (p : X ⟶ S) :
    IsColimit (flatOverCellCocone p) := by
  apply isColimit_markedOver_of_forget
  let c₀ : Cocone (SSet.relativeCellComplex X).F :=
    { pt := X, ι := (SSet.relativeCellComplex X).incl }
  let hc₀ : IsColimit c₀ := (SSet.relativeCellComplex X).isColimit
  let hflat : IsColimit (flat.mapCocone c₀) := isColimitOfPreserves flat hc₀
  let toFlatCocone (s : Cocone (flatOverCellDiag p ⋙ Over.forget (sharp.obj S))) :
      Cocone ((SSet.relativeCellComplex X).F ⋙ flat) :=
    { pt := s.pt
      ι :=
        { app := fun n ↦ s.ι.app ⟨n⟩
          naturality := fun {m n} f ↦ s.ι.naturality ⟨⟨leOfHom (X := ℕ) f⟩⟩ } }
  refine
    { desc := fun s ↦ hflat.desc (toFlatCocone s)
      fac := fun s ⟨n⟩ ↦ hflat.fac (toFlatCocone s) n
      uniq := fun s m hm ↦ hflat.uniq (toFlatCocone s) m fun n ↦ hm ⟨n⟩ }

private theorem absoluteCartesianEquivalences_app_of_iso
    {C : Type*} [Category C] {F G : C ⥤ MarkedSSet.{u}} (η : F ⟶ G)
    {X Y : C} (e : X ≅ Y) (h : absoluteCartesianEquivalences (η.app X)) :
    absoluteCartesianEquivalences (η.app Y) := by
  have he : η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom := by
    rw [← η.naturality e.hom, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id,
      Category.id_comp]
  rw [he]
  exact absoluteCartesianEquivalences.comp_mem _ _ (absoluteCartesianEquivalences.of_isIso _)
    (absoluteCartesianEquivalences.comp_mem _ _ h (absoluteCartesianEquivalences.of_isIso _))

private theorem absoluteCartesianEquivalences_app_sigma
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G) {I : Type u} (A : I → MarkedSSetOver S)
    (hA : ∀ i, absoluteCartesianEquivalences (η.app (A i))) :
    absoluteCartesianEquivalences (η.app (∐ A)) := by
  have hF : IsColimit (Cofan.mk (F.obj (∐ A)) fun i ↦ F.map (Limits.Sigma.ι A i)) :=
    isColimitOfHasCoproductOfPreservesColimit F A
  have hG : IsColimit (Cofan.mk (G.obj (∐ A)) fun i ↦ G.map (Limits.Sigma.ι A i)) :=
    isColimitOfHasCoproductOfPreservesColimit G A
  let eF : (∐ fun i ↦ F.obj (A i)) ≅ F.obj (∐ A) :=
    (coproductIsCoproduct (fun i ↦ F.obj (A i))).coconePointUniqueUpToIso hF
  let eG : (∐ fun i ↦ G.obj (A i)) ≅ G.obj (∐ A) :=
    (coproductIsCoproduct (fun i ↦ G.obj (A i))).coconePointUniqueUpToIso hG
  have hcomm : eF.hom ≫ η.app (∐ A) = (Limits.Sigma.map fun i ↦ η.app (A i)) ≫ eG.hom := by
    apply Limits.Sigma.hom_ext
    intro i
    have h1 : Limits.Sigma.ι (fun j ↦ F.obj (A j)) i ≫ eF.hom = F.map (Limits.Sigma.ι A i) :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hF ⟨i⟩
    have h2 : Limits.Sigma.ι (fun j ↦ G.obj (A j)) i ≫ eG.hom = G.map (Limits.Sigma.ι A i) :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hG ⟨i⟩
    rw [← Category.assoc, h1, η.naturality, Limits.Sigma.ι_map_assoc, h2]
  apply absoluteCartesianEquivalences.of_precomp eF.hom _ (absoluteCartesianEquivalences.of_isIso _)
  rw [hcomm]
  exact absoluteCartesianEquivalences.comp_mem _ _
    (absoluteCartesianEquivalences_sigmaMap _ hA) (absoluteCartesianEquivalences.of_isIso _)

private theorem absoluteCartesianEquivalences_app_isPushout
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G)
    (hFcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B), cofibrationsOver S i → cofibrations (F.map i))
    (hGcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B), cofibrationsOver S i → cofibrations (G.map i))
    {A B C D : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f g i j) (hf : cofibrationsOver S f)
    (hA : absoluteCartesianEquivalences (η.app A))
    (hB : absoluteCartesianEquivalences (η.app B))
    (hC : absoluteCartesianEquivalences (η.app C)) :
    absoluteCartesianEquivalences (η.app D) :=
  absoluteCartesianEquivalences_of_isPushout_cube (sq.map F) (sq.map G)
    (hFcof f hf) (hGcof f hf) (η.naturality f) (η.naturality g)
    (η.naturality i) (η.naturality j) hA hB hC

private theorem isPushout_markedOver_flat_attach {X : SSet.{u}} (p : X ⟶ S) (n : ℕ) :
    let e := (Subcomplex.ι (⊥ : X.Subcomplex))
    let I := SSet.relativeCellComplexOfMono.Cell e n
    let A : I → MarkedSSetOver S := fun idx ↦
      MarkedSSetOver.mk (flat.obj (∂Δ[n] : SSet.{u}))
        (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫ (SSet.skeletonOfMono e n).ι ≫ p)
    let B : I → MarkedSSetOver S := fun idx ↦
      MarkedSSetOver.mk (flat.obj (Δ[n] : SSet.{u}))
        (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
          (SSet.skeletonOfMono e (n + 1)).ι ≫ p)
    let f : (∐ A) ⟶ (∐ B) := Limits.Sigma.map fun idx ↦
      Over.homMk (flat.map (SSet.boundary n).ι) (by
        apply MarkedSSet.hom_ext
        have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
        have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
        simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
          SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
        have hmono : SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι =
            (SSet.skeletonOfMono e n).ι := Subcomplex.homOfLE_ι _
        change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
          SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
          idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
            (SSet.skeletonOfMono e n).ι ≫ p
        rw [← Category.assoc idx.ιSigmaStdSimplex, ← Category.assoc (SSet.boundary n).ι,
          ← hidx, Category.assoc, Category.assoc, reassoc_of% hmono])
    let g : (∐ A) ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) :=
      Limits.Sigma.desc fun idx ↦
        Over.homMk (flat.map (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let i : (∐ B) ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e (n + 1)))
        ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Limits.Sigma.desc fun idx ↦
        Over.homMk (flat.map (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let j : MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) ⟶
        MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e (n + 1)))
          ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Over.homMk (flat.map (SSet.relativeCellComplexOfMono.r e n))
        (MarkedSSet.hom_ext (by
          change SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
            (SSet.skeletonOfMono e n).ι ≫ p
          rw [← Category.assoc, Subcomplex.homOfLE_ι]))
    IsPushout f g i j ∧ cofibrationsOver S f := by
  intro e I A B f g i j
  have hw : f ≫ i = g ≫ j := by
    apply Limits.Sigma.hom_ext
    intro idx
    let fIdx : A idx ⟶ B idx := Over.homMk (flat.map (SSet.boundary n).ι) (by
      apply MarkedSSet.hom_ext
      have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
      have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
      simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
        SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
      have hmono : SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι =
          (SSet.skeletonOfMono e n).ι := Subcomplex.homOfLE_ι _
      change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
        SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
        idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
          (SSet.skeletonOfMono e n).ι ≫ p
      rw [← Category.assoc idx.ιSigmaStdSimplex, ← Category.assoc (SSet.boundary n).ι,
        ← hidx, Category.assoc, Category.assoc, reassoc_of% hmono])
    let iIdx : B idx ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e (n + 1)))
        ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Over.homMk (flat.map (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n))
        (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let gIdx : A idx ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) :=
      Over.homMk (flat.map (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n))
        (MarkedSSet.hom_ext (Category.assoc _ _ _))
    have hL : Limits.Sigma.ι A idx ≫ f ≫ i = fIdx ≫ iIdx :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ i) (Limits.Sigma.ι_map _ idx)).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg (fIdx ≫ ·) (Limits.Sigma.ι_comp_desc _ idx)
    have hR : Limits.Sigma.ι A idx ≫ g ≫ j = gIdx ≫ j := by
      rw [Limits.Sigma.ι_comp_desc_assoc]
    rw [hL, hR]
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
    have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
    simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
      SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
    change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n =
      (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n) ≫
        SSet.relativeCellComplexOfMono.r e n
    simpa only [Category.assoc] using hidx.symm
  let U := Over.forget (sharp.obj S)
  let hA : IsColimit (Cofan.mk (∐ A).left.obj fun idx ↦ (Limits.Sigma.ι A idx).left.hom) :=
    isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) A
  let hB : IsColimit (Cofan.mk (∐ B).left.obj fun idx ↦ (Limits.Sigma.ι B idx).left.hom) :=
    isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) B
  let eA : SSet.relativeCellComplexOfMono.sigmaBoundary e n ≅ (∐ A).left.obj :=
    (coproductIsCoproduct (fun _ : I ↦ (∂Δ[n] : SSet.{u}))).coconePointUniqueUpToIso hA
  let eB : SSet.relativeCellComplexOfMono.sigmaStdSimplex e n ≅ (∐ B).left.obj :=
    (coproductIsCoproduct (fun _ : I ↦ (Δ[n] : SSet.{u}))).coconePointUniqueUpToIso hB
  have hf_comm : eA.hom ≫ f.left.hom = SSet.relativeCellComplexOfMono.l e n ≫ eB.hom := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h1 : idx.ιSigmaBoundary ≫ eA.hom = (Limits.Sigma.ι A idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hA ⟨idx⟩
    have h2 : idx.ιSigmaStdSimplex ≫ eB.hom = (Limits.Sigma.ι B idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hB ⟨idx⟩
    rw [← Category.assoc, h1, SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc, h2]
    change (Limits.Sigma.ι A idx ≫ f).left.hom =
      (SSet.boundary n).ι ≫ (Limits.Sigma.ι B idx).left.hom
    rw [Limits.Sigma.ι_map]
    rfl
  have hg_comm : eA.hom ≫ g.left.hom = SSet.relativeCellComplexOfMono.t e n := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h1 : idx.ιSigmaBoundary ≫ eA.hom = (Limits.Sigma.ι A idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hA ⟨idx⟩
    rw [← Category.assoc, h1]
    change (Limits.Sigma.ι A idx ≫ g).left.hom = _
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  have hi_comm : eB.hom ≫ i.left.hom = SSet.relativeCellComplexOfMono.b e n := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h2 : idx.ιSigmaStdSimplex ≫ eB.hom = (Limits.Sigma.ι B idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hB ⟨idx⟩
    rw [← Category.assoc, h2]
    change (Limits.Sigma.ι B idx ≫ i).left.hom = _
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  have hpush_sset : IsPushout f.left.hom g.left.hom i.left.hom j.left.hom := by
    have hbase := (SSet.relativeCellComplexOfMono.isPushout e n).flip
    exact IsPushout.of_iso hbase eA eB (Iso.refl _) (Iso.refl _)
      hf_comm.symm ((Category.comp_id _).trans hg_comm.symm)
      ((Category.comp_id _).trans hi_comm.symm) (by simp [j])
  have hpush_marked : IsPushout f.left g.left i.left j.left := by
    refine isPushout_of_isPushout_hom hpush_sset (fun k hk ↦ Or.inr (Or.inr ?_))
    obtain ⟨v, rfl⟩ := hk
    exact ⟨v, rfl⟩
  have hmono_f : Mono f.left.hom := by
    have : Mono (SSet.relativeCellComplexOfMono.l e n) := inferInstance
    have hfac : f.left.hom = eA.inv ≫ SSet.relativeCellComplexOfMono.l e n ≫ eB.hom := by
      rw [← hf_comm, Iso.inv_hom_id_assoc]
    rw [hfac]
    infer_instance
  exact ⟨isPushout_markedOver_of_forget hw hpush_marked, (cofibrations_iff f.left).2 hmono_f⟩

private theorem isPushout_markedOver_addMarks (M : MarkedSSetOver S) :
    let E := M.left.marked
    let A : E → MarkedSSetOver S := fun e ↦
      MarkedSSetOver.mk (flat.obj (Δ[1] : SSet.{u})) (e.1 ≫ M.hom.hom)
    let B : E → MarkedSSetOver S := fun e ↦
      MarkedSSetOver.mk (sharp.obj (Δ[1] : SSet.{u})) (e.1 ≫ M.hom.hom)
    let f : (∐ A) ⟶ (∐ B) := Limits.Sigma.map fun _ ↦
      Over.homMk (flatToSharp.app (Δ[1] : SSet.{u})) (MarkedSSet.hom_ext (Category.id_comp _))
    let g : (∐ A) ⟶ MarkedSSetOver.mk (flat.obj M.left.obj) M.hom.hom :=
      Limits.Sigma.desc fun e ↦ Over.homMk (flat.map e.1) (MarkedSSet.hom_ext rfl)
    let i : (∐ B) ⟶ M :=
      Limits.Sigma.desc fun e ↦ Over.homMk (sharpEdge e.1 e.2) (MarkedSSet.hom_ext rfl)
    let j : MarkedSSetOver.mk (flat.obj M.left.obj) M.hom.hom ⟶ M :=
      Over.homMk ((flatHomEquiv M.left.obj M.left).symm (𝟙 _)) (MarkedSSet.hom_ext (Category.id_comp _))
    IsPushout f g i j ∧ cofibrationsOver S f := by
  intro E A B f g i j
  have hw : f ≫ i = g ≫ j := by
    apply Limits.Sigma.hom_ext
    intro e
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    change ((Limits.Sigma.ι A e ≫ f) ≫ i).left.hom = ((Limits.Sigma.ι A e ≫ g) ≫ j).left.hom
    rw [Category.assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
      Category.assoc, Limits.Sigma.ι_comp_desc_assoc]
    change 𝟙 _ ≫ e.1 = e.1 ≫ 𝟙 _
    simp
  let U := Over.forget (sharp.obj S)
  have hf_iso : IsIso f.left.hom := by
    let hA : IsColimit (Cofan.mk (∐ A).left.obj fun e ↦ (Limits.Sigma.ι A e).left.hom) :=
      isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) A
    let hB : IsColimit (Cofan.mk (∐ B).left.obj fun e ↦ (Limits.Sigma.ι B e).left.hom) :=
      isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) B
    let eiso : (∐ A).left.obj ≅ (∐ B).left.obj := hA.coconePointUniqueUpToIso hB
    have heq : f.left.hom = eiso.hom := by
      apply hA.hom_ext
      intro ⟨e⟩
      have h1 : (Limits.Sigma.ι A e).left.hom ≫ f.left.hom = (Limits.Sigma.ι B e).left.hom := by
        change (Limits.Sigma.ι A e ≫ f).left.hom = _
        rw [Limits.Sigma.ι_map]
        exact Category.id_comp _
      exact h1.trans (hA.comp_coconePointUniqueUpToIso_hom hB ⟨e⟩).symm
    rw [heq]
    infer_instance
  have hj_iso : IsIso j.left.hom := inferInstanceAs (IsIso (𝟙 M.left.obj))
  have hpush_sset : IsPushout f.left.hom g.left.hom i.left.hom j.left.hom :=
    IsPushout.of_horiz_isIso ⟨congrArg (fun k ↦ k.left.hom) hw⟩
  have hpush_marked : IsPushout f.left g.left i.left j.left := by
    refine isPushout_of_isPushout_hom hpush_sset fun e he ↦ Or.inl ?_
    refine ⟨(Limits.Sigma.ι B ⟨e, he⟩).left.hom, ?_, ?_⟩
    · have hm : (𝟙 (Δ[1] : SSet.{u})) ∈ (B ⟨e, he⟩).left.marked := trivial
      have hmap := (Limits.Sigma.ι B ⟨e, he⟩).left.map_mem hm
      simpa only [Category.id_comp] using hmap
    · change (Limits.Sigma.ι B ⟨e, he⟩ ≫ i).left.hom = e
      rw [Limits.Sigma.ι_comp_desc]
      rfl
  exact ⟨isPushout_markedOver_of_forget hw hpush_marked,
    (cofibrations_iff f.left).2 (inferInstance : Mono f.left.hom)⟩

private abbrev flatOverCellArrowDiag {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}} (η : F ⟶ G)
    {X : SSet.{u}} (p : X ⟶ S) : ULift.{u} ℕ ⥤ Arrow MarkedSSet.{u} where
  obj n := Arrow.mk (η.app ((flatOverCellDiag p).obj n))
  map f := Arrow.homMk (F.map ((flatOverCellDiag p).map f))
    (G.map ((flatOverCellDiag p).map f)) (η.naturality _)
  map_id _ := Arrow.hom_ext _ _ (F.map_id _) (G.map_id _)
  map_comp _ _ := Arrow.hom_ext _ _
    (by
      change F.map ((flatOverCellDiag p).map (_ ≫ _)) =
        F.map ((flatOverCellDiag p).map _) ≫ F.map ((flatOverCellDiag p).map _)
      rw [Functor.map_comp, Functor.map_comp])
    (by
      change G.map ((flatOverCellDiag p).map (_ ≫ _)) =
        G.map ((flatOverCellDiag p).map _) ≫ G.map ((flatOverCellDiag p).map _)
      rw [Functor.map_comp, Functor.map_comp])

private abbrev flatOverCellArrowCocone {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}} (η : F ⟶ G)
    {X : SSet.{u}} (p : X ⟶ S) : Cocone (flatOverCellArrowDiag η p) where
  pt := Arrow.mk (η.app (MarkedSSetOver.mk (flat.obj X) p))
  ι :=
    { app := fun n ↦ Arrow.homMk (F.map ((flatOverCellCocone p).ι.app n))
        (G.map ((flatOverCellCocone p).ι.app n)) (η.naturality _)
      naturality := fun {m n} f ↦ Arrow.hom_ext _ _
        (by
          change F.map ((flatOverCellDiag p).map f) ≫
            F.map ((flatOverCellCocone p).ι.app n) =
            F.map ((flatOverCellCocone p).ι.app m) ≫ 𝟙 _
          rw [← F.map_comp, Category.comp_id, (flatOverCellCocone p).w f])
        (by
          change G.map ((flatOverCellDiag p).map f) ≫
            G.map ((flatOverCellCocone p).ι.app n) =
            G.map ((flatOverCellCocone p).ι.app m) ≫ 𝟙 _
          rw [← G.map_comp, Category.comp_id, (flatOverCellCocone p).w f]) }

private def isColimit_flatOverCellArrowCocone
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G) {X : SSet.{u}} (p : X ⟶ S) :
    IsColimit (flatOverCellArrowCocone η p) := by
  let hFc : IsColimit (F.mapCocone (flatOverCellCocone p)) :=
    isColimitOfPreserves F (isColimit_flatOverCellCocone p)
  let hGc : IsColimit (G.mapCocone (flatOverCellCocone p)) :=
    isColimitOfPreserves G (isColimit_flatOverCellCocone p)
  let mkL (s : Cocone (flatOverCellArrowDiag η p)) : Cocone (flatOverCellDiag p ⋙ F) :=
    { pt := s.pt.left
      ι :=
        { app := fun n ↦ (s.ι.app n).left
          naturality := fun {m n} f ↦ by
            have h := congrArg Arrow.Hom.left (s.ι.naturality f)
            exact h.trans (Category.comp_id _) } }
  let mkR (s : Cocone (flatOverCellArrowDiag η p)) : Cocone (flatOverCellDiag p ⋙ G) :=
    { pt := s.pt.right
      ι :=
        { app := fun n ↦ (s.ι.app n).right
          naturality := fun {m n} f ↦ by
            have h := congrArg Arrow.Hom.right (s.ι.naturality f)
            exact h.trans (Category.comp_id _) } }
  refine
    { desc := fun s ↦ Arrow.homMk (hFc.desc (mkL s)) (hGc.desc (mkR s)) (by
        apply hFc.hom_ext
        intro n
        have hL : F.map ((flatOverCellCocone p).ι.app n) ≫ hFc.desc (mkL s) = (s.ι.app n).left :=
          hFc.fac (mkL s) n
        have hR : G.map ((flatOverCellCocone p).ι.app n) ≫ hGc.desc (mkR s) = (s.ι.app n).right :=
          hGc.fac (mkR s) n
        have hw : (s.ι.app n).left ≫ s.pt.hom =
            η.app ((flatOverCellDiag p).obj n) ≫ (s.ι.app n).right :=
          Arrow.w (s.ι.app n)
        have hnat : F.map ((flatOverCellCocone p).ι.app n) ≫
            η.app (MarkedSSetOver.mk (flat.obj X) p) =
            η.app ((flatOverCellDiag p).obj n) ≫ G.map ((flatOverCellCocone p).ι.app n) :=
          η.naturality ((flatOverCellCocone p).ι.app n)
        calc
          F.map ((flatOverCellCocone p).ι.app n) ≫ hFc.desc (mkL s) ≫ s.pt.hom
            = (F.map ((flatOverCellCocone p).ι.app n) ≫ hFc.desc (mkL s)) ≫ s.pt.hom :=
              (Category.assoc _ _ _).symm
          _ = (s.ι.app n).left ≫ s.pt.hom := congrArg (· ≫ s.pt.hom) hL
          _ = η.app ((flatOverCellDiag p).obj n) ≫ (s.ι.app n).right := hw
          _ = η.app ((flatOverCellDiag p).obj n) ≫
                G.map ((flatOverCellCocone p).ι.app n) ≫ hGc.desc (mkR s) :=
              congrArg (η.app ((flatOverCellDiag p).obj n) ≫ ·) hR.symm
          _ = (η.app ((flatOverCellDiag p).obj n) ≫
                G.map ((flatOverCellCocone p).ι.app n)) ≫ hGc.desc (mkR s) :=
              (Category.assoc _ _ _).symm
          _ = (F.map ((flatOverCellCocone p).ι.app n) ≫
                η.app (MarkedSSetOver.mk (flat.obj X) p)) ≫ hGc.desc (mkR s) :=
              congrArg (· ≫ hGc.desc (mkR s)) hnat.symm
          _ = F.map ((flatOverCellCocone p).ι.app n) ≫
                η.app (MarkedSSetOver.mk (flat.obj X) p) ≫ hGc.desc (mkR s) :=
              Category.assoc _ _ _)
      fac := fun s n ↦ Arrow.hom_ext _ _ (hFc.fac (mkL s) n) (hGc.fac (mkR s) n)
      uniq := fun s m hm ↦ Arrow.hom_ext _ _
        (hFc.uniq (mkL s) m.left fun n ↦ congrArg Arrow.Hom.left (hm n))
        (hGc.uniq (mkR s) m.right fun n ↦ congrArg Arrow.Hom.right (hm n)) }

/-- **Cellular induction in `MarkedSSetOver S`.** Let `F, G : MarkedSSetOver S ⥤ MarkedSSet`
preserve all small colimits, send cofibrations to cofibrations, and send slice maps whose
underlying marked map is marked anodyne to absolute Cartesian equivalences. Then a natural
transformation `η : F ⟶ G` is an absolute Cartesian equivalence at every object of
`MarkedSSetOver S` once it is one at `Δ[0]♭`, `Δ[1]♭`, and `Δ[1]♯` over `S`. -/
theorem absoluteCartesianEquivalences_markedOver_of_edge
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G)
    (hFcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      cofibrationsOver S i → cofibrations (F.map i))
    (hGcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      cofibrationsOver S i → cofibrations (G.map i))
    (hFanod : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      markedAnodyne i.left → absoluteCartesianEquivalences (F.map i))
    (hGanod : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      markedAnodyne i.left → absoluteCartesianEquivalences (G.map i))
    (h0 : ∀ p : (Δ[0] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Δ[0]) p)))
    (h1flat : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Δ[1]) p)))
    (h1sharp : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (sharp.obj Δ[1]) p)))
    (M : MarkedSSetOver S) :
    absoluteCartesianEquivalences (η.app M) := by
  have hinit : ∀ E : MarkedSSetOver S, IsInitial E → absoluteCartesianEquivalences (η.app E) := by
    intro E hE
    have hFE : IsInitial (F.obj E) := hE.isInitialObj F E
    have hGE : IsInitial (G.obj E) := hE.isInitialObj G E
    have : IsIso (η.app E) := ⟨⟨hGE.to (F.obj E), hFE.hom_ext _ _, hGE.hom_ext _ _⟩⟩
    exact absoluteCartesianEquivalences.of_isIso (η.app E)
  have hskel : ∀ (n : ℕ) (X : SSet.{u}) (p : X ⟶ S),
      absoluteCartesianEquivalences
        (η.app (MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) n))
          ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) n).ι ≫ p))) := by
    intro n
    induction n with
    | zero =>
      intro X p
      apply hinit
      have hbot : IsInitial (SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) 0 : SSet.{u}) :=
        Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex X).isoBot.symm
      have hflat : IsInitial (flat.obj (SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) 0 : SSet.{u})) :=
        hbot.isInitialObj flat _
      exact IsInitial.ofUniqueHom
        (fun Y ↦ Over.homMk (hflat.to Y.left) (hflat.hom_ext _ _))
        (fun Y m ↦ Over.OverMorphism.ext (hflat.hom_ext _ _))
    | succ n ih =>
      have hdim_lt : ∀ (Y : SSet.{u}) [Y.HasDimensionLT n] (q : Y ⟶ S),
          absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Y) q)) := by
        intro Y _ q
        have ht : SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n = ⊤ := by
          apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
          intro d hd a _
          rw [SSet.skeletonOfMono_obj_eq_top _ hd]
          exact Set.mem_univ a
        let isoY : (SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n : SSet.{u}) ≅ Y :=
          Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso Y
        let isoOver : MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n))
            ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n).ι ≫ q) ≅
            MarkedSSetOver.mk (flat.obj Y) q :=
          Over.isoMk (flat.mapIso isoY) (by
            apply MarkedSSet.hom_ext
            change isoY.hom ≫ q = (SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n).ι ≫ q
            simp [isoY])
        exact absoluteCartesianEquivalences_app_of_iso η isoOver (ih Y q)
      have hstd : ∀ q : (Δ[n] : SSet.{u}) ⟶ S,
          absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Δ[n]) q)) := by
        intro q
        match n with
        | 0 => exact h0 q
        | 1 => exact h1flat q
        | k + 2 =>
          let sp : MarkedSSetOver S :=
            MarkedSSetOver.mk (flat.obj (spineSubcomplex.{u} (k + 2)))
              ((spineSubcomplex.{u} (k + 2)).ι ≫ q)
          let inc : sp ⟶ MarkedSSetOver.mk (flat.obj Δ[k + 2]) q :=
            Over.homMk (flat.map (spineSubcomplex.{u} (k + 2)).ι) (MarkedSSet.hom_ext rfl)
          have hanod : markedAnodyne inc.left :=
            markedAnodyne_flat_map (innerAnodyneExtensions_spineSubcomplex_ι (k + 2))
          have hsp_dim : (spineSubcomplex.{u} (k + 2) : SSet.{u}).HasDimensionLT (k + 2) :=
            SSet.hasDimensionLT_of_le (X := (spineSubcomplex.{u} (k + 2) : SSet.{u}))
              (d := 2) (n := k + 2) (by omega)
          have hsp : absoluteCartesianEquivalences (η.app sp) := hdim_lt _ _
          have hnat := η.naturality inc
          apply absoluteCartesianEquivalences.of_precomp (F.map inc) _ (hFanod inc hanod)
          rw [hnat]
          exact absoluteCartesianEquivalences.comp_mem _ _ hsp (hGanod inc hanod)
      intro X p
      obtain ⟨hpo, hcof⟩ := isPushout_markedOver_flat_attach p n
      exact absoluteCartesianEquivalences_app_isPushout η hFcof hGcof hpo hcof
        (absoluteCartesianEquivalences_app_sigma η _ fun _ ↦ hdim_lt (∂Δ[n] : SSet.{u}) _)
        (absoluteCartesianEquivalences_app_sigma η _ fun _ ↦ hstd _)
        (ih X p)
  have hflat : ∀ (X : SSet.{u}) (p : X ⟶ S),
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj X) p)) := by
    intro X p
    let instFilt : CategoryTheory.IsFiltered (ULift.{u} ℕ) :=
      { cocone_objs := fun m n ↦
          ⟨⟨max m.down n.down⟩, ⟨⟨Nat.le_max_left _ _⟩⟩, ⟨⟨Nat.le_max_right _ _⟩⟩, trivial⟩
        cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
        nonempty := ⟨⟨0⟩⟩ }
    exact @absoluteCartesianEquivalences_of_isColimit_filtered (ULift.{u} ℕ) _ instFilt
      (flatOverCellArrowDiag η p) (flatOverCellArrowCocone η p)
      (isColimit_flatOverCellArrowCocone η p)
      (fun n ↦ hskel n.down X p)
  obtain ⟨hpo, hcof⟩ := isPushout_markedOver_addMarks M
  exact absoluteCartesianEquivalences_app_isPushout η hFcof hGcof hpo hcof
    (absoluteCartesianEquivalences_app_sigma η _ fun e ↦ h1flat (e.1 ≫ M.hom.hom))
    (absoluteCartesianEquivalences_app_sigma η _ fun e ↦ h1sharp (e.1 ≫ M.hom.hom))
    (hflat M.left.obj M.hom.hom)

end MarkedSSet

/-! ### Two-variable cellular reduction of HTT Proposition 3.2.1.13 -/

section ProductReduction

variable {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B) (φ' : coherentRealization.obj S' ⟶ B')

private theorem cofibrations_whiskerRight {A C : MarkedSSet.{u}} (f : A ⟶ C)
    (hf : MarkedSSet.cofibrations f) (K : MarkedSSet.{u}) :
    MarkedSSet.cofibrations (f ▷ K) := by
  change Mono (f ▷ K).hom
  rw [MarkedSSet.whiskerRight_hom]
  have : Mono f.hom := (MarkedSSet.cofibrations_iff f).1 hf
  refine ⟨fun {Z} g h heq ↦ ?_⟩
  let g' : Z ⟶ A.obj ⊗ K.obj := g
  let h' : Z ⟶ A.obj ⊗ K.obj := h
  change g' ≫ (f.hom ▷ K.obj) = h' ≫ (f.hom ▷ K.obj) at heq
  apply CartesianMonoidalCategory.hom_ext g' h'
  · have h1 := congrArg (· ≫ fst C.obj K.obj) heq
    rw [Category.assoc, whiskerRight_fst, Category.assoc, whiskerRight_fst,
      ← Category.assoc, ← Category.assoc] at h1
    exact (cancel_mono f.hom).1 h1
  · have h2 := congrArg (· ≫ snd C.obj K.obj) heq
    rw [Category.assoc, whiskerRight_snd, Category.assoc, whiskerRight_snd] at h2
    exact h2

private theorem cofibrations_whiskerLeft (K : MarkedSSet.{u}) {A C : MarkedSSet.{u}} (f : A ⟶ C)
    (hf : MarkedSSet.cofibrations f) :
    MarkedSSet.cofibrations (K ◁ f) := by
  change Mono (K ◁ f).hom
  rw [MarkedSSet.whiskerLeft_hom]
  have : Mono f.hom := (MarkedSSet.cofibrations_iff f).1 hf
  refine ⟨fun {Z} g h heq ↦ ?_⟩
  let g' : Z ⟶ K.obj ⊗ A.obj := g
  let h' : Z ⟶ K.obj ⊗ A.obj := h
  change g' ≫ (K.obj ◁ f.hom) = h' ≫ (K.obj ◁ f.hom) at heq
  apply CartesianMonoidalCategory.hom_ext g' h'
  · have h1 := congrArg (· ≫ fst K.obj C.obj) heq
    rw [Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_fst] at h1
    exact h1
  · have h2 := congrArg (· ≫ snd K.obj C.obj) heq
    rw [Category.assoc, whiskerLeft_snd, Category.assoc, whiskerLeft_snd,
      ← Category.assoc, ← Category.assoc] at h2
    exact (cancel_mono f.hom).1 h2

private instance preservesColimitsOfSize_tensorRight_marked (K : MarkedSSet.{u}) :
    PreservesColimitsOfSize.{u, u} (MonoidalCategory.tensorRight K) := by
  let e : MonoidalCategory.tensorLeft K ≅ MonoidalCategory.tensorRight K :=
    NatIso.ofComponents (fun X ↦ β_ K X) (fun f ↦ BraidedCategory.braiding_naturality_right K f)
  exact ((ihom.adjunction K).ofNatIsoLeft e).leftAdjoint_preservesColimits

/-- Reduction of HTT Proposition 3.2.1.13 in the first variable `M`: for fixed `M'` and
`(x, x')`, it suffices to prove the comparison is an absolute Cartesian equivalence when
`M` is `Δ[0]♭`, `Δ[1]♭`, or `Δ[1]♯` over `S`. -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence_left
    (M' : MarkedSSetOver S') (x : SimplicialCategoryProduct.obj B B')
    (h0 : ∀ p : (Δ[0] : SSet.{u}) ⟶ S,
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p) M') x))
    (h1flat : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p) M') x))
    (h1sharp : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p) M') x))
    (M : MarkedSSetOver S) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x) := by
  let F : MarkedSSetOver S ⥤ MarkedSSet.{u} :=
    MarkedSSet.exteriorProduct M' ⋙
      coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ') ⋙
      MarkedSimplicialPresheafDiagram.eval x
  let K : MarkedSSet.{u} := ((coherentMarkedStraighteningFunctor φ').obj M').value x.2
  let G : MarkedSSetOver S ⥤ MarkedSSet.{u} :=
    coherentMarkedStraighteningFunctor φ ⋙
      MarkedSimplicialPresheafDiagram.eval x.1 ⋙
      MonoidalCategory.tensorRight K
  let η : F ⟶ G :=
    { app := fun M ↦ MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M M') x
      naturality := fun {M N} f ↦ by
        have h := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x)
          (coherentMarkedStraighteningProductComparison_natural_left φ φ' f M')
        rw [MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
          MarkedSimplicialPresheafDiagram.component_id, tensorHom_id] at h
        exact h }
  exact MarkedSSet.absoluteCartesianEquivalences_markedOver_of_edge η
    (fun {A C} i hi ↦ MarkedSimplicialPresheafDiagram.projectiveCofibrations_component_cofibration
      (coherentMarkedStraightening_map_projectiveCofibration _
        ((MarkedSSet.exteriorProduct M').map i)
        (cofibrations_whiskerRight i.left hi M'.left)) x)
    (fun {A C} i hi ↦ cofibrations_whiskerRight _
      (MarkedSimplicialPresheafDiagram.projectiveCofibrations_component_cofibration
        (coherentMarkedStraightening_map_projectiveCofibration _ i hi) x.1) K)
    (fun {A C} i hi ↦ (MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations_component
      (coherentMarkedStraightening_map_projectiveTrivialCofibration _
        ((MarkedSSet.exteriorProduct M').map i)
        (MarkedSSet.markedAnodyne_whiskerRight hi M'.left)) x).1)
    (fun {A C} i hi ↦ MarkedSSet.absoluteCartesianEquivalences_whiskerRight
      (MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations_component
        (coherentMarkedStraightening_map_projectiveTrivialCofibration _ i hi) x.1).1 K)
    h0 h1flat h1sharp M

/-- Reduction of HTT Proposition 3.2.1.13 in the second variable `M'`: for fixed `M` and
`(x, x')`, it suffices to prove the comparison is an absolute Cartesian equivalence when
`M'` is `Δ[0]♭`, `Δ[1]♭`, or `Δ[1]♯` over `S'`. -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence_right
    (M : MarkedSSetOver S) (x : SimplicialCategoryProduct.obj B B')
    (h0 : ∀ p' : (Δ[0] : SSet.{u}) ⟶ S',
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p')) x))
    (h1flat : ∀ p' : (Δ[1] : SSet.{u}) ⟶ S',
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p')) x))
    (h1sharp : ∀ p' : (Δ[1] : SSet.{u}) ⟶ S',
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p')) x))
    (M' : MarkedSSetOver S') :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x) := by
  let F : MarkedSSetOver S' ⥤ MarkedSSet.{u} :=
    markedExteriorProductRightFunctor M ⋙
      coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ') ⋙
      MarkedSimplicialPresheafDiagram.eval x
  let K : MarkedSSet.{u} := ((coherentMarkedStraighteningFunctor φ).obj M).value x.1
  let G : MarkedSSetOver S' ⥤ MarkedSSet.{u} :=
    coherentMarkedStraighteningFunctor φ' ⋙
      MarkedSimplicialPresheafDiagram.eval x.2 ⋙
      MonoidalCategory.tensorLeft K
  let η : F ⟶ G :=
    { app := fun M' ↦ MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M M') x
      naturality := fun {M' N'} g ↦ by
        have h := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x)
          (coherentMarkedStraighteningProductComparison_natural_right φ φ' M g)
        rw [MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
          MarkedSimplicialPresheafDiagram.component_id, id_tensorHom] at h
        exact h }
  let : PreservesColimitsOfSize.{u, u} (MonoidalCategory.tensorLeft K) :=
    (ihom.adjunction K).leftAdjoint_preservesColimits
  exact MarkedSSet.absoluteCartesianEquivalences_markedOver_of_edge η
    (fun {A C} i hi ↦ MarkedSimplicialPresheafDiagram.projectiveCofibrations_component_cofibration
      (coherentMarkedStraightening_map_projectiveCofibration _
        ((markedExteriorProductRightFunctor M).map i)
        (cofibrations_whiskerLeft M.left i.left hi)) x)
    (fun {A C} i hi ↦ cofibrations_whiskerLeft K _
      (MarkedSimplicialPresheafDiagram.projectiveCofibrations_component_cofibration
        (coherentMarkedStraightening_map_projectiveCofibration _ i hi) x.2))
    (fun {A C} i hi ↦ (MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations_component
      (coherentMarkedStraightening_map_projectiveTrivialCofibration _
        ((markedExteriorProductRightFunctor M).map i)
        (MarkedSSet.markedAnodyne_whiskerLeft hi M.left)) x).1)
    (fun {A C} i hi ↦ MarkedSSet.absoluteCartesianEquivalences_whiskerLeft K
      (MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations_component
        (coherentMarkedStraightening_map_projectiveTrivialCofibration _ i hi) x.2).1)
    h0 h1flat h1sharp M'

/-- Full two-variable reduction of HTT Proposition 3.2.1.13: it suffices to verify the
comparison on points `Δ[0]♭` (against any second factor) and on pairs of edges
`(Δ[1]♭/♯, Δ[1]♭/♯)`. -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence_of_point_and_edge
    (x : SimplicialCategoryProduct.obj B B')
    (hptL : ∀ (p : (Δ[0] : SSet.{u}) ⟶ S) (M' : MarkedSSetOver S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p) M') x))
    (hptR : ∀ (M : MarkedSSetOver S) (p' : (Δ[0] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p')) x))
    (hff : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p')) x))
    (hfs : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p')) x))
    (hsf : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p')) x))
    (hss : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p')) x))
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x) :=
  coherentMarkedStraighteningProductComparison_cartesianEquivalence_left φ φ' M' x
    (fun p ↦ hptL p M')
    (fun p ↦ coherentMarkedStraighteningProductComparison_cartesianEquivalence_right φ φ' _ x
      (hptR _) (hff p) (hfs p) M')
    (fun p ↦ coherentMarkedStraighteningProductComparison_cartesianEquivalence_right φ φ' _ x
      (hptR _) (hsf p) (hss p) M')
    M

end ProductReduction

end

end HigherToposTheory
