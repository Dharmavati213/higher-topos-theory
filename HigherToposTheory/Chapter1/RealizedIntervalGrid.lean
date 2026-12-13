module

public import HigherToposTheory.Chapter1.RealizedStandardProducts
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# The realized interval grid

The incidence poset of a uniform interval subdivision has its vertices at the
even indices and its interval cells at the odd indices. Its nerve realizes to
the ordinary unit interval, with each incidence edge giving one oriented half
of a grid interval. This supplies the one-dimensional grid for the relative
approximation behind [HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Limits Opposite SSet Convexity
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.RealizedGrid

/-- The number of half-intervals in a subdivision into `n + 1` intervals. -/
abbrev width (n : ℕ) := 2 * (n + 1)

/-- A vertex or interval cell in the one-dimensional grid. Even indices are
vertices, and odd indices are interval cells. -/
@[ext] structure IntervalNode (n : ℕ) where
  index : Fin (width n + 1)
  deriving DecidableEq

instance (n : ℕ) : Finite (IntervalNode n) :=
  Finite.of_injective IntervalNode.index (fun _ _ h => IntervalNode.ext h)

instance (n : ℕ) : PartialOrder (IntervalNode n) where
  le a b := a = b ∨ a.index.val % 2 = 0 ∧
    (a.index.val + 1 = b.index.val ∨ b.index.val + 1 = a.index.val)
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨ha, hab⟩
    · exact hbc
    rcases hbc with rfl | ⟨hb, _⟩
    · exact Or.inr ⟨ha, hab⟩
    rcases hab with hab | hab <;> omega
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨ha, hab⟩
    · rfl
    rcases hba with h | ⟨hb, _⟩
    · exact h.symm
    rcases hab with hab | hab <;> omega

/-- An even grid node has no strictly smaller incident node. -/
theorem IntervalNode.eq_of_le_even {n : ℕ} {a b : IntervalNode n} (h : a ≤ b)
    (hb : b.index.val % 2 = 0) : a = b := by
  rcases h with h | ⟨ha, h | h⟩
  · exact h
  · omega
  · omega

/-- Every grid node has an even corner below it, including itself when it is a vertex. -/
theorem IntervalNode.exists_even_le {n : ℕ} (a : IntervalNode n) :
    ∃ b : IntervalNode n, b.index.val % 2 = 0 ∧ b ≤ a := by
  by_cases ha : a.index.val % 2 = 0
  · exact ⟨a, ha, le_rfl⟩
  let b : IntervalNode n := ⟨⟨a.index.val - 1, by have := a.index.isLt; omega⟩⟩
  have hb : b.index.val % 2 = 0 := by change (a.index.val - 1) % 2 = 0; omega
  refine ⟨b, hb, Or.inr ⟨hb, Or.inl ?_⟩⟩
  change a.index.val - 1 + 1 = a.index.val
  omega

/-- Incident nodes have indices at distance at most one. -/
theorem IntervalNode.indices_close_of_le {n : ℕ} {a b : IntervalNode n} (h : a ≤ b) :
    a.index.val ≤ b.index.val + 1 ∧ b.index.val ≤ a.index.val + 1 := by
  rcases h with rfl | ⟨_, h | h⟩ <;> omega

private def lowerNode {n : ℕ} (i : Fin (width n)) : IntervalNode n := ⟨i.castSucc⟩
private def upperNode {n : ℕ} (i : Fin (width n)) : IntervalNode n := ⟨i.succ⟩

/-- The vertex of the incidence edge indexed by a half-interval. -/
def chartSource {n : ℕ} (i : Fin (width n)) : IntervalNode n :=
  if i.val % 2 = 0 then lowerNode i else upperNode i

/-- The interval cell of the incidence edge indexed by a half-interval. -/
def chartTarget {n : ℕ} (i : Fin (width n)) : IntervalNode n :=
  if i.val % 2 = 0 then upperNode i else lowerNode i

private theorem chartSource_le_chartTarget {n : ℕ} (i : Fin (width n)) : chartSource i ≤ chartTarget i := by
  by_cases h : i.val % 2 = 0
  · change chartSource i = chartTarget i ∨ _
    right
    simp [chartSource, chartTarget, lowerNode, upperNode, h]
  · change chartSource i = chartTarget i ∨ _
    right
    have ho : (i.val + 1) % 2 = 0 := by omega
    simp [chartSource, chartTarget, lowerNode, upperNode, h, ho]

private theorem exists_chart_contains {n : ℕ} (a : IntervalNode n) :
    ∃ i, a = chartSource i ∨ a = chartTarget i := by
  obtain ⟨i⟩ := a
  by_cases h : i.val < width n
  · let j : Fin (width n) := ⟨i.val, h⟩
    have he : (⟨i⟩ : IntervalNode n) = lowerNode j := IntervalNode.ext (Fin.ext rfl)
    exact ⟨j, by by_cases hj : j.val % 2 = 0 <;> simp [chartSource, chartTarget, hj, he]⟩
  · have hv : i.val = width n := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h)
    have hw : 0 < width n := by unfold width; omega
    let j : Fin (width n) := ⟨i.val - 1, hv.symm ▸ Nat.sub_lt hw (by decide)⟩
    have he : (⟨i⟩ : IntervalNode n) = upperNode j := IntervalNode.ext (Fin.ext (by
      change i.val = i.val - 1 + 1
      exact (Nat.sub_add_cancel (hv.symm ▸ hw)).symm))
    exact ⟨j, by by_cases hj : j.val % 2 = 0 <;> simp [chartSource, chartTarget, hj, he]⟩

private theorem exists_chart_of_lt {n : ℕ} {a b : IntervalNode n} (hab : a ≤ b) (hne : a ≠ b) :
    ∃ i, a = chartSource i ∧ b = chartTarget i := by
  rcases hab with he | ⟨ha, hab | hab⟩
  · exact (hne he).elim
  · let i : Fin (width n) := ⟨a.index.val, by have := b.index.isLt; omega⟩
    have hl : a = lowerNode i := IntervalNode.ext (Fin.ext rfl)
    have hr : b = upperNode i := IntervalNode.ext (Fin.ext hab.symm)
    exact ⟨i, by simp [chartSource, chartTarget, show i.val % 2 = 0 from ha, hl, hr]⟩
  · let i : Fin (width n) := ⟨b.index.val, by have := a.index.isLt; omega⟩
    have hl : b = lowerNode i := IntervalNode.ext (Fin.ext rfl)
    have hr : a = upperNode i := IntervalNode.ext (Fin.ext hab.symm)
    have hi : i.val % 2 ≠ 0 := by change b.index.val % 2 ≠ 0; omega
    exact ⟨i, by simp [chartSource, chartTarget, hi, hl, hr]⟩

/-- The nerve of the incidence poset of the interval subdivision. -/
abbrev intervalGrid (n : ℕ) : SSet.{u} := nerve (ULift.{u} (IntervalNode n))

/-- The actual incidence edge associated to a half-interval. -/
def chartEdge {n : ℕ} (i : Fin (width n)) :
    (intervalGrid.{u} n).Edge (nerveEquiv.symm (ULift.up (chartSource i)))
      (nerveEquiv.symm (ULift.up (chartTarget i))) :=
  nerve.edgeMk (homOfLE (chartSource_le_chartTarget i))

/-- The standard simplex chart of an incidence edge. -/
def chart {n : ℕ} (i : Fin (width n)) : (Δ[1] : SSet.{u}) ⟶ intervalGrid n :=
  yonedaEquiv.symm (chartEdge i).edge

private theorem chartSource_ne_chartTarget {n : ℕ} (i : Fin (width n)) : chartSource i ≠ chartTarget i := by
  intro he
  have h := congrArg (fun a : IntervalNode n => a.index.val) he
  by_cases hi : i.val % 2 = 0 <;> simp [chartSource, chartTarget, lowerNode, upperNode, hi] at h

private theorem eq_left_or_eq_right {n : ℕ} {a b c : IntervalNode n} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    b = a ∨ b = c := by
  rcases h₁ with h | ⟨ha, h⟩
  · exact Or.inl h.symm
  rcases h₂ with e | ⟨hb, _⟩
  · exact Or.inr e
  rcases h with h | h <;> omega

private abbrev GridSimplex (n m : ℕ) := ComposableArrows (ULift.{u} (IntervalNode n)) m

private theorem node_mono {n m : ℕ} (x : GridSimplex.{u} n m) : Monotone (fun j => (x.obj j).down) :=
  fun i j h => by
    have h' : x.obj i ≤ x.obj j := leOfHom (x.map (homOfLE h))
    exact h'

/-- The grid node of an actual vertex of an interval simplex. -/
abbrev intervalSimplexNode {n : ℕ} {m : SimplexCategory} (x : (intervalGrid.{u} n).obj (op m))
    (j : Fin (m.len + 1)) : IntervalNode n := (x.obj j).down

/-- The node list of a simplex is monotone for the incidence order. -/
theorem intervalSimplexNode_mono {n : ℕ} {m : SimplexCategory} (x : (intervalGrid.{u} n).obj (op m)) :
    Monotone (intervalSimplexNode x) :=
  node_mono (show GridSimplex.{u} n m.len from x)

/-- A simplex operator picks the corresponding nodes from the original list. -/
theorem intervalSimplexNode_map {n : ℕ} {r m : SimplexCategory} (f : r ⟶ m)
    (x : (intervalGrid.{u} n).obj (op m)) (j : Fin (r.len + 1)) :
    intervalSimplexNode ((intervalGrid n).map f.op x) j = intervalSimplexNode x (f.toOrderHom j) := by
  rfl

/-- All the nodes of one simplex have indices at distance at most one. -/
theorem intervalSimplexNode_indices_close {n : ℕ} {m : SimplexCategory} (x : (intervalGrid.{u} n).obj (op m))
    (i j : Fin (m.len + 1)) :
    (intervalSimplexNode x i).index.val ≤ (intervalSimplexNode x j).index.val + 1 ∧
      (intervalSimplexNode x j).index.val ≤ (intervalSimplexNode x i).index.val + 1 := by
  rcases le_total i j with h | h
  · exact IntervalNode.indices_close_of_le (intervalSimplexNode_mono x h)
  · exact And.symm (IntervalNode.indices_close_of_le (intervalSimplexNode_mono x h))

private theorem simplex_in_chart {n m : ℕ} (x : GridSimplex.{u} n m) :
    ∃ i : Fin (width n), ∀ j, (x.obj j).down = chartSource i ∨ (x.obj j).down = chartTarget i := by
  let a := (x.obj 0).down
  let b := (x.obj (Fin.last m)).down
  have hab : a ≤ b := node_mono x (Fin.zero_le _)
  by_cases h : a = b
  · obtain ⟨i, hi⟩ := exists_chart_contains a
    refine ⟨i, fun j => ?_⟩
    have hj : (x.obj j).down = a := (eq_left_or_eq_right (node_mono x (Fin.zero_le j))
      (node_mono x (Fin.le_last j))).elim id (fun hj => hj.trans h.symm)
    rw [hj]
    exact hi
  · obtain ⟨i, hi, hj⟩ := exists_chart_of_lt hab h
    refine ⟨i, fun j => ?_⟩
    rw [← hi, ← hj]
    exact eq_left_or_eq_right (node_mono x (Fin.zero_le j)) (node_mono x (Fin.le_last j))

private theorem chartEdge_node {n : ℕ} (i : Fin (width n)) (j : Fin 2) :
    ((chartEdge.{u} i).edge.obj j).down = if j = 0 then chartSource i else chartTarget i := by
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · have h : j = 0 := Fin.eq_zero j
    subst j
    rfl

/-- Every simplex of the grid factors through one of its actual standard edge charts. -/
theorem exists_chart_simplex {n m : ℕ} (x : (intervalGrid.{u} n) _⦋m⦌) :
    ∃ (i : Fin (width n)) (f : ⦋m⦌ ⟶ ⦋1⦌),
      (intervalGrid n).map f.op (chartEdge i).edge = x := by
  obtain ⟨i, h⟩ := simplex_in_chart x
  let g : Fin (m + 1) →o Fin 2 := ⟨fun j => if (x.obj j).down = chartSource i then 0 else 1, by
    intro j k hjk
    by_cases hj : (x.obj j).down = chartSource i
    · simp [hj]
    by_cases hk : (x.obj k).down = chartSource i
    · have ht := (h j).resolve_left hj
      have hts : (x.obj j).down ≤ (x.obj k).down := node_mono x hjk
      rw [ht, hk] at hts
      exact (chartSource_ne_chartTarget i (le_antisymm (chartSource_le_chartTarget i) hts)).elim
    · simp [hj, hk]⟩
  refine ⟨i, SimplexCategory.Hom.mk g, ?_⟩
  refine CategoryTheory.Functor.ext (fun j => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  apply ULift.ext
  change ((chartEdge i).edge.obj (g j)).down = (x.obj j).down
  rw [chartEdge_node]
  change (if (if (x.obj j).down = chartSource i then (0 : Fin 2) else 1) = 0 then _ else _) = _
  by_cases hj : (x.obj j).down = chartSource i
  · simp [hj]
  · have hg : (if (x.obj j).down = chartSource i then (0 : Fin 2) else 1) ≠ 0 := by simp [hj]
    simp only [ite_eq_right hg]
    exact ((h j).resolve_left hj).symm

private theorem chart_app {n m : ℕ} (i : Fin (width n)) (f : ⦋m⦌ ⟶ ⦋1⦌) :
    (chart.{u} i).app (op ⦋m⦌) (stdSimplex.objEquiv.symm f) = (intervalGrid n).map f.op (chartEdge i).edge :=
  yonedaEquiv_symm_app_objEquiv_symm _ f

/-- The interval grid is a finite simplicial set. -/
instance (n : ℕ) : (intervalGrid.{u} n).Finite := by
  have hTop : (⨆ i : Fin (width n), Subcomplex.range (chart.{u} i)) =
      (⊤ : (intervalGrid.{u} n).Subcomplex) := by
    apply top_unique
    intro m x _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    obtain ⟨m⟩ := m
    induction m using SimplexCategory.rec with
    | _ m =>
      obtain ⟨i, f, h⟩ := exists_chart_simplex x
      exact ⟨i, stdSimplex.objEquiv.symm f, (chart_app i f).trans h⟩
  apply (finite_subcomplex_top_iff _).mp
  rw [← hTop]
  exact (finite_iSup_iff _).mpr fun _ => inferInstance

/-- Every realized point lies on the characteristic chart of an actual incidence edge. -/
theorem exists_chart_realizationPoint {n : ℕ} (z : |intervalGrid.{u} n|) :
    ∃ (i : Fin (width n)) (w : StdSimplex ℝ (Fin 2)), realizationPoint (chartEdge i).edge w = z := by
  obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint z
  obtain ⟨i, f, rfl⟩ := exists_chart_simplex x
  exact ⟨i, w.map f.toOrderHom, (realizationPoint_map f (chartEdge i).edge w).symm⟩

noncomputable section

private theorem coordinateDenominator_pos (n : ℕ) : 0 < (width n : ℝ) := by
  unfold width
  positivity

/-- The coordinate of a grid node in the ordinary unit interval. -/
def nodeCoordinate {n : ℕ} (a : IntervalNode n) : I := by
  have hn := coordinateDenominator_pos n
  have ha : (a.index.val : ℝ) ≤ width n := by exact_mod_cast Nat.le_of_lt_succ a.index.isLt
  exact ⟨(a.index.val : ℝ) / (width n : ℝ), div_nonneg (by positivity) hn.le, (div_le_one hn).mpr ha⟩

@[simp]
theorem nodeCoordinate_coe {n : ℕ} (a : IntervalNode n) :
    (nodeCoordinate a : ℝ) = (a.index.val : ℝ) / width n := by
  unfold nodeCoordinate
  rfl

private def simplexAverage (n : ℕ) : C(StdSimplex ℝ (ULift.{u} (IntervalNode n)), I) := by
  let : Fintype (ULift.{u} (IntervalNode n)) := Fintype.ofFinite _
  let c : StdSimplex ℝ (ULift.{u} (IntervalNode n)) → ℝ :=
    fun w => ∑ a, w.weights a * (nodeCoordinate a.down : ℝ)
  have hc (w : StdSimplex ℝ (ULift.{u} (IntervalNode n))) : c w ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (w.nonneg a) (unitInterval.nonneg _)), ?_⟩
    calc
      c w ≤ ∑ a, w.weights a * 1 := Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (unitInterval.le_one _) (w.nonneg a))
      _ = 1 := by
        simp only [mul_one]
        rw [← Finsupp.sum_fintype w.weights (fun _ r => r) (fun _ => rfl)]
        exact w.total
  have hcont : Continuous c := continuous_finsetSum _ fun a _ =>
    (StdSimplex.continuous_weights_apply ℝ a).mul continuous_const
  exact ⟨fun w => ⟨c w, hc w⟩, hcont.subtype_mk hc⟩

private def chartCoordinate {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (intervalGrid.{u} n).obj m) :
    C(StdSimplex ℝ (Fin (m.unop.len + 1)), TopCat.I.{u}) :=
  ⟨fun w => ULift.up (simplexAverage n (w.map x.obj)),
    Homeomorph.ulift.symm.continuous.comp ((simplexAverage n).continuous.comp (StdSimplex.continuous_map ℝ x.obj))⟩

private def singularGridCoordinate (n : ℕ) : intervalGrid.{u} n ⟶ TopCat.toSSet.obj TopCat.I.{u} where
  app m := ↾fun x => (TopCat.toSSetObjEquiv _ m).symm (chartCoordinate x)
  naturality m k f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ k).injective
    apply ContinuousMap.ext
    intro w
    change TopCat.toSSetObjEquiv _ k ((TopCat.toSSetObjEquiv _ k).symm
      (chartCoordinate ((intervalGrid n).map f x))) w =
      TopCat.toSSetObjEquiv _ k ((TopCat.toSSet.obj TopCat.I.{u}).map f
        ((TopCat.toSSetObjEquiv _ m).symm (chartCoordinate x))) w
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.I.{u}) f.unop
      ((TopCat.toSSetObjEquiv _ m).symm (chartCoordinate x)) w
    change TopCat.toSSetObjEquiv _ k ((TopCat.toSSet.obj TopCat.I.{u}).map f
      ((TopCat.toSSetObjEquiv _ m).symm (chartCoordinate x))) w = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, h]
    exact congrArg (fun a => ULift.up (simplexAverage n a)) (StdSimplex.map_comp w f.unop.toOrderHom x.obj)

private def realizedGridCoordinate (n : ℕ) : |intervalGrid.{u} n| ⟶ TopCat.I.{u} :=
  (sSetTopAdj.homEquiv _ _).symm (singularGridCoordinate n)

/-- The actual realization map from the interval grid to the unit interval. -/
def intervalCoordinate (n : ℕ) : C(|intervalGrid.{u} n|, I) :=
  (show C(TopCat.I.{u}, I) from ⟨ULift.down, Homeomorph.ulift.continuous⟩).comp (realizedGridCoordinate n).hom

private theorem intervalCoordinate_realizationPoint {n m : ℕ} (x : (intervalGrid.{u} n) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    intervalCoordinate n (realizationPoint x w) = simplexAverage n (w.map x.obj) := by
  change (realizedGridCoordinate n (realizationPoint x w)).down = _
  rw [realizationPoint_homEquiv_apply, realizedGridCoordinate, Equiv.apply_symm_apply]
  change (TopCat.toSSetObjEquiv TopCat.I.{u} (op ⦋m⦌)
    ((TopCat.toSSetObjEquiv _ (op ⦋m⦌)).symm (chartCoordinate x)) w).down = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem weights_sum (w : StdSimplex ℝ (Fin 2)) : w.weights 0 + w.weights 1 = 1 := by
  rw [← Fin.sum_univ_two, ← Finsupp.sum_fintype w.weights (fun _ r => r) (fun _ => rfl)]
  exact w.total

/-- The coordinate of any actual characteristic point is the barycentric
average of the simplex's node coordinates. -/
theorem intervalCoordinate_realizationPoint_average {n m : ℕ} (x : (intervalGrid.{u} n) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    (intervalCoordinate n (realizationPoint x w) : ℝ) =
      ∑ j, w.weights j * (nodeCoordinate (intervalSimplexNode x j) : ℝ) := by
  rw [intervalCoordinate_realizationPoint]
  let : Fintype (ULift.{u} (IntervalNode n)) := Fintype.ofFinite _
  let c := fun (a : ULift.{u} (IntervalNode n)) (r : ℝ) => r * (nodeCoordinate a.down : ℝ)
  change (∑ a, c a ((w.map x.obj).weights a)) = _
  rw [← Finsupp.sum_fintype _ c (fun _ => zero_mul _)]
  change (w.weights.mapDomain x.obj).sum c = _
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]

private theorem intervalCoordinate_chart_sum {n : ℕ} (i : Fin (width n))
    (w : StdSimplex ℝ (Fin 2)) :
    (intervalCoordinate n (realizationPoint (chartEdge.{u} i).edge w) : ℝ) =
      w.weights 0 * nodeCoordinate (chartSource i) + w.weights 1 * nodeCoordinate (chartTarget i) := by
  rw [intervalCoordinate_realizationPoint_average, Fin.sum_univ_two]
  change w.weights 0 * nodeCoordinate ((chartEdge.{u} i).edge.obj 0).down +
    w.weights 1 * nodeCoordinate ((chartEdge.{u} i).edge.obj 1).down = _
  simp [chartEdge_node]

/-- For an even half-interval, the actual coordinate increases linearly from
its lower endpoint to its upper endpoint. -/
theorem intervalCoordinate_chart_even {n : ℕ} (i : Fin (width n)) (hi : i.val % 2 = 0)
    (w : StdSimplex ℝ (Fin 2)) :
    (intervalCoordinate n (realizationPoint (chartEdge.{u} i).edge w) : ℝ) =
      ((i.val : ℝ) + w.weights 1) / width n := by
  rw [intervalCoordinate_chart_sum]
  simp only [chartSource, chartTarget, hi, ite_true]
  change w.weights 0 * ((i.val : ℝ) / width n) +
    w.weights 1 * (((i.val + 1 : ℕ) : ℝ) / width n) = _
  push_cast
  rw [show w.weights 0 = 1 - w.weights 1 by linarith [weights_sum w]]
  ring

/-- For an odd half-interval, the actual coordinate decreases linearly from
its upper endpoint to its lower endpoint. -/
theorem intervalCoordinate_chart_odd {n : ℕ} (i : Fin (width n)) (hi : i.val % 2 ≠ 0)
    (w : StdSimplex ℝ (Fin 2)) :
    (intervalCoordinate n (realizationPoint (chartEdge.{u} i).edge w) : ℝ) =
      ((i.val : ℝ) + 1 - w.weights 1) / width n := by
  rw [intervalCoordinate_chart_sum]
  simp only [chartSource, chartTarget, hi, ite_false]
  change w.weights 0 * (((i.val + 1 : ℕ) : ℝ) / width n) +
    w.weights 1 * ((i.val : ℝ) / width n) = _
  push_cast
  rw [show w.weights 0 = 1 - w.weights 1 by linarith [weights_sum w]]
  ring

/-- The vertex of the simplicial interval grid associated to a node. -/
def nodeVertex {n : ℕ} (a : IntervalNode n) : (intervalGrid.{u} n) _⦋0⦌ :=
  nerveEquiv.symm (ULift.up a)

/-- Every node of a constant simplex at a grid vertex is that vertex's node. -/
theorem intervalSimplexNode_const {A : SSet.{u}} {n : ℕ} {m : SimplexCategory}
    (a : IntervalNode n) (x : A.obj (op m)) (j : Fin (m.len + 1)) :
    intervalSimplexNode ((SSet.const (nodeVertex a)).app (op m) x) j = a := by
  rfl

/-- The point of the realization associated to the given node. -/
def realizedNode {n : ℕ} (a : IntervalNode n) : |intervalGrid.{u} n| :=
  realizationPoint (nodeVertex a) (.single 0)

/-- The realization of the constant simplicial map at a grid node is constant
at the characteristic point of that node. -/
theorem realization_const_nodeVertex {A : SSet.{u}} {n : ℕ} (a : IntervalNode n) (z : |A|) :
    toTop.map (SSet.const (nodeVertex a)) z = realizedNode a := by
  obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizationPoint_naturality, realizedNode]
  change realizationPoint ((intervalGrid n).map (⦋m⦌.const ⦋0⦌ 0).op (nodeVertex a)) w = _
  rw [realizationPoint_map]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The actual coordinate map takes each vertex to its grid coordinate. -/
theorem intervalCoordinate_node {n : ℕ} (a : IntervalNode n) :
    intervalCoordinate n (realizedNode.{u} a) = nodeCoordinate a := by
  rw [realizedNode, intervalCoordinate_realizationPoint, StdSimplex.map_single]
  apply Subtype.ext
  let : Fintype (ULift.{u} (IntervalNode n)) := Fintype.ofFinite _
  let b : ULift.{u} (IntervalNode n) := (show GridSimplex.{u} n 0 from nodeVertex a).obj 0
  let c := fun (b : ULift.{u} (IntervalNode n)) (r : ℝ) => r * (nodeCoordinate b.down : ℝ)
  change (∑ j, c j (Finsupp.single b (1 : ℝ) j)) = _
  rw [← Finsupp.sum_fintype _ c (fun _ => zero_mul _)]
  rw [Finsupp.sum_single_index (zero_mul _)]
  change 1 * (nodeCoordinate a : ℝ) = nodeCoordinate a
  exact one_mul _

private theorem chart_at_source {n : ℕ} (i : Fin (width n)) :
    realizationPoint (chartEdge.{u} i).edge (.single 0) = realizedNode (chartSource i) := by
  have h := realizationPoint_map (SimplexCategory.δ (1 : Fin 2)) (chartEdge.{u} i).edge
    (StdSimplex.single (R := ℝ) (0 : Fin 1))
  rw [StdSimplex.map_single] at h
  rw [show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 from rfl] at h
  change realizationPoint ((intervalGrid n).δ 1 (chartEdge.{u} i).edge) (.single 0) = _ at h
  rw [(chartEdge.{u} i).src_eq] at h
  exact h.symm

private theorem chart_at_target {n : ℕ} (i : Fin (width n)) :
    realizationPoint (chartEdge.{u} i).edge (.single 1) = realizedNode (chartTarget i) := by
  have h := realizationPoint_map (SimplexCategory.δ (0 : Fin 2)) (chartEdge.{u} i).edge
    (StdSimplex.single (R := ℝ) (0 : Fin 1))
  rw [StdSimplex.map_single] at h
  rw [show (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 from rfl] at h
  change realizationPoint ((intervalGrid n).δ 0 (chartEdge.{u} i).edge) (.single 0) = _ at h
  rw [(chartEdge.{u} i).tgt_eq] at h
  exact h.symm

private def increasingChartPoint {n : ℕ} (i : Fin (width n)) (t : I) : |intervalGrid.{u} n| :=
  realizationPoint (chartEdge i).edge (StdSimplex.homeomorphI.symm
    (if i.val % 2 = 0 then t else unitInterval.symm t))

private theorem increasingChartPoint_zero {n : ℕ} (i : Fin (width n)) :
    increasingChartPoint.{u} i 0 = realizedNode (lowerNode i) := by
  by_cases hi : i.val % 2 = 0
  · simpa [increasingChartPoint, hi, chartSource] using chart_at_source.{u} i
  · simpa [increasingChartPoint, hi, chartTarget] using chart_at_target.{u} i

private theorem increasingChartPoint_one {n : ℕ} (i : Fin (width n)) :
    increasingChartPoint.{u} i 1 = realizedNode (upperNode i) := by
  by_cases hi : i.val % 2 = 0
  · simpa [increasingChartPoint, hi, chartTarget] using chart_at_target.{u} i
  · simpa [increasingChartPoint, hi, chartSource] using chart_at_source.{u} i

private theorem intervalCoordinate_increasingChartPoint {n : ℕ} (i : Fin (width n)) (t : I) :
    (intervalCoordinate n (increasingChartPoint.{u} i t) : ℝ) = ((i.val : ℝ) + t) / width n := by
  unfold increasingChartPoint
  by_cases hi : i.val % 2 = 0
  · rw [intervalCoordinate_chart_even i hi]
    simp only [hi, ite_true, ← StdSimplex.homeomorphI_apply_coe, Homeomorph.apply_symm_apply]
  · rw [intervalCoordinate_chart_odd i hi]
    simp only [hi, ite_false, ← StdSimplex.homeomorphI_apply_coe, Homeomorph.apply_symm_apply]
    change ((i.val : ℝ) + 1 - (1 - t)) / width n = _
    ring

private theorem exists_increasingChartPoint {n : ℕ} (z : |intervalGrid.{u} n|) :
    ∃ (i : Fin (width n)) (t : I), increasingChartPoint i t = z := by
  obtain ⟨i, w, rfl⟩ := exists_chart_realizationPoint z
  by_cases hi : i.val % 2 = 0
  · exact ⟨i, StdSimplex.homeomorphI w, by simp [increasingChartPoint, hi]⟩
  · exact ⟨i, unitInterval.symm (StdSimplex.homeomorphI w), by simp [increasingChartPoint, hi]⟩

private theorem increasingChartPoint_eq_of_lt {n : ℕ} {i j : Fin (width n)} {t s : I}
    (hij : i < j) (heq : (i.val : ℝ) + t = (j.val : ℝ) + s) :
    increasingChartPoint.{u} i t = increasingChartPoint j s := by
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
  have ht : (t : ℝ) = 1 := by linarith [unitInterval.le_one t, unitInterval.nonneg s]
  have hs : (s : ℝ) = 0 := by linarith [unitInterval.le_one t, unitInterval.nonneg s]
  have hnode : upperNode i = lowerNode j := IntervalNode.ext (Fin.ext (by
    change i.val + 1 = j.val
    exact_mod_cast (show (i.val : ℝ) + 1 = j.val by linarith)))
  rw [show t = 1 from Subtype.ext ht, show s = 0 from Subtype.ext hs,
    increasingChartPoint_one, increasingChartPoint_zero, hnode]

private theorem intervalCoordinate_injective (n : ℕ) : Function.Injective (intervalCoordinate.{u} n) := by
  intro z z' h
  obtain ⟨i, t, rfl⟩ := exists_increasingChartPoint z
  obtain ⟨j, s, rfl⟩ := exists_increasingChartPoint z'
  have he := congrArg Subtype.val h
  rw [intervalCoordinate_increasingChartPoint, intervalCoordinate_increasingChartPoint] at he
  have heq := (div_left_inj₀ (ne_of_gt (coordinateDenominator_pos n))).mp he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact increasingChartPoint_eq_of_lt hij heq
  · exact congrArg (increasingChartPoint i) (Subtype.ext (by linarith))
  · exact (increasingChartPoint_eq_of_lt hji heq.symm).symm

private theorem intervalCoordinate_surjective (n : ℕ) : Function.Surjective (intervalCoordinate.{u} n) := by
  intro t
  have hn := coordinateDenominator_pos n
  by_cases ht : t = 1
  · subst t
    refine ⟨realizedNode ⟨Fin.last (width n)⟩, Subtype.ext ?_⟩
    rw [intervalCoordinate_node]
    change (width n : ℝ) / width n = 1
    exact div_self (ne_of_gt hn)
  · let r : ℝ := (t : ℝ) * (width n : ℝ)
    have hnonneg : 0 ≤ r := mul_nonneg (unitInterval.nonneg t) hn.le
    have ht' : (t : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one t) (fun he => ht (Subtype.ext he))
    have hlt : r < width n := by
      change (t : ℝ) * (width n : ℝ) < width n
      exact (mul_lt_iff_lt_one_left hn).mpr ht'
    have hlo := Nat.floor_le hnonneg
    have hhi := Nat.lt_floor_add_one r
    have hk : ⌊r⌋₊ < width n := by exact_mod_cast hlo.trans_lt hlt
    let i : Fin (width n) := ⟨⌊r⌋₊, hk⟩
    let s : I := ⟨r - i.val, sub_nonneg.mpr hlo, by change r - (⌊r⌋₊ : ℝ) ≤ 1; linarith⟩
    refine ⟨increasingChartPoint i s, Subtype.ext ?_⟩
    rw [intervalCoordinate_increasingChartPoint]
    change ((i.val : ℝ) + (r - i.val)) / width n = (t : ℝ)
    apply (div_eq_iff (ne_of_gt hn)).mpr
    dsimp [r]
    ring

/-- The interval grid realizes to the ordinary unit interval by the actual
piecewise linear coordinate map. -/
def intervalHomeomorph (n : ℕ) : |intervalGrid.{u} n| ≃ₜ I := by
  letI := compactSpace_realization (intervalGrid.{u} n)
  let e := Equiv.ofBijective (intervalCoordinate.{u} n)
    ⟨intervalCoordinate_injective n, intervalCoordinate_surjective n⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (intervalCoordinate n).continuous

@[simp]
theorem intervalHomeomorph_apply (n : ℕ) (z : |intervalGrid.{u} n|) :
    intervalHomeomorph n z = intervalCoordinate n z := by
  unfold intervalHomeomorph
  rfl

@[simp]
theorem intervalHomeomorph_first (n : ℕ) :
    intervalHomeomorph n (realizedNode.{u} (⟨0⟩ : IntervalNode n)) = 0 := by
  rw [intervalHomeomorph_apply, intervalCoordinate_node]
  apply Subtype.ext
  simp

@[simp]
theorem intervalHomeomorph_last (n : ℕ) :
    intervalHomeomorph n (realizedNode.{u} ⟨Fin.last (width n)⟩) = 1 := by
  rw [intervalHomeomorph_apply, intervalCoordinate_node]
  apply Subtype.ext
  exact div_self (ne_of_gt (coordinateDenominator_pos n))

end

end HigherToposTheory.RealizedGrid
