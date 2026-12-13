module

public import HigherToposTheory.Chapter1.RealizedCubicalGrid
public import HigherToposTheory.Chapter1.LabeledResolutionPositiveFaces
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Positive labels on a relative cubical grid

A based cube in the realization of the labeled resolution gives natural label
vectors on the simplices of a sufficiently fine finite grid. All the labels
are positive on their whole characteristic simplex. On the actual simplicial
boundary every label is zero. These are the inputs for the characteristic
simplex approximation used behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory SSet Opposite Convexity
open scoped Simplicial unitInterval Topology

universe u

namespace HigherToposTheory.RealizedGrid

open LabeledSimplicialResolution

noncomputable section

private abbrev GridNodes (n d : ℕ) := Fin d → IntervalNode n

private def gridSimplexNodes {n d : ℕ} {m : SimplexCategory} (x : (cubicalGrid.{u} n d).obj (op m))
    (j : Fin (m.len + 1)) : GridNodes n d :=
  fun i => intervalSimplexNode ((gridProjection n d i).app (op m) x) j

private theorem gridSimplexNodes_mono {n d : ℕ} {m : SimplexCategory} (x : (cubicalGrid.{u} n d).obj (op m)) :
    Monotone (gridSimplexNodes x) :=
  fun _ _ h i => intervalSimplexNode_mono ((gridProjection n d i).app (op m) x) h

private theorem gridSimplexNodes_map {n d : ℕ} {r m : SimplexCategory} (f : r ⟶ m)
    (x : (cubicalGrid.{u} n d).obj (op m)) (j : Fin (r.len + 1)) :
    gridSimplexNodes ((cubicalGrid n d).map f.op x) j = gridSimplexNodes x (f.toOrderHom j) := by
  funext i
  have h := NatTrans.naturality_apply (gridProjection.{u} n d i) f.op x
  unfold gridSimplexNodes
  rw [h, intervalSimplexNode_map]

private def nodeCorners {n d : ℕ} (a : GridNodes n d) : Finset (GridNodes n d) := by
  classical
  let : Fintype (GridNodes n d) := Fintype.ofFinite _
  exact Finset.univ.filter fun c => (∀ i, (c i).index.val % 2 = 0) ∧ c ≤ a

private theorem mem_nodeCorners {n d : ℕ} {a c : GridNodes n d} :
    c ∈ nodeCorners a ↔ (∀ i, (c i).index.val % 2 = 0) ∧ c ≤ a := by
  simp [nodeCorners]

private theorem nodeCorners_nonempty {n d : ℕ} (a : GridNodes n d) : (nodeCorners a).Nonempty := by
  choose c hc using fun i => IntervalNode.exists_even_le (a i)
  exact ⟨c, mem_nodeCorners.mpr ⟨fun i => (hc i).1, fun i => (hc i).2⟩⟩

private theorem nodeCorners_mono {n d : ℕ} {a a' : GridNodes n d} (h : a ≤ a') :
    nodeCorners a ⊆ nodeCorners a' :=
  fun _ hc => mem_nodeCorners.mpr ⟨(mem_nodeCorners.mp hc).1, (mem_nodeCorners.mp hc).2.trans h⟩

private def nodePoint {n d : ℕ} (c : GridNodes n d) : I^(Fin d) :=
  fun i => nodeCoordinate (c i)

private theorem diameter_bound {n : ℕ} : 0 ≤ (2 : ℝ) / width n := by positivity

private theorem intervalCorner_dist {n m : ℕ} (x : (intervalGrid.{u} n) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 1)) {c : IntervalNode n}
    (hc : c ≤ intervalSimplexNode x j) :
    dist (intervalCoordinate n (realizationPoint x w)) (nodeCoordinate c) ≤ (2 : ℝ) / width n := by
  have hden : 0 < (width n : ℝ) := by unfold width; positivity
  have hj := IntervalNode.indices_close_of_le hc
  have hdist (k : Fin (m + 1)) :
      |(nodeCoordinate (intervalSimplexNode x k) : ℝ) - nodeCoordinate c| ≤ (2 : ℝ) / width n := by
    have hk := intervalSimplexNode_indices_close x k j
    have hup : (intervalSimplexNode x k).index.val ≤ c.index.val + 2 := by omega
    have hdown : c.index.val ≤ (intervalSimplexNode x k).index.val + 2 := by omega
    rw [nodeCoordinate_coe, nodeCoordinate_coe, ← sub_div, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    apply abs_le.mpr
    constructor
    · have h : (c.index.val : ℝ) ≤ (intervalSimplexNode x k).index.val + 2 := by exact_mod_cast hdown
      linarith
    · have h : ((intervalSimplexNode x k).index.val : ℝ) ≤ c.index.val + 2 := by exact_mod_cast hup
      linarith
  have htotal : ∑ k, w.weights k = 1 := by
    rw [← Finsupp.sum_fintype w.weights (fun _ r => r) (fun _ => rfl)]
    exact w.total
  change |(intervalCoordinate n (realizationPoint x w) : ℝ) - nodeCoordinate c| ≤ _
  rw [intervalCoordinate_realizationPoint_average]
  calc
    _ = |∑ k, w.weights k * ((nodeCoordinate (intervalSimplexNode x k) : ℝ) - nodeCoordinate c)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul]
    _ ≤ ∑ k, |w.weights k * ((nodeCoordinate (intervalSimplexNode x k) : ℝ) - nodeCoordinate c)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w.weights k * ((2 : ℝ) / width n) := Finset.sum_le_sum (fun k _ => by
      rw [abs_mul, abs_of_nonneg (w.nonneg k)]
      exact mul_le_mul_of_nonneg_left (hdist k) (w.nonneg k))
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

private theorem gridCorner_dist {n d m : ℕ} (x : (cubicalGrid.{u} n d) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 1)) {c : GridNodes n d}
    (hc : c ∈ nodeCorners (gridSimplexNodes x j)) :
    dist (cubicalHomeomorph n d (realizationPoint x w)) (nodePoint c) ≤ (2 : ℝ) / width n := by
  apply (dist_pi_le_iff diameter_bound).mpr
  intro i
  rw [cubicalHomeomorph_apply, realizationPoint_naturality]
  exact intervalCorner_dist _ w j ((mem_nodeCorners.mp hc).2 i)

private def cornerLabel {n d : ℕ} (L : GridNodes n d → ℕ) (a : GridNodes n d) : ℕ := by
  classical
  exact ((nodeCorners a).image L).max' ((nodeCorners_nonempty a).image L)

private theorem cornerLabel_mem {n d : ℕ} (L : GridNodes n d → ℕ) (a : GridNodes n d) :
    ∃ c ∈ nodeCorners a, L c = cornerLabel L a := by
  classical
  exact Finset.mem_image.mp (Finset.max'_mem ((nodeCorners a).image L) ((nodeCorners_nonempty a).image L))

private theorem cornerLabel_mono {n d : ℕ} (L : GridNodes n d → ℕ) : Monotone (cornerLabel L) := by
  intro a a' h
  obtain ⟨c, hc, he⟩ := cornerLabel_mem L a
  rw [← he]
  classical
  exact Finset.le_max' _ (L c) (Finset.mem_image.mpr ⟨c, nodeCorners_mono h hc, rfl⟩)

private def gridSimplexLabel {n d : ℕ} {m : SimplexCategory} (L : GridNodes n d → ℕ)
    (x : (cubicalGrid.{u} n d).obj (op m)) : Labeling m :=
  ⟨fun j => cornerLabel L (gridSimplexNodes x j), (cornerLabel_mono L).comp (gridSimplexNodes_mono x)⟩

private theorem gridSimplexLabel_map {n d : ℕ} {r m : SimplexCategory} (L : GridNodes n d → ℕ)
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    gridSimplexLabel L ((cubicalGrid n d).map f.op x) = (gridSimplexLabel L x).restrict f := by
  apply OrderHom.ext
  funext j
  exact congrArg (cornerLabel L) (gridSimplexNodes_map f x j)

private theorem gridSimplexNodes_face {n d : ℕ} {m : SimplexCategory} (i : Fin (d + 1)) (b : Bool)
    (x : (cubicalGrid.{u} n d).obj (op m)) (j : Fin (m.len + 1)) :
    gridSimplexNodes ((gridFace n d i b).app (op m) x) j i = endpointNode n b := by
  have h := ConcreteCategory.congr_hom (congrArg
    (fun f : cubicalGrid.{u} n d ⟶ intervalGrid n => f.app (op m))
    (gridFace_projection_self.{u} n d i b)) x
  change (gridProjection n (d + 1) i).app (op m) ((gridFace n d i b).app (op m) x) =
    (SSet.const (nodeVertex (endpointNode n b))).app (op m) x at h
  unfold gridSimplexNodes
  rw [h, intervalSimplexNode_const]

private theorem gridSimplexLabel_boundary {n d : ℕ} {m : SimplexCategory} (L : GridNodes n d → ℕ)
    (hL : ∀ c, nodePoint c ∈ Cube.boundary (Fin d) → L c = 0)
    (x : (cubicalGrid.{u} n d).obj (op m)) (hx : x ∈ (gridBoundary n d).obj (op m)) :
    gridSimplexLabel L x = Labeling.constant m 0 := by
  cases d with
  | zero => exact False.elim hx
  | succ d =>
    change x ∈ (⨆ i : Fin (d + 1), ⨆ b : Bool, Subcomplex.range (gridFace n d i b)).obj (op m) at hx
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range] at hx
    obtain ⟨i, b, y, rfl⟩ := hx
    apply OrderHom.ext
    funext j
    obtain ⟨c, hc, hlabel⟩ := cornerLabel_mem L (gridSimplexNodes ((gridFace n d i b).app (op m) y) j)
    change cornerLabel L _ = 0
    rw [← hlabel]
    apply hL
    have hc' := (mem_nodeCorners.mp hc).2 i
    rw [gridSimplexNodes_face] at hc'
    have he := IntervalNode.eq_of_le_even hc' (endpointNode_even n b)
    refine ⟨i, ?_⟩
    change nodeCoordinate (c i) = 0 ∨ nodeCoordinate (c i) = 1
    rw [he, nodeCoordinate_endpoint]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem isCompact_cube_boundary (d : ℕ) : IsCompact (Cube.boundary (Fin d)) := by
  have he : Cube.boundary (Fin d) = ⋃ i : Fin d, {t | t i = 0} ∪ {t | t i = 1} := by
    ext t
    simp [Cube.boundary]
  rw [he]
  exact (isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)).isCompact

/-- Natural label vectors on a finite grid, positive on each entire actual
characteristic simplex and zero on every simplex of the boundary. -/
structure RelativeGridLabels {K : SSet.{u}} {d : ℕ} (n : ℕ)
    (g : C(I^(Fin d), |functor.obj K|)) where
  label : ∀ {m : SimplexCategory}, (cubicalGrid.{u} n d).obj (op m) → Labeling m
  naturality {r m : SimplexCategory} (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    label ((cubicalGrid n d).map f.op x) = (label x).restrict f
  positive {m : ℕ} (x : (cubicalGrid.{u} n d) _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    g (cubicalHomeomorph n d (realizationPoint x w)) ∈ positiveLabelIntersection K (label x).labels
  boundary {m : SimplexCategory} (x : (cubicalGrid.{u} n d).obj (op m))
    (hx : x ∈ (gridBoundary n d).obj (op m)) : label x = Labeling.constant m 0

/-- Every based cube in the actual labeled realization has a sufficiently
fine grid with positive labels and all its boundary labels zero. -/
theorem exists_relativeGridLabels {K : SSet.{u}} (v : K _⦋0⦌) (d : ℕ)
    (g : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v))) :
    ∃ n, Nonempty (RelativeGridLabels n g.val) := by
  classical
  let U (k : ℕ) := g.val ⁻¹' positiveLabelLocus K k
  have hU (k : ℕ) : IsOpen (U k) := (isOpen_positiveLabelLocus K k).preimage g.val.continuous
  have hcover : Set.univ ⊆ ⋃ k, U k := by
    intro p _
    change p ∈ ⋃ k, g.val ⁻¹' positiveLabelLocus K k
    rw [← Set.preimage_iUnion, iUnion_positiveLabelLocus, Set.preimage_univ]
    exact Set.mem_univ _
  have hbd : Cube.boundary (Fin d) ⊆ U 0 := by
    intro p hp
    change g p ∈ positiveLabelLocus K 0
    rw [GenLoop.boundary g p hp]
    exact (mem_positiveLabelLocus_vertex v 0).mpr rfl
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨ε, hε, hεbd⟩ := (isCompact_cube_boundary d).exists_thickening_subset_open (hU 0) hbd
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ hε)
  have hmesh : (2 : ℝ) / width n < min δ ε := by
    have he : (2 : ℝ) / width n = 1 / ((n : ℝ) + 1) := by
      push_cast
      field_simp
    rwa [he]
  let L (c : GridNodes n d) : ℕ := if nodePoint c ∈ Cube.boundary (Fin d) then 0
    else Classical.choose (hδcover (nodePoint c) (Set.mem_univ _))
  have hL (c : GridNodes n d) (hp : nodePoint c ∈ Cube.boundary (Fin d)) : L c = 0 := by
    simp [L, hp]
  have hpos (c : GridNodes n d) (p : I^(Fin d)) (hp : dist p (nodePoint c) ≤ (2 : ℝ) / width n) :
      p ∈ U (L c) := by
    by_cases hb : nodePoint c ∈ Cube.boundary (Fin d)
    · rw [hL c hb]
      apply hεbd (Metric.ball_subset_thickening hb ε _)
      exact (hp.trans_lt hmesh).trans_le (min_le_right _ _)
    · have hp' : p ∈ Metric.ball (nodePoint c) δ := (hp.trans_lt hmesh).trans_le (min_le_left _ _)
      simpa only [L, ite_eq_right hb] using Classical.choose_spec (hδcover (nodePoint c) (Set.mem_univ _)) hp'
  refine ⟨n, ⟨⟨gridSimplexLabel L, gridSimplexLabel_map L, ?_, gridSimplexLabel_boundary L hL⟩⟩⟩
  intro m x w
  apply mem_positiveLabelIntersection.mpr
  intro k
  obtain ⟨j, hj⟩ := ((gridSimplexLabel L x).mem_labels k.val).mp k.prop
  obtain ⟨c, hc, hlabel⟩ := cornerLabel_mem L (gridSimplexNodes x j)
  have he : L c = k.val := hlabel.trans hj
  rw [← he]
  exact hpos c _ (gridCorner_dist x w j hc)

end

end HigherToposTheory.RealizedGrid
