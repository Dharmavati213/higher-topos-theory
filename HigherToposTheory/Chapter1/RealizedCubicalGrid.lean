module

public import HigherToposTheory.Chapter1.RealizedIntervalGrid
public import HigherToposTheory.Chapter1.RealizedPrism
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The realized finite cubical grid

The product of the finite interval incidence grids realizes to the ordinary
cube by the actual coordinate projections. Inserting an endpoint in a
simplicial coordinate realizes to inserting the same endpoint in the cube.
The union of the resulting simplicial faces realizes onto the entire boundary
used in the relative approximation for
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite Convexity
open scoped unitInterval Topology

universe u

namespace HigherToposTheory.RealizedGrid

/-- The `d`-fold product with `n + 1` subdivisions per interval. -/
abbrev cubicalGrid (n d : ℕ) : SSet.{u} :=
  match d with
  | 0 => Δ[0]
  | d + 1 => intervalGrid n ⊗ cubicalGrid n d

instance (n d : ℕ) : (cubicalGrid.{u} n d).Finite := by
  induction d with
  | zero => exact inferInstanceAs ((Δ[0] : SSet.{u}).Finite)
  | succ d ih => exact inferInstanceAs ((intervalGrid.{u} n ⊗ cubicalGrid n d).Finite)

/-- The actual simplicial projection to an interval factor. -/
def gridProjection (n d : ℕ) (i : Fin d) : cubicalGrid.{u} n d ⟶ intervalGrid n :=
  match d with
  | 0 => i.elim0
  | d + 1 => Fin.cases (fst _ _) (fun j => snd _ _ ≫ gridProjection n d j) i

@[simp]
theorem gridProjection_zero (n d : ℕ) :
    gridProjection.{u} n (d + 1) 0 = fst (intervalGrid n) (cubicalGrid n d) := by
  rfl

@[simp]
theorem gridProjection_succ (n d : ℕ) (i : Fin d) :
    gridProjection.{u} n (d + 1) i.succ = snd (intervalGrid n) (cubicalGrid n d) ≫ gridProjection n d i := by
  rfl

noncomputable section

private def gridCoordinate (n d : ℕ) : C(|cubicalGrid.{u} n d|, Fin d → I) :=
  ⟨fun z i => intervalCoordinate n (toTop.map (gridProjection n d i) z),
    continuous_pi fun i => (intervalCoordinate n).continuous.comp (toTop.map (gridProjection n d i)).hom.continuous⟩

private theorem gridCoordinate_succ (n d : ℕ) (z : |cubicalGrid.{u} n (d + 1)|) :
    gridCoordinate n (d + 1) z =
      Fin.cons (intervalCoordinate n (toTop.map (fst (intervalGrid n) (cubicalGrid n d)) z))
        (gridCoordinate n d (toTop.map (snd (intervalGrid n) (cubicalGrid n d)) z)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [gridCoordinate, ContinuousMap.coe_mk, gridProjection_succ, Fin.cons_succ, toTop.map_comp_apply]

private theorem gridCoordinate_bijective (n d : ℕ) : Function.Bijective (gridCoordinate.{u} n d) := by
  induction d with
  | zero =>
    constructor
    · intro z z' _
      exact Subsingleton.elim (α := |(Δ[0] : SSet.{u})|) z z'
    · intro t
      exact ⟨⦋0⦌.toTopHomeo.symm default, funext fun i => i.elim0⟩
  | succ d ih =>
    let e := realizationProductEquiv (intervalGrid.{u} n) (cubicalGrid n d)
    have h (z : |cubicalGrid.{u} n (d + 1)|) : gridCoordinate n (d + 1) z =
        Fin.cons (intervalHomeomorph n (e z).1) (gridCoordinate n d (e z).2) := by
      dsimp only [e]
      rw [gridCoordinate_succ, realizationProductEquiv_apply, intervalHomeomorph_apply]
    constructor
    · intro z z' he
      rw [h, h] at he
      apply e.injective
      exact Prod.ext ((intervalHomeomorph n).injective
        (by simpa only [Fin.cons_zero] using congrFun he 0))
        (ih.1 (by simpa only [Fin.tail_cons] using congrArg Fin.tail he))
    · intro t
      obtain ⟨y, hy⟩ := ih.2 (Fin.tail t)
      refine ⟨e.symm ((intervalHomeomorph n).symm (t 0), y), ?_⟩
      rw [h, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply, hy, Fin.cons_self_tail]

/-- The ordinary realization of the finite product grid, with the actual
coordinate map as its underlying function. -/
def cubicalHomeomorph (n d : ℕ) : |cubicalGrid.{u} n d| ≃ₜ I^(Fin d) := by
  letI := compactSpace_realization (cubicalGrid.{u} n d)
  let e := Equiv.ofBijective (gridCoordinate.{u} n d) (gridCoordinate_bijective n d)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (gridCoordinate n d).continuous

/-- Each cube coordinate is the realized simplicial projection followed by
its one-dimensional grid coordinate. -/
theorem cubicalHomeomorph_apply (n d : ℕ) (z : |cubicalGrid.{u} n d|) (i : Fin d) :
    cubicalHomeomorph n d z i = intervalCoordinate n (toTop.map (gridProjection n d i) z) := by
  unfold cubicalHomeomorph gridCoordinate
  rfl

private theorem cubicalHomeomorph_succ (n d : ℕ) (z : |cubicalGrid.{u} n (d + 1)|) :
    cubicalHomeomorph n (d + 1) z =
      Fin.cons (intervalCoordinate n (toTop.map (fst (intervalGrid n) (cubicalGrid n d)) z))
        (cubicalHomeomorph n d (toTop.map (snd (intervalGrid n) (cubicalGrid n d)) z)) := by
  unfold cubicalHomeomorph
  exact gridCoordinate_succ n d z

/-- The first or last node, according to the selected endpoint. -/
def endpointNode (n : ℕ) (b : Bool) : IntervalNode n :=
  match b with
  | false => ⟨0⟩
  | true => ⟨Fin.last (width n)⟩

private theorem intervalCoordinate_endpoint {n : ℕ} (b : Bool) :
    intervalCoordinate n (realizedNode.{u} (endpointNode n b)) = RealizedPrism.endpoint b := by
  rw [← intervalHomeomorph_apply]
  cases b
  · exact intervalHomeomorph_first n
  · exact intervalHomeomorph_last n

/-- The endpoint nodes are even grid vertices. -/
theorem endpointNode_even (n : ℕ) (b : Bool) : (endpointNode n b).index.val % 2 = 0 := by
  cases b
  · rfl
  · change (2 * (n + 1)) % 2 = 0
    omega

/-- The node coordinate of the selected endpoint is the corresponding unit interval endpoint. -/
theorem nodeCoordinate_endpoint (n : ℕ) (b : Bool) :
    nodeCoordinate (endpointNode n b) = RealizedPrism.endpoint b := by
  rw [← intervalCoordinate_node.{0}]
  exact intervalCoordinate_endpoint b

/-- The simplicial face insertion that fixes one coordinate to the selected endpoint. -/
def gridFace (n d : ℕ) (i : Fin (d + 1)) (b : Bool) : cubicalGrid.{u} n d ⟶ cubicalGrid n (d + 1) :=
  match d with
  | 0 => lift (SSet.const (nodeVertex (endpointNode n b))) (𝟙 _)
  | d + 1 => Fin.cases (lift (SSet.const (nodeVertex (endpointNode n b))) (𝟙 _))
      (fun j => 𝟙 (intervalGrid n) ⊗ₘ gridFace n d j b) i

private theorem gridFace_first (n d : ℕ) (b : Bool) :
    gridFace.{u} n d 0 b = lift (SSet.const (nodeVertex (endpointNode n b))) (𝟙 _) := by
  cases d <;> rfl

private theorem gridFace_succ (n d : ℕ) (i : Fin (d + 1)) (b : Bool) :
    gridFace.{u} n (d + 1) i.succ b = 𝟙 (intervalGrid n) ⊗ₘ gridFace n d i b := by
  rfl

/-- Projecting an inserted face onto its fixed coordinate gives the actual
constant simplicial map to the selected endpoint node. -/
@[reassoc]
theorem gridFace_projection_self (n d : ℕ) (i : Fin (d + 1)) (b : Bool) :
    gridFace.{u} n d i b ≫ gridProjection n (d + 1) i = SSet.const (nodeVertex (endpointNode n b)) := by
  induction d with
  | zero => rw [Fin.eq_zero i, gridFace_first, gridProjection_zero, lift_fst]
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gridFace_first, gridProjection_zero, lift_fst]
    · rw [gridFace_succ, gridProjection_succ, ← Category.assoc, tensorHom_snd,
        Category.assoc, ih, SSet.comp_const]

private theorem cubicalHomeomorph_face_first (n d : ℕ) (b : Bool) (z : |cubicalGrid.{u} n d|) :
    cubicalHomeomorph n (d + 1) (toTop.map (gridFace n d 0 b) z) =
      Fin.cons (RealizedPrism.endpoint b) (cubicalHomeomorph n d z) := by
  rw [cubicalHomeomorph_succ, gridFace_first, ← toTop.map_comp_apply, ← toTop.map_comp_apply,
    lift_fst, lift_snd, realization_const_nodeVertex, intervalCoordinate_endpoint, toTop.map_id]
  rfl

/-- Under the actual homeomorphism, a realized simplicial face inserts the
chosen endpoint and preserves all other coordinates in order. -/
theorem cubicalHomeomorph_face (n d : ℕ) (i : Fin (d + 1)) (b : Bool) (z : |cubicalGrid.{u} n d|) :
    cubicalHomeomorph n (d + 1) (toTop.map (gridFace n d i b) z) =
      i.insertNth (RealizedPrism.endpoint b) (cubicalHomeomorph n d z) := by
  induction d with
  | zero =>
    rw [Fin.eq_zero i, Fin.insertNth_zero']
    exact cubicalHomeomorph_face_first n 0 b z
  | succ d ih =>
    refine Fin.cases (fun z => ?_) (fun j z => ?_) i z
    · rw [Fin.insertNth_zero']
      exact cubicalHomeomorph_face_first n (d + 1) b z
    · rw [gridFace_succ, cubicalHomeomorph_succ, ← toTop.map_comp_apply, ← toTop.map_comp_apply,
        tensorHom_fst, tensorHom_snd, Category.comp_id, toTop.map_comp_apply, ih,
        cubicalHomeomorph_succ, Fin.insertNth_succ_cons]

/-- The whole simplicial boundary of the product grid. -/
@[expose]
def gridBoundary (n d : ℕ) : (cubicalGrid.{u} n d).Subcomplex :=
  match d with
  | 0 => ⊥
  | d + 1 => ⨆ i : Fin (d + 1), ⨆ b : Bool, Subcomplex.range (gridFace n d i b)

/-- The actual realized range of the simplicial boundary equals the
whole topological cubical boundary under the coordinate homeomorphism. -/
theorem range_realization_gridBoundary (n d : ℕ) :
    Set.range (toTop.map (gridBoundary.{u} n d).ι) = (cubicalHomeomorph n d) ⁻¹' Cube.boundary (Fin d) := by
  ext z
  cases d with
  | zero =>
    constructor
    · rintro ⟨y, _⟩
      obtain ⟨m, x, _, _⟩ := exists_realizationPoint y
      exact x.prop.elim
    · rintro ⟨i, _⟩
      exact i.elim0
  | succ d =>
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint y
      have hx := x.prop
      change x.val ∈ (⨆ i : Fin (d + 1), ⨆ b : Bool, Subcomplex.range (gridFace n d i b)).obj _ at hx
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range] at hx
      obtain ⟨i, b, t, ht⟩ := hx
      have he : toTop.map (gridBoundary n (d + 1)).ι (realizationPoint x w) =
          toTop.map (gridFace n d i b) (realizationPoint t w) := by
        rw [realizationPoint_naturality, realizationPoint_naturality]
        exact congrArg (fun a => realizationPoint a w) ht.symm
      rw [Set.mem_preimage, he, cubicalHomeomorph_face]
      refine ⟨i, ?_⟩
      rw [Fin.insertNth_apply_same]
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨i, hi⟩
      let t := cubicalHomeomorph n (d + 1) z
      let y := (cubicalHomeomorph n d).symm (i.removeNth t)
      obtain ⟨b, hb⟩ : ∃ b : Bool, RealizedPrism.endpoint b = t i := by
        rcases hi with h | h
        · exact ⟨false, h.symm⟩
        · exact ⟨true, h.symm⟩
      have hface : toTop.map (gridFace n d i b) y = z := by
        apply (cubicalHomeomorph n (d + 1)).injective
        rw [cubicalHomeomorph_face, Homeomorph.apply_symm_apply, hb, Fin.insertNth_self_removeNth]
      have hle : Subcomplex.range (gridFace.{u} n d i b) ≤ gridBoundary n (d + 1) := by
        change _ ≤ ⨆ j : Fin (d + 1), ⨆ c : Bool, Subcomplex.range (gridFace n d j c)
        exact (le_iSup (fun c => Subcomplex.range (gridFace n d i c)) b).trans
          (le_iSup (fun j : Fin (d + 1) => ⨆ c : Bool, Subcomplex.range (gridFace n d j c)) i)
      let f := (gridBoundary n (d + 1)).lift (gridFace n d i b) hle
      refine ⟨toTop.map f y, ?_⟩
      rw [← toTop.map_comp_apply, Subcomplex.lift_ι, hface]

end

end HigherToposTheory.RealizedGrid
