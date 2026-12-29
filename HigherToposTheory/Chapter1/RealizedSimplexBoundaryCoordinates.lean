module

public import HigherToposTheory.Chapter1.RealizedBooleanCube

/-!
# Barycentric coordinates on realized simplex boundaries

The ambient standard-simplex comparison identifies the image of the actual
realized boundary with the points having a zero barycentric coordinate.
This is the geometric boundary needed for the comparison of sphere tests in
HTT Remark 5.3.1.6 (April 2017 edition, printed p. 382).
-/

public section

open CategoryTheory Convexity SSet Simplicial
open scoped Topology

universe u

namespace HigherToposTheory.RealizedSimplexBoundaryCoordinates

noncomputable section

/-- Points of the topological standard simplex that have a zero coordinate. -/
@[expose]
def barycentricBoundary (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) :=
  {w | ∃ i, w.weights i = 0}

/-- The unique coordinate of a point of the zero-simplex has weight one. -/
@[simp]
theorem barycentricBoundary_zero : barycentricBoundary 0 = ∅ := by
  ext w
  simp [barycentricBoundary]

/-- The realized coface that omits vertex `i` has exactly the points with
weight zero at `i` as its image in the ambient chart. -/
theorem range_coface {n : ℕ} (i : Fin (n + 2)) :
    Set.range (toTop.map (stdSimplex.{u}.δ i)) =
      ⦋n + 1⦌.toTopHomeo ⁻¹' {w | w.weights i = 0} := by
  let e := ⦋n + 1⦌.toTopHomeo.{u}
  have hmap (y : |(Δ[n] : SSet.{u})|) :
      e (toTop.map (stdSimplex.δ i) y) =
        (⦋n⦌.toTopHomeo y).map i.succAbove :=
    SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ i) y
  have hcoord (w : StdSimplex ℝ (Fin (n + 2))) :
      w ∈ Set.range (StdSimplex.map i.succAbove) ↔ w.weights i = 0 := by
    rw [StdSimplex.mem_range_map_iff, Fin.range_succAbove]
    simp
  ext z
  change z ∈ Set.range (toTop.map (stdSimplex.δ i)) ↔ (e z).weights i = 0
  constructor
  · rintro ⟨y, rfl⟩
    rw [hmap]
    exact (hcoord _).1 ⟨_, rfl⟩
  · intro hz
    obtain ⟨w, hw⟩ := (hcoord _).2 hz
    refine ⟨⦋n⦌.toTopHomeo.symm w, e.injective ?_⟩
    rw [hmap, Homeomorph.apply_symm_apply]
    exact hw

/-- The image of the actual realized simplicial boundary in the ambient
simplex consists of the points with a zero barycentric coordinate. -/
theorem range_boundary (n : ℕ) :
    Set.range (toTop.map (boundary.{u} n).ι) = ⦋n⦌.toTopHomeo ⁻¹' barycentricBoundary n := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint y
    obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.prop
    refine ⟨i, ?_⟩
    rw [realizationPoint_naturality, realizationPoint_stdSimplex]
    exact (StdSimplex.mem_range_map_iff _ _).1 ⟨w, rfl⟩ i hi
  · intro hz
    cases n with
    | zero =>
      rw [barycentricBoundary_zero, Set.preimage_empty] at hz
      exact hz.elim
    | succ n =>
      obtain ⟨i, hi⟩ := hz
      have h : z ∈ Set.range (toTop.map (stdSimplex.δ i)) := by
        rw [range_coface]
        exact hi
      obtain ⟨y, rfl⟩ := h
      refine ⟨toTop.map (boundary.ι i) y, ?_⟩
      rw [← toTop.map_comp_apply, boundary.ι_ι]

/-- The ambient simplex chart restricted to the actual realized boundary. -/
def boundaryHomeo (n : ℕ) :
    |(∂Δ[n] : SSet.{u})| ≃ₜ barycentricBoundary n := by
  let i := (boundary.{u} n).ι
  let e := ⦋n⦌.toTopHomeo.{u}
  let f (y : |(∂Δ[n] : SSet.{u})|) : barycentricBoundary n :=
    ⟨e (toTop.map i y), by
      change toTop.map i y ∈ e ⁻¹' barycentricBoundary n
      rw [← range_boundary]
      exact Set.mem_range_self y⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ RealizedBooleanCube.injective_realization i
      (e.injective (congrArg Subtype.val h)), ?_⟩
    intro t
    have ht : e.symm t.val ∈ Set.range (toTop.map i) := by
      rw [range_boundary, Set.mem_preimage, Homeomorph.apply_symm_apply]
      exact t.prop
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, Subtype.ext ((congrArg e hy).trans (e.apply_symm_apply _))⟩
  letI := compactSpace_realization (∂Δ[n] : SSet.{u})
  letI : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((e.continuous.comp (toTop.map i).hom.continuous).subtype_mk _)

/-- The restricted comparison commutes with the actual realized inclusion. -/
theorem boundaryHomeo_apply (n : ℕ) (y : |(∂Δ[n] : SSet.{u})|) :
    (boundaryHomeo n y).val = ⦋n⦌.toTopHomeo (toTop.map (boundary n).ι y) := by
  rfl

end

end HigherToposTheory.RealizedSimplexBoundaryCoordinates
