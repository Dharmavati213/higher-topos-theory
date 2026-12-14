module

public import HigherToposTheory.Chapter1.PositiveSimplexApproximation
public import HigherToposTheory.Chapter1.LabeledCubicalPrism
public import HigherToposTheory.Chapter1.RealizedCubicalGrid
import all HigherToposTheory.Chapter1.RealizedCubicalGrid
import all HigherToposTheory.Chapter1.RelativeGridLabels
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Positive labels and the actual ends of the incidence grid prism

A single Lebesgue number suffices for a map into a labeled realization,
without conditions at the boundary. We also identify the restrictions of
the prism coordinates along the ends and the product with the boundary.
-/

public section

open CategoryTheory SSet Opposite MonoidalCategory CartesianMonoidalCategory Convexity
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory.RealizedGrid

open LabeledSimplicialResolution

noncomputable section

variable {D D' K L : SSet.{u}} {n d : ℕ}

/-- The continuous coordinate map on the realized grid. -/
def gridCoordinates (n d : ℕ) : C(|cubicalGrid.{u} n d|, Fin d → I) :=
  ⟨cubicalHomeomorph n d, (cubicalHomeomorph n d).continuous⟩

theorem gridCoordinates_apply (z : |cubicalGrid.{u} n d|) :
    gridCoordinates n d z = cubicalHomeomorph n d z := by rfl

/-- Positive labels for an arbitrary cube. The boundary may vary freely. -/
theorem exists_gridLabels (g : C(Fin d → I, |functor.obj K|)) :
    ∃ n, Nonempty (PositiveLabels (cubicalGrid.{u} n d) (g.comp (gridCoordinates n d))) := by
  classical
  let U (k : ℕ) := g ⁻¹' positiveLabelLocus K k
  have hU (k : ℕ) : IsOpen (U k) := (isOpen_positiveLabelLocus K k).preimage g.continuous
  have hcover : Set.univ ⊆ ⋃ k, U k := by
    unfold U
    rw [← Set.preimage_iUnion, iUnion_positiveLabelLocus, Set.preimage_univ]
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hmesh : (2 : ℝ) / width n < δ := by
    have he : (2 : ℝ) / width n = 1 / ((n : ℝ) + 1) := by
      push_cast
      field_simp
    rwa [he]
  let l (c : GridNodes n d) := Classical.choose (hcover (nodePoint c) (Set.mem_univ _))
  refine ⟨n, ⟨⟨gridSimplexLabel l, gridSimplexLabel_map l, ?_⟩⟩⟩
  intro m x w
  apply mem_positiveLabelIntersection.mpr
  intro k
  obtain ⟨j, hj⟩ := ((gridSimplexLabel l x).mem_labels k.val).mp k.prop
  obtain ⟨c, hc, hl⟩ := cornerLabel_mem l (gridSimplexNodes x j)
  rw [← show l c = k.val from hl.trans hj]
  exact Classical.choose_spec (hcover (nodePoint c) (Set.mem_univ _))
    ((gridCorner_dist x w j hc).trans_lt hmesh)

/-- Each time endpoint gives an inclusion natural in the spatial domain. -/
def gridEnd (n : ℕ) (X : SSet.{u}) (b : Bool) : X ⟶ intervalGrid n ⊗ X :=
  lift (SSet.const (nodeVertex (endpointNode n b))) (𝟙 X)

@[reassoc (attr := simp)]
theorem gridEnd_fst (n : ℕ) (X : SSet.{u}) (b : Bool) :
    gridEnd n X b ≫ fst _ _ = SSet.const (nodeVertex (endpointNode n b)) :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem gridEnd_snd (n : ℕ) (X : SSet.{u}) (b : Bool) :
    gridEnd n X b ≫ snd _ _ = 𝟙 X :=
  lift_snd _ _

@[reassoc]
theorem gridEnd_naturality (n : ℕ) (f : D ⟶ D') (b : Bool) :
    gridEnd n D b ≫ intervalGrid n ◁ f = f ≫ gridEnd n D' b := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [gridEnd, Category.assoc, ← id_tensorHom, tensorHom_fst, lift_fst,
      Category.comp_id, SSet.comp_const]
  · simp only [gridEnd, Category.assoc, ← id_tensorHom, tensorHom_snd, lift_snd, lift_snd_assoc,
      Category.id_comp, Category.comp_id]

private def splitTime (d : ℕ) : C(Fin (d + 1) → I, I × (Fin d → I)) :=
  ⟨fun t => (t 0, Fin.tail t), (continuous_apply 0).prodMk
    (continuous_pi fun j => continuous_apply j.succ)⟩

/-- Actual time and spatial coordinates on the realized incidence grid prism. -/
def prismCoordinates (n d : ℕ) :
    C(|intervalGrid.{u} n ⊗ cubicalGrid n d|, I × (Fin d → I)) :=
  (splitTime d).comp (gridCoordinates n (d + 1))

theorem exists_prismLabels (P : C(I × (Fin d → I), |functor.obj K|)) :
    ∃ n, Nonempty (PositiveLabels (intervalGrid.{u} n ⊗ cubicalGrid n d)
      (P.comp (prismCoordinates n d))) :=
  exists_gridLabels (P.comp (splitTime d))

theorem prismCoordinates_end (b : Bool) (z : |cubicalGrid.{u} n d|) :
    prismCoordinates n d (toTop.map (gridEnd n _ b) z) =
      (RealizedPrism.endpoint b, gridCoordinates n d z) := by
  change (splitTime d) (cubicalHomeomorph n (d + 1) (toTop.map (gridEnd n _ b) z)) = _
  rw [show gridEnd.{u} n (cubicalGrid n d) b = _ from (gridFace_first n d b).symm,
    cubicalHomeomorph_face_first]
  refine Prod.ext rfl ?_
  simp only [splitTime, ContinuousMap.coe_mk, Fin.tail_cons, gridCoordinates]

theorem prismCoordinates_side (z : |intervalGrid.{u} n ⊗ (gridBoundary n d : SSet)|) :
    (prismCoordinates n d (toTop.map (intervalGrid n ◁ (gridBoundary n d).ι) z)).2 =
      gridCoordinates n d (toTop.map (gridBoundary n d).ι (toTop.map (snd _ _) z)) := by
  change Fin.tail (cubicalHomeomorph n (d + 1) (toTop.map _ z)) = _
  rw [cubicalHomeomorph_succ, Fin.tail_cons, ← toTop.map_comp_apply,
    ← id_tensorHom, tensorHom_snd, toTop.map_comp_apply]
  rfl

/-- The actual image of each grid face lies in the corresponding Boolean face. -/
def PreservesGridFaces (n d : ℕ) : (cubicalGrid.{u} n d ⟶ simplicialCube d) → Prop :=
  match d with
  | 0 => fun _ => True
  | d + 1 => fun ρ => ∀ (i : Fin (d + 1)) (b : Bool),
      Subcomplex.range (gridFace n d i b ≫ ρ) ≤ RealizedBooleanCube.face i b

theorem preservesGridFaces_zero (ρ : cubicalGrid.{u} n 0 ⟶ simplicialCube 0) :
    PreservesGridFaces n 0 ρ := by trivial

theorem preservesGridFaces_succ (ρ : cubicalGrid.{u} n (d + 1) ⟶ simplicialCube (d + 1)) :
    PreservesGridFaces n (d + 1) ρ ↔ ∀ (i : Fin (d + 1)) (b : Bool),
      Subcomplex.range (gridFace n d i b ≫ ρ) ≤ RealizedBooleanCube.face i b := by rfl

/-- Four simplicial maps on a common grid and their strict restrictions.
The lower corner is compared in the original source, before applying q. -/
structure GridPrism (n : ℕ) (q : K ⟶ L) (a : (simplicialCubeBoundary d : SSet) ⟶ K)
    (b : simplicialCube d ⟶ L) where
  prism : intervalGrid n ⊗ cubicalGrid n d ⟶ L
  lower : cubicalGrid n d ⟶ K
  upper : cubicalGrid n d ⟶ simplicialCube d
  sides : intervalGrid n ⊗ (gridBoundary n d : SSet) ⟶ (simplicialCubeBoundary d : SSet)
  bottom : gridEnd n _ false ≫ prism = lower ≫ q
  top : gridEnd n _ true ≫ prism = upper ≫ b
  side : intervalGrid n ◁ (gridBoundary n d).ι ≫ prism = sides ≫ a ≫ q
  bottom_corner : (gridBoundary n d).ι ≫ lower = gridEnd n _ false ≫ sides ≫ a
  top_corner : (gridBoundary n d).ι ≫ upper = gridEnd n _ true ≫ sides ≫ (simplicialCubeBoundary d).ι
  faces : PreservesGridFaces n d upper

end
end HigherToposTheory.RealizedGrid
