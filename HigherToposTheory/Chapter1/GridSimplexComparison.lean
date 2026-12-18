module

public import HigherToposTheory.Chapter1.GridFaceKanComparison
import all HigherToposTheory.Chapter1.RealizedBooleanCube
import all HigherToposTheory.Chapter1.RealizedCubicalGrid

/-!
# Compare the finite cubical grid with the standard simplex

In each coordinate, send the final midpoint and the final vertex to the
upper endpoint, and send earlier nodes to the lower endpoint. The map
to the Boolean cube preserves each specified face. The composite to the
standard simplex and its boundary restriction are both inverted in the
Kan homotopy category.

This extends the one-dimensional comparison in
`Examples/GridFaceKanComparison.lean` to every grid and dimension.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizedGrid

private def IsUpper {n : ℕ} (a : IntervalNode n) : Prop :=
  width n ≤ a.index.val + 1

private theorem isUpper_mono {n : ℕ} {a b : IntervalNode n} (hab : a ≤ b)
    (ha : IsUpper a) : IsUpper b := by
  have ha' := a.index.isLt
  have hb' := b.index.isLt
  change a = b ∨ (a.index.val % 2 = 0 ∧
    (a.index.val + 1 = b.index.val ∨ b.index.val + 1 = a.index.val)) at hab
  rcases hab with rfl | ⟨he, h | h⟩
  · exact ha
  · unfold IsUpper width at *
    omega
  · unfold IsUpper width at *
    omega

private theorem isUpper_endpoint (n : ℕ) (b : Bool) :
    IsUpper (endpointNode n b) ↔ b = true := by
  cases b
  · simp [IsUpper, endpointNode, width]
    omega
  · simp [IsUpper, endpointNode]

private def cubeChain {n d : ℕ} {m : SimplexCategory} (x : (cubicalGrid.{u} n d).obj (op m)) :
    Fin (m.len + 1) →o Set (ULift.{u} (Fin d)) where
  toFun j := {i | IsUpper (intervalSimplexNode ((gridProjection n d i.down).app (op m) x) j)}
  monotone' _ _ hj := fun i hi ↦
    isUpper_mono (intervalSimplexNode_mono ((gridProjection n d i.down).app (op m) x) hj) hi

/-- Each factor of the grid collapses to its endpoint set in the Boolean cube. -/
def gridToBooleanCube (n d : ℕ) : cubicalGrid.{u} n d ⟶ simplicialCube d where
  app m := ↾fun x ↦ (cubeChain (m := m.unop) x).monotone.functor
  naturality m r f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    ext i
    change IsUpper (intervalSimplexNode
        ((gridProjection n d i.down).app r ((cubicalGrid n d).map f x)) j) ↔
      IsUpper (intervalSimplexNode ((gridProjection n d i.down).app m x) (f.unop.toOrderHom j))
    rw [NatTrans.naturality_apply (gridProjection n d i.down) f x]
    exact iff_of_eq (congrArg IsUpper (intervalSimplexNode_map f.unop _ j))

/-- A grid face lies over the Boolean cube face with the same coordinate and endpoint. -/
theorem gridToBooleanCube_preservesGridFaces (n d : ℕ) :
    PreservesGridFaces n d (gridToBooleanCube.{u} n d) := by
  cases d with
  | zero => exact preservesGridFaces_zero _
  | succ d =>
    apply (preservesGridFaces_succ _).2
    intro i b
    rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
    apply (RealizedBooleanCube.mem_face i b).2
    intro j
    change IsUpper (intervalSimplexNode
        ((gridProjection n (d + 1) i).app (op ⦋m⦌) ((gridFace n d i b).app (op ⦋m⦌) y)) j) ↔
      b = true
    have h := NatTrans.congr_app (gridFace_projection_self.{u} n d i b) (op ⦋m⦌)
    change (gridFace n d i b).app (op ⦋m⦌) ≫ (gridProjection n (d + 1) i).app (op ⦋m⦌) =
      (SSet.const (nodeVertex (endpointNode n b))).app (op ⦋m⦌) at h
    rw [← ConcreteCategory.comp_apply, h, intervalSimplexNode_const, isUpper_endpoint]

/-- The map of the given grid to the standard simplex. -/
noncomputable def gridToSimplex (n d : ℕ) : cubicalGrid.{u} n d ⟶ Δ[d] :=
  gridToBooleanCube n d ≫ simplicialCubeToSimplex d

/-- The restriction of the comparison to the two actual boundaries. -/
noncomputable def gridBoundaryToSimplexBoundary (n d : ℕ) :
    (gridBoundary n d : SSet.{u}) ⟶ ∂Δ[d] :=
  gridBoundaryRestriction (gridToBooleanCube_preservesGridFaces n d) ≫
    simplicialCubeBoundaryToSimplexBoundary d

@[reassoc]
theorem gridBoundaryToSimplexBoundary_ι (n d : ℕ) :
    gridBoundaryToSimplexBoundary.{u} n d ≫ (boundary d).ι =
      (gridBoundary n d).ι ≫ gridToSimplex n d := by
  rw [gridBoundaryToSimplexBoundary, gridToSimplex, Category.assoc,
    simplicialCubeBoundaryToSimplexBoundary_ι, ← Category.assoc, gridBoundaryRestriction_ι,
    Category.assoc]

theorem gridToSimplex_isIso_kanClass (n d : ℕ) :
    IsIso (toKanHomotopyCategory.map (gridToSimplex.{u} n d)) := by
  have := gridComparison_isIso_kanClass (gridToBooleanCube.{u} n d)
  have := simplicialCubeToSimplex_isIso_kanClass.{u} d
  rw [gridToSimplex, Functor.map_comp]
  infer_instance

theorem gridBoundaryToSimplexBoundary_isIso_kanClass (n d : ℕ) :
    IsIso (toKanHomotopyCategory.map (gridBoundaryToSimplexBoundary.{u} n d)) := by
  have h := gridToBooleanCube_preservesGridFaces.{u} n d
  have := gridBoundaryComparison_isIso_kanClass h _ (gridBoundaryRestriction_ι h).symm
  have := simplicialCubeBoundaryToSimplexBoundary_isIso_kanClass.{u} d
  rw [gridBoundaryToSimplexBoundary, Functor.map_comp]
  infer_instance

end HigherToposTheory.RealizedGrid
