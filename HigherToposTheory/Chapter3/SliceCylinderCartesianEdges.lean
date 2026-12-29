module

public import HigherToposTheory.Chapter2.CartesianEdges
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Detecting Cartesian vertical edges

In the inverse construction in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174),
the Cartesian condition concerns the intervals at the vertices of the
source. It can be checked after restricting to colimit legs in the base.
Over a positive-dimensional simplex, the actual pullback of its boundary
already contains every vertex of the source.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.SimplicialSliceCylinder

variable {X Y S J : SSet.{u}}

private theorem vertical_whiskerRight {A B : SSet.{u}} (k : A ⟶ B)
    (x : A _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ J) :
    lift (SSet.const x) e ≫ (k ▷ J) = lift (SSet.const (k.app (op ⦋0⦌) x)) e := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-- A family of maps jointly surjective on vertices detects the Cartesian
condition on all vertical edges of a simplicial cylinder. -/
theorem forall_isCartesianEdge_vertical_iff_of_vertex_cover {I : Type v} {A : I → SSet.{u}}
    (k : ∀ i, A i ⟶ X)
    (hk : ∀ x : X _⦋0⦌, ∃ (i : I) (a : (A i) _⦋0⦌), (k i).app (op ⦋0⦌) a = x)
    (q : Y ⟶ S) (H : X ⊗ J ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ J) :
    (∀ x : X _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) e ≫ H)) ↔
      ∀ (i : I) (a : (A i) _⦋0⦌), IsCartesianEdge q (lift (SSet.const a) e ≫ (k i ▷ J) ≫ H) := by
  constructor
  · intro h i a
    rw [← Category.assoc, vertical_whiskerRight]
    exact h _
  · intro h x
    obtain ⟨i, a, rfl⟩ := hk x
    simpa only [← Category.assoc, vertical_whiskerRight] using h i a

/-- Taking the actual pullback of the legs of a colimit of base tests gives a
family that detects Cartesian vertical edges. -/
theorem forall_isCartesianEdge_vertical_iff_of_isColimit {I : Type v} [Category.{w} I]
    {D : I ⥤ Over S} {c : Cocone D} (hc : IsColimit c)
    (p : X ⟶ S) (q : Y ⟶ S) (H : pullback c.pt.hom p ⊗ J ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ J) :
    (∀ x : (pullback c.pt.hom p) _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) e ≫ H)) ↔
      ∀ (i : I) (x : (pullback (D.obj i).hom p) _⦋0⦌),
        IsCartesianEdge q (lift (SSet.const x) e ≫
          (((Over.pullback p).map (c.ι.app i)).left ▷ J) ≫ H) := by
  let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let eval := (evaluation _ (Type u)).obj (op ⦋0⦌)
  let F := (Over.pullback p ⋙ Over.forget X) ⋙ eval
  let A (i : I) := pullback (D.obj i).hom p
  let k (i : I) : A i ⟶ pullback c.pt.hom p := ((Over.pullback p).map (c.ι.app i)).left
  have hk (x : (pullback c.pt.hom p) _⦋0⦌) :
      ∃ (i : I) (a : (A i) _⦋0⦌), (k i).app (op ⦋0⦌) a = x := by
    exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves F hc) x
  exact forall_isCartesianEdge_vertical_iff_of_vertex_cover k hk q H e

/-- Every vertex in the total space over a positive-dimensional standard
simplex lifts to the actual pullback of its boundary. -/
private theorem surjective_boundary_pullback_snd_vertices {n : ℕ} (hn : 0 < n)
    (p : X ⟶ (Δ[n] : SSet.{u})) :
    Function.Surjective ((pullback.snd (∂Δ[n]).ι p).app (op ⦋0⦌)) := by
  intro x
  let a : (∂Δ[n] : SSet.{u}) _⦋0⦌ := ⟨p.app (op ⦋0⦌) x, by
    change p.app (op ⦋0⦌) x ∈ (∂Δ[n]).obj (op ⦋0⦌)
    rw [SSet.boundary_obj_eq_univ 0 n hn]
    exact Set.mem_univ _⟩
  have h := (IsPullback.of_hasPullback (∂Δ[n]).ι p).app (op ⦋0⦌)
  obtain ⟨v, _, hv⟩ := Types.exists_of_isPullback h a x rfl
  exact ⟨v, hv⟩

/-- An extension over a positive-dimensional simplex has Cartesian vertical
edges if and only if its restriction to the actual boundary pullback does. -/
theorem forall_isCartesianEdge_vertical_iff_of_boundary {n : ℕ} (hn : 0 < n)
    (p : X ⟶ (Δ[n] : SSet.{u})) (q : Y ⟶ S) (H : X ⊗ J ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ J) :
    (∀ x : X _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) e ≫ H)) ↔
      ∀ x : (pullback (∂Δ[n]).ι p) _⦋0⦌,
        IsCartesianEdge q (lift (SSet.const x) e ≫ (pullback.snd (∂Δ[n]).ι p ▷ J) ≫ H) := by
  simpa only [forall_const] using forall_isCartesianEdge_vertical_iff_of_vertex_cover
    (fun _ : Unit ↦ pullback.snd (∂Δ[n]).ι p)
    (fun x ↦ by
      obtain ⟨a, ha⟩ := surjective_boundary_pullback_snd_vertices hn p x
      exact ⟨(), a, ha⟩) q H e

end HigherToposTheory.SimplicialSliceCylinder
