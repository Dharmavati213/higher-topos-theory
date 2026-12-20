import HigherToposTheory.Chapter1.CoherentTriangleHom

/-! The coherent triangle edge is nondegenerate in the standard triangle. The first
codegeneracy collapses the middle vertex and sends the edge to a degenerate edge. -/

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
open HigherToposTheory SimplicialThickening SSet
open scoped Simplicial

universe u

namespace CoherentTriangleHomExamples

private abbrev a : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨0⟩⟩
private abbrev b : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨1⟩⟩
private abbrev c : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨2⟩⟩

private abbrev triangle : (Δ[1] : SSet.{u}) ⟶ nerve (a ⟶ c) :=
  thickeningTriangleEdge (x := a) (y := b) (z := c) (by decide) (by decide)

example : stdSimplex.δ (1 : Fin 2) ≫ triangle.{u} ≠ stdSimplex.δ (0 : Fin 2) ≫ triangle.{u} := by
  rw [thickeningTriangleEdge_source, thickeningTriangleEdge_target, ne_comm,
    ← thickeningVertexOfPath_comp]
  intro h
  exact (show ¬ (a.{u}.as = b.as ∨ b.as = c.as) by decide)
    ((thickeningEndpointVertices_comp_eq_iff (x := a) (y := b) (z := c) (by decide) (by decide)).1 h)

example :
    let first : a.{u} ⟶ b := thickeningEndpointPath a.as b.as (by decide)
    let second : b.{u} ⟶ c := thickeningEndpointPath b.as c.as (by decide)
    let direct : a.{u} ⟶ c := thickeningEndpointPath a.as c.as (by decide)
    b.as ∈ (first ≫ second).I ∧ b.as ∉ direct.I := by
  change b.as ∈ ({a.as, b.as} : Set (ULift.{u} (Fin 3))) ∪ {b.as, c.as} ∧
    b.as ∉ ({a.as, c.as} : Set (ULift.{u} (Fin 3)))
  simp

example :
    lift (thickeningVertexOfPath (thickeningEndpointPath a.{u}.as b.as (by decide) : a ⟶ b))
      (thickeningVertexOfPath (thickeningEndpointPath b.as b.as le_rfl : b ⟶ b)) ≫
      eComp SSet.{u} a b b =
      thickeningVertexOfPath (thickeningEndpointPath a.as b.as (by decide) : a ⟶ b) := by
  exact (thickeningEndpointVertices_comp_eq_iff (by decide) le_rfl).2 (Or.inr rfl)

private abbrev collapse : ULift.{u} (Fin 3) →o ULift.{u} (Fin 2) :=
  (SimplexCategory.σ (0 : Fin 2)).toOrderHom.uliftMap

example :
    triangle.{u} ≫ (SimplicialThickening.functor collapse).map a c =
      stdSimplex.σ (0 : Fin 1) ≫ thickeningVertexOfPath
        (thickeningEndpointPath (collapse a.as) (collapse c.as)
          (collapse.monotone (by decide)) :
            (⟨collapse a.as⟩ : SimplicialThickening _) ⟶ ⟨collapse c.as⟩) := by
  rw [thickeningTriangleEdge_naturality]
  exact thickeningTriangleEdge_degenerate _ _ (Or.inl rfl)

end CoherentTriangleHomExamples
