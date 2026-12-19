import HigherToposTheory.Chapter1.CoherentTriangleHom

/-! The coherent triangle edge is nondegenerate in the standard triangle. The first
codegeneracy collapses the middle vertex and sends the edge to a degenerate edge. -/

open CategoryTheory HigherToposTheory SimplicialThickening SSet
open scoped Simplicial

universe u

namespace CoherentTriangleHomExamples

private abbrev a : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨0⟩⟩
private abbrev b : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨1⟩⟩
private abbrev c : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨2⟩⟩

private abbrev triangle : (Δ[1] : SSet.{u}) ⟶ nerve (a ⟶ c) :=
  thickeningTriangleEdge (x := a) (y := b) (z := c) (by decide) (by decide)

example : stdSimplex.δ (1 : Fin 2) ≫ triangle.{u} ≠ stdSimplex.δ (0 : Fin 2) ≫ triangle.{u} := by
  rw [thickeningTriangleEdge_source, thickeningTriangleEdge_target]
  intro h
  unfold thickeningVertexOfPath at h
  have hpaths := congrArg (fun k : ComposableArrows (a.{u} ⟶ c) 0 ↦ k.obj 0)
    (SSet.yonedaEquiv.symm.injective h)
  have hin := Iff.of_eq (congrArg (fun p : a ⟶ c ↦ b.as ∈ p.I) hpaths)
  change b.as ∈ ({a.as, c.as} : Set (ULift.{u} (Fin 3))) ↔
    b.as ∈ ({a.as, b.as} : Set (ULift.{u} (Fin 3))) ∪ {b.as, c.as} at hin
  exact (by simp : b.as ∉ ({a.as, c.as} : Set (ULift.{u} (Fin 3))))
    (hin.mpr (Or.inl (by simp)))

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
