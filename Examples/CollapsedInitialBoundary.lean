module

import HigherToposTheory.Chapter5.CollapsedInitialBoundary

/-! In the triangle boundary, the edge from vertex 0 to vertex 1 collapses to a point.
Vertex 2 has a distinct image under the actual boundary map. -/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.CollapsedInitialBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private def triangleVertex (i : Fin 3) : (∂Δ[2] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 2]; exact Set.mem_univ _⟩

private def imageVertex (i : Fin 3) : (simplicialSet.{0} 0) _⦋0⦌ :=
  (boundaryMap 0).app (op ⦋0⦌) (triangleVertex i)

private def point : (simplicialSet.{0} 0) _⦋0⦌ :=
  (pointMap 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

private theorem imageVertex_label (i : Fin 3) :
    vertexEquiv 0 (imageVertex i) = if i = 2 then 1 else 0 := by
  have h : (boundaryVertexEquiv.{0} 0).symm i = triangleVertex i :=
    Subtype.ext (boundaryVertexEquiv_symm_val 0 i)
  rw [imageVertex, ← h]
  exact vertexEquiv_boundaryMap 0 i

private theorem point_label : vertexEquiv 0 point = 0 :=
  vertexEquiv_pointMap _ _

private theorem triangle_images : imageVertex 0 = point ∧ imageVertex 1 = point ∧ imageVertex 2 ≠ point := by
  refine ⟨(vertexEquiv 0).injective ?_, (vertexEquiv 0).injective ?_, ?_⟩
  · rw [imageVertex_label, point_label]
    decide
  · rw [imageVertex_label, point_label]
    decide
  · intro h
    have h' := congrArg (vertexEquiv 0) h
    rw [imageVertex_label, point_label] at h'
    simp at h'

private abbrev coherentVertex {X : SSet.{0}} (v : X _⦋0⦌) :
    topologicalCoherentRealization.obj X :=
  RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso v

private theorem coherentVertex_map {X Y : SSet.{0}} (f : X ⟶ Y) (v : X _⦋0⦌) :
    (topologicalCoherentRealization.map f).obj (coherentVertex v) =
      coherentVertex (f.app (op ⦋0⦌) v) :=
  RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso f v

example :
    let B := (topologicalCoherentRealization.map (boundaryMap.{0} 0)).obj
    let P := (topologicalCoherentRealization.map (pointMap.{0} 0)).obj
      (coherentVertex (stdSimplex.obj₀Equiv.symm 0))
    B (coherentVertex (triangleVertex 0)) = P ∧
      B (coherentVertex (triangleVertex 1)) = P ∧ B (coherentVertex (triangleVertex 2)) ≠ P := by
  dsimp only
  simp only [coherentVertex_map]
  change coherentVertex (imageVertex 0) = coherentVertex point ∧
    coherentVertex (imageVertex 1) = coherentVertex point ∧
    coherentVertex (imageVertex 2) ≠ coherentVertex point
  obtain ⟨h₀, h₁, h₂⟩ := triangle_images
  exact ⟨congrArg coherentVertex h₀, congrArg coherentVertex h₁, fun h =>
    h₂ ((mono_iff_injective (coherentRealizationObjectsIso.inv.app _)).1 inferInstance h)⟩
