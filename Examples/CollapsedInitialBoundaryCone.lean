module

import HigherToposTheory.Chapter5.CollapsedInitialBoundaryCone
import all HigherToposTheory.Chapter5.CollapsedInitialBoundary

/-! For the triangle, the joined boundary has two edges to vertex 2. The
comparison takes its collapsed source to the common image of vertices 0 and 1
and its apex to the distinct image of vertex 2. -/

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory HigherToposTheory.CollapsedInitialBoundary
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

noncomputable section

private abbrev imageVertex (i : Fin 3) : (simplicialSet.{0} 0) _⦋0⦌ :=
  (boundaryMap 0).app (op ⦋0⦌) ((boundaryVertexEquiv.{0} 0).symm i)

private abbrev coherentVertex {X : SSet.{0}} (x : X _⦋0⦌) : coherentRealization.obj X :=
  vertex coherentRealization coherentRealizationObjectsIso x

example :
    let f := (coherentRealization.map (coneIso.{0} 0).hom).obj
    let s := f (coherentVertex (pointBaseSource (∂Δ[1] : SSet.{0})))
    let t := f (coherentVertex (pointBaseTarget (∂Δ[1] : SSet.{0})))
    s = coherentVertex (imageVertex 0) ∧
      s = coherentVertex (imageVertex 1) ∧
      s = coherentVertex ((pointMap 0).app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
      t = coherentVertex (imageVertex 2) ∧ t ≠ s := by
  have h₀ : imageVertex 0 = collapsedVertex 0 := boundaryMap_app_initialVertex 0 0
  have h₁ : imageVertex 1 = collapsedVertex 0 := boundaryMap_app_initialVertex 0 1
  have h₂ : imageVertex 2 = lastVertex 0 := rfl
  have hs : (coherentRealization.map (coneIso.{0} 0).hom).obj
      (coherentVertex (pointBaseSource (∂Δ[1]))) = coherentVertex (collapsedVertex 0) :=
    (vertex_map coherentRealization coherentRealizationObjectsIso (coneIso 0).hom _).trans
      (congrArg coherentVertex (coneIso_hom_source 0))
  have ht : (coherentRealization.map (coneIso.{0} 0).hom).obj
      (coherentVertex (pointBaseTarget (∂Δ[1]))) = coherentVertex (lastVertex 0) :=
    (vertex_map coherentRealization coherentRealizationObjectsIso (coneIso 0).hom _).trans
      (congrArg coherentVertex (coneIso_hom_target 0))
  dsimp only
  rw [hs, ht, h₀, h₁, h₂, pointMap_app_vertex]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have h' := (mono_iff_injective (coherentRealizationObjectsIso.inv.app _)).1 inferInstance h
  change lastVertex 0 = collapsedVertex 0 at h'
  have hlabel : vertexEquiv 0 (imageVertex 2) = vertexEquiv 0 (imageVertex 0) :=
    congrArg (vertexEquiv 0) (h₂.trans (h'.trans h₀.symm))
  simp only [imageVertex, vertexEquiv_boundaryMap] at hlabel
  exact (by decide : ¬ (if (2 : Fin 3) = Fin.last 2 then (1 : Fin 2) else 0) =
    (if (0 : Fin 3) = Fin.last 2 then 1 else 0)) hlabel

example :
    (pointBaseStraighteningComparison (∂Δ[1] : SSet.{0}) ≫
      realizedHomMap coherentRealization coherentRealizationObjectsIso (coneIso 0).hom
        (coneIso_hom_source 0) (coneIso_hom_target 0)) ≫ sphereProjection 0 =
      coherentRightMappingProjection.app (∂Δ[1] : SSet.{0}) :=
  (congrArg (· ≫ sphereProjection 0) (forwardHomIso_inv.{0} 0).symm).trans
    (forwardHomIso_inv_sphereProjection 0)
