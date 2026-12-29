module

import HigherToposTheory.Chapter1.SingularSphereComparison

open CategoryTheory Convexity HigherToposTheory
open HigherToposTheory.RealizedSimplexBoundaryCoordinates HigherToposTheory.SingularSphereComparison
open SSet Simplicial
open scoped Topology

namespace SingularSphereComparisonExamples

noncomputable section

private abbrev realCG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of ℝ, isWeakHausdorff_of_t2 ℝ⟩

private def endpoint (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
  boundary.ι i

private def endpointPoint (i : Fin 2) : |(∂Δ[1] : SSet.{0})| :=
  toTop.map (endpoint i) default

private def boundaryCoordinate : C(|(∂Δ[1] : SSet.{0})|, cgForgetToTop.obj realCG) :=
  ⟨fun x ↦ (boundaryHomeo 1 x).val.weights 0,
    (StdSimplex.continuous_weights_apply ℝ 0).comp
      (continuous_subtype_val.comp (boundaryHomeo 1).continuous)⟩

private theorem endpoint_coordinates (i : Fin 2) :
    (boundaryHomeo 1 (endpointPoint i)).val = StdSimplex.single (i.succAbove 0) := by
  rw [boundaryHomeo_apply, endpointPoint, endpoint, ← toTop.map_comp_apply, boundary.ι_ι]
  change ⦋1⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ i)) default) = _
  rw [SimplexCategory.toTopHomeo_naturality_apply,
    Subsingleton.elim (⦋0⦌.toTopHomeo.{0} default) (StdSimplex.single 0), StdSimplex.map_single]
  rfl

private theorem boundaryCoordinate_endpoints :
    boundaryCoordinate (endpointPoint 1) = (1 : ℝ) ∧ boundaryCoordinate (endpointPoint 0) = (0 : ℝ) := by
  change (boundaryHomeo 1 (endpointPoint 1)).val.weights 0 = 1 ∧
    (boundaryHomeo 1 (endpointPoint 0)).val.weights 0 = 0
  rw [endpoint_coordinates, endpoint_coordinates]
  simp [StdSimplex.single]

private def singularProbe : (∂Δ[1] : SSet.{0}) ⟶ cgSingular.obj realCG :=
  sSetTopAdj.homEquiv _ _ (TopCat.ofHom boundaryCoordinate) ≫ (cgSingularIso.app realCG).inv

private def sphereProbe :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, cgForgetToTop.obj realCG) :=
  boundaryCoordinate.comp (realizedBoundarySphereHomeo 0).symm

private def vertexValue (f : (∂Δ[1] : SSet.{0}) ⟶ cgSingular.obj realCG) (i : Fin 2) :
    cgForgetToTop.obj realCG :=
  TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv (endpoint i ≫ f ≫ (cgSingularIso.app realCG).hom))

private theorem singularProbe_vertex (i : Fin 2) :
    vertexValue singularProbe i = boundaryCoordinate (endpointPoint i) := by
  simp only [vertexValue, singularProbe, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  rfl

-- Start with an actual simplicial map. Its continuous sphere map takes
-- distinct values at the points coming from the two actual cofaces.
example :
    singularSphereMapEquiv 0 realCG singularProbe
        (realizedBoundarySphereHomeo 0 (endpointPoint 1)) = (1 : ℝ) ∧
      singularSphereMapEquiv 0 realCG singularProbe
        (realizedBoundarySphereHomeo 0 (endpointPoint 0)) = (0 : ℝ) := by
  have value (i : Fin 2) :
      singularSphereMapEquiv 0 realCG singularProbe
          (realizedBoundarySphereHomeo 0 (endpointPoint i)) =
        boundaryCoordinate (endpointPoint i) :=
    (singularSphereMapEquiv_vertex 0 singularProbe (endpoint i)).trans (singularProbe_vertex i)
  exact ⟨(value 1).trans boundaryCoordinate_endpoints.1,
    (value 0).trans boundaryCoordinate_endpoints.2⟩

-- Start with a continuous sphere map. Its inverse image takes the same
-- distinct values on the actual simplicial endpoints.
example :
    vertexValue ((singularSphereMapEquiv 0 realCG).symm sphereProbe) 1 = (1 : ℝ) ∧
      vertexValue ((singularSphereMapEquiv 0 realCG).symm sphereProbe) 0 = (0 : ℝ) := by
  have value (i : Fin 2) :
      vertexValue ((singularSphereMapEquiv 0 realCG).symm sphereProbe) i =
        boundaryCoordinate (endpointPoint i) := by
    rw [vertexValue, ← singularSphereMapEquiv_vertex, Equiv.apply_symm_apply]
    change boundaryCoordinate ((realizedBoundarySphereHomeo 0).symm
      (realizedBoundarySphereHomeo 0 (endpointPoint i))) = _
    rw [Homeomorph.symm_apply_apply]
  exact ⟨(value 1).trans boundaryCoordinate_endpoints.1,
    (value 0).trans boundaryCoordinate_endpoints.2⟩

end

end SingularSphereComparisonExamples
