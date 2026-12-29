module

import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EnrichedCartesianSquareExamples

noncomputable section

private abbrev arrowCategory := SimplicialWalkingArrow.asSCat (𝟙_ SSet.{u})
private abbrev source : arrowCategory.{u} := SimplicialWalkingArrow.source (𝟙_ SSet.{u})
private abbrev target : arrowCategory.{u} := SimplicialWalkingArrow.target (𝟙_ SSet.{u})

private abbrev arrowPoint : 𝟙_ SSet.{u} ⟶ (source.{u} ⟶[SSet.{u}] target.{u}) :=
  𝟙 _

-- The walking arrow has distinct endpoints. Its native Hom squares for the
-- identity enriched functor are strict pullbacks with two identity legs.
example :
    stdSimplex.δ (1 : Fin 2) ≫ (coherentNerveEdgeOfPoint arrowPoint.{u}).val ≠
      stdSimplex.δ (0 : Fin 2) ≫ (coherentNerveEdgeOfPoint arrowPoint.{u}).val ∧
    IsCartesianEdge (simplicialNerveFunctor.map (𝟙 arrowCategory.{u}))
      (coherentNerveEdgeOfPoint arrowPoint.{u}).val := by
  constructor
  · intro h
    let e := coherentNerveEdgeOfPoint arrowPoint.{u}
    change stdSimplex.map (SimplexCategory.δ 1) ≫ e.val =
      stdSimplex.map (SimplexCategory.δ 0) ≫ e.val at h
    have h' := congrArg (fun g ↦ coherentNerveVertexEquiv arrowCategory.{u} (SSet.yonedaEquiv g)) h
    have he : source.{u} = target.{u} := e.property.1.symm.trans (h'.trans e.property.2)
    cases he
  · let := tensorUnit_kanComplex.{u}
    have hKan := walkingArrow_kanHom (𝟙_ SSet.{u})
    let F : arrowCategory.{u} ⟶ arrowCategory.{u} := 𝟙 _
    have hFib (a b : arrowCategory.{u}) : Fibration (F.map a b) := by
      change Fibration (𝟙 (a ⟶[SSet.{u}] b))
      infer_instance
    refine (isPCartesianEdge_coherentNerveEdgeOfPoint_iff F hKan hKan hFib arrowPoint.{u}).2 ?_
    intro a
    change IsHomotopyCartesian (enrichedHomPostcompose a arrowPoint.{u}) (𝟙 _) (𝟙 _)
      (enrichedHomPostcompose a (arrowPoint.{u} ≫ 𝟙 _))
    rw [Category.comp_id]
    exact isHomotopyCartesian_of_isPullback (IsPullback.id_vert _)

end

end EnrichedCartesianSquareExamples
