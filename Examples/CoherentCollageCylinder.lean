module

import all HigherToposTheory.Chapter2.OrdinalStraightening
import HigherToposTheory.Chapter5.CoherentCollageCylinder

/-! The inclusion of a point as the final object in the walking arrow has a
cylinder edge whose endpoints are the source point and the final target. -/

open CategoryTheory HigherToposTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories (SimplicialEnrichedCollage)
open scoped Simplicial

noncomputable section

private abbrev P := discreteSimplicialCategory (Cat.of (Fin 1))
private abbrev B := discreteSimplicialCategory (Cat.of (Fin 2))

private def finalFunctor : Fin 1 ⥤ Fin 2 :=
  (show Monotone (fun _ : Fin 1 ↦ (1 : Fin 2)) from monotone_const).functor

private def includeFinal : P ⟶ B :=
  discreteSimplicialMap finalFunctor.toCatHom

private abbrev point : P := (0 : Fin 1)
private abbrev last : B := (1 : Fin 2)

private def vertical : (Δ[1] : SSet.{0}) ⟶ simplicialNerveFunctor.obj (simplicialCollage includeFinal) :=
  CartesianMonoidalCategory.lift (SSet.const ((coherentNerveVertexEquiv P).symm point))
    (𝟙 (Δ[1] : SSet.{0})) ≫ coherentCollageCylinder includeFinal

example :
    coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ vertical)) =
      SimplicialEnrichedCollage.source includeFinal point ∧
    coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ vertical)) =
      SimplicialEnrichedCollage.target includeFinal last := by
  rw [vertical, coherentCollageCylinder_vertical]
  refine ⟨(coherentCollageBridge includeFinal point).property.1, ?_⟩
  have h : includeFinal.obj point = last := discreteSimplicialMap_obj finalFunctor.toCatHom point
  exact (coherentCollageBridge includeFinal point).property.2.trans
    (congrArg (SimplicialEnrichedCollage.target includeFinal) h)
