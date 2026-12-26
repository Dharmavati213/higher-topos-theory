module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.PresheafLimitsColimits

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

private abbrev shape := (Δ[1] : SSet.{1})
private abbrev base := (Δ[0] : SSet.{0})

private def inclusion : discreteKan (Fin 0) ⟶ discreteKan (Fin 1) :=
  discreteKanFunctor.map (TypeCat.ofHom Fin.elim0)

private noncomputable def spaceEdge :
    Edge (spaces.ofKan (discreteKan (Fin 0))) (spaces.ofKan (discreteKan (Fin 1))) :=
  Edge.mk (ordinaryChainSimplex (ComposableArrows.mk₁ inclusion))
    (spaces.vertexEquiv.injective rfl) (spaces.vertexEquiv.injective rfl)

private noncomputable def diagram : shape ⟶ presheaves base :=
  yonedaEquiv.symm spaceEdge.edge ≫ presheaves.pointIso.inv

private theorem diagram_nonconstant :
    yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ diagram) ≠
      yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ diagram) := by
  have h : diagram ≫ presheaves.pointIso.hom = yonedaEquiv.symm spaceEdge.edge := by
    rw [diagram, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  intro he
  have hVertices := congrArg (presheaves.pointIso.hom.app (op ⦋0⦌)) he
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc, h,
    stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    Edge.src_eq, Edge.tgt_eq] at hVertices
  have hSpaces := congrArg spaces.vertexEquiv hVertices
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hSpaces
  have hFin : Fin 0 = Fin 1 := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hSpaces
  exact Fin.elim0 (cast hFin.symm 0)

/-- The diagram from the empty presheaf to the point has both a limit and a
colimit, and both cone restrictions recover the original diagram. -/
example :
    (∃ c : simplicialLeftCone shape ⟶ presheaves base,
      simplicialLeftConeDiagram.app shape ≫ c = diagram ∧ IsLimitDiagram c) ∧
    (∃ c : simplicialRightCone shape ⟶ presheaves base,
      simplicialRightConeDiagram.app shape ≫ c = diagram ∧ IsColimitDiagram c) ∧
    yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ diagram) ≠
      yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ diagram) := by
  let : FunctorToTypes.Small.{0} shape :=
    fun _ ↦ Small.mk' stdSimplex.objEquiv
  obtain ⟨hLimit, hColimit⟩ := exists_limitAndColimitDiagrams_presheaves diagram
  exact ⟨hLimit, hColimit, diagram_nonconstant⟩
