module

import HigherToposTheory.Chapter3.CartesianMappingSimplexFunctoriality
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CartesianMappingSimplexFunctorialityExamples

private def reversedWalkingArrow : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map {_ _} f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

private abbrev point := (Δ[0] : SSet.{0})
private abbrev intervalCollapse := stdSimplex.isTerminalObj₀.from coherentIso.{0}
private abbrev sourceDiagram := ComposableArrows.mk₁ (𝟙 point)
private abbrev targetDiagram := ComposableArrows.mk₁ intervalCollapse

private abbrev inclusion :
    reversedWalkingArrow ⋙ sourceDiagram ⟶ reversedWalkingArrow ⋙ targetDiagram :=
  Functor.whiskerLeft reversedWalkingArrow
    (ComposableArrows.homMk₁ coherentIso.sourceInclusion (𝟙 point)
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The final point is replaced by the walking isomorphism. An edge over the
entire base interval maps to the degenerate edge at its chosen source vertex. -/
example (x : point _⦋1⦌) :
    (cartesianMappingSimplexDiagramMap inclusion).app (op ⦋1⦌)
        ⟨𝟙 ⦋1⦌, x⟩ =
      ⟨𝟙 ⦋1⦌, coherentIso.sourceInclusion.app (op ⦋1⦌) x⟩ := rfl

/-- The image of the marked edge still projects to the whole base arrow. -/
example :
    let v := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    let x : (cartesianMappingSimplex (reversedWalkingArrow ⋙ sourceDiagram)) _⦋1⦌ :=
      ⟨𝟙 ⦋1⦌, point.σ 0 v⟩
    let e := SSet.yonedaEquiv.symm x
    e ≫ cartesianMappingSimplexDiagramMap inclusion ∈
        cartesianMappingSimplexMarkedEdges (reversedWalkingArrow ⋙ targetDiagram) ∧
      e ≫ cartesianMappingSimplexDiagramMap inclusion ≫
        cartesianMappingSimplexProjection _ = 𝟙 _ := by
  intro v x e
  refine ⟨(markedCartesianMappingSimplexDiagramMap inclusion).map_mem ?_, ?_⟩
  · exact (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm _ _ _).2
      (point.σ_mem_degenerate 0 v)
  · rw [cartesianMappingSimplexDiagramMap_projection]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv e = x from
      SSet.yonedaEquiv.apply_symm_apply _, ← SSet.stdSimplex.map_id, SSet.yonedaEquiv_map]
    rfl

/-- The diagram map is a categorical equivalence despite the nontrivial
replacement of the last simplicial set. -/
example : categoricalEquivalences (cartesianMappingSimplexDiagramMap inclusion) := by
  apply categoricalEquivalences_cartesianMappingSimplexDiagramMap
  intro i
  obtain ⟨j⟩ := i
  fin_cases j
  · exact categoricalEquivalences.of_isIso (𝟙 point)
  · exact coherentIso.categoricalEquivalence_sourceInclusion

end CartesianMappingSimplexFunctorialityExamples
