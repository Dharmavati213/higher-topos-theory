module

import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import LeanFormalizations.Quasicategories.KanReplacement

/-! The distinct endpoints of the Kan replacement of the interval lie in the same
mapping component out of the point. -/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.SimplicialTensorCotensor
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalClosed SSet.modelCategoryQuillen

namespace HigherToposTheoryExamples.SimplicialModelMappingComponents

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev point : SSet.{0} := Δ[0]
private abbrev interval : SSet.{0} := Δ[1]
private abbrev target : SSet.{0} := kanReplacement.obj interval
private abbrev replacement : interval ⟶ target := kanReplacementUnit.app interval
private abbrev Q := (weakEquivalences SSet.{0}).Q

private def endpoint (i : Fin 2) : point ⟶ target := stdSimplex.δ i ≫ replacement

private theorem endpoint_ne : endpoint 1 ≠ endpoint 0 := by
  have : Mono replacement :=
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences replacement).1
      (anodyneExtensions_kanReplacementUnit interval)).1
  intro h
  have hh : stdSimplex.δ (1 : Fin 2) = stdSimplex.δ (0 : Fin 2) :=
    (cancel_mono replacement).1 h
  have h₀ := congrArg (stdSimplex.obj₀Equiv ∘ SSet.yonedaEquiv) hh
  simp only [Function.comp_apply, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h₀
  exact (by decide : (0 : Fin 2) ≠ 1) h₀

private theorem endpoint_map_eq : Q.map (endpoint 1) = Q.map (endpoint 0) := by
  let p := stdSimplex.isTerminalObj₀.from interval
  have hp : weakEquivalences SSet.{0} p := simplicialGeometricWeakEquivalences_stdSimplex p
  have : IsIso (Q.map p) := Localization.inverts Q _ _ hp
  have h : Q.map (stdSimplex.δ (1 : Fin 2)) = Q.map (stdSimplex.δ (0 : Fin 2)) := by
    apply (cancel_mono (Q.map p)).1
    rw [← Q.map_comp, ← Q.map_comp]
    congr 1
  simp only [endpoint, Q.map_comp, h]

private instance : IsCofibrant point := by
  rw [isCofibrant_iff, cofibration_iff, modelCategoryQuillen.cofibrations_eq]
  infer_instance

private instance : IsFibrant target := kanComplex_kanReplacement interval

-- For the actual self-enriched model with the supplied tensor data, the two
-- localized endpoint maps give a moving edge with different original vertices.
example (T : SimplicialTensorCotensor (C := SSet.{0})) (hT : T.IsModelCompatible) :
    let x := (T.mappingVertexEquiv point target).symm (endpoint 1)
    let y := (T.mappingVertexEquiv point target).symm (endpoint 0)
    KanComplex ((ihom point).obj target) ∧
      x ≠ y ∧ Nonempty (SSet.Edge x y) ∧
      T.mappingComponentsEquivHom hT point target Q (π₀.mk x) = Q.map (endpoint 1) ∧
      T.mappingComponentsEquivHom hT point target Q (π₀.mk y) = Q.map (endpoint 0) := by
  dsimp only
  refine ⟨T.mappingKanComplex hT _ _, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ endpoint_ne ((T.mappingVertexEquiv point target).symm.injective h)
  · apply T.mappingEdge_of_map_eq hT point target Q
    simpa only [Equiv.apply_symm_apply] using endpoint_map_eq
  · rw [T.mappingComponentsEquivHom_mk, Equiv.apply_symm_apply]
  · rw [T.mappingComponentsEquivHom_mk, Equiv.apply_symm_apply]

end

end HigherToposTheoryExamples.SimplicialModelMappingComponents
