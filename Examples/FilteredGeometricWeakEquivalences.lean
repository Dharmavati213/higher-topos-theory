module

import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

namespace FilteredGeometricWeakEquivalencesExamples

private abbrev innerHorn := horn.{0} 2 (1 : Fin 3)

private def collapse : (Δ[1] : SSet.{0}) ⟶ innerHorn :=
  SSet.const ⟨stdSimplex.obj₀Equiv.symm 0, by simp [innerHorn]⟩

private def source : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ collapse

private def target : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (collapse ≫ innerHorn.ι)

private def comparison : source ⟶ target :=
  ComposableArrows.homMk₁ (𝟙 _) innerHorn.ι (Category.id_comp _).symm

private theorem collapse_not_mono : ¬ Mono collapse := by
  intro h
  have hδ : stdSimplex.δ.{0} (0 : Fin 2) = stdSimplex.δ.{0} 1 :=
    (cancel_mono collapse).1 (by simp [collapse, SSet.comp_const])
  have hv := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) hδ
  have h10 : (1 : Fin 2) = 0 := by
    simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, yonedaEquiv_const,
      Equiv.apply_symm_apply] using hv
  exact (by decide : (1 : Fin 2) ≠ 0) h10

private theorem horn_not_iso : ¬ IsIso innerHorn.ι := by
  intro h
  have hSurj := (isIso_iff_bijective (innerHorn.ι.app (op ⦋2⦌))).1 inferInstance
  obtain ⟨s, hs⟩ := hSurj.surjective (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hm := s.property
  rw [show s.val = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) from hs] at hm
  exact objEquiv_symm_notMem_horn_of_isIso 1 (𝟙 ⦋2⦌) hm

-- The interval collapses to a horn vertex along the first diagram's transition.
-- At the final stage the comparison is the inner horn inclusion into the triangle.
example :
    ¬ Mono (source.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ∧
    ¬ IsIso (comparison.app 1) ∧
    simplicialGeometricWeakEquivalences (colimMap comparison) ∧
    ∀ j, colimit.ι source j ≫ colimMap comparison = comparison.app j ≫ colimit.ι target j := by
  refine ⟨collapse_not_mono, horn_not_iso, ?_, ι_colimMap comparison⟩
  apply simplicialGeometricWeakEquivalences_colimMap_of_filtered
  intro j
  fin_cases j
  · apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    change IsIso (toKanHomotopyCategory.map (𝟙 (Δ[1] : SSet.{0})))
    infer_instance
  · exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions.horn_ι (n := 2) 1)

end FilteredGeometricWeakEquivalencesExamples
