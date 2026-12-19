module

import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! Forgetting a Boolean label identifies different homotopy classes at a later Kan stage. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.FiniteKanHomotopyClasses

noncomputable section

private abbrev labels := (SimplicialObject.const (Type 0)).obj Bool
private abbrev point := (SimplicialObject.const (Type 0)).obj PUnit

private def forgetLabels : labels ⟶ point := SSet.const PUnit.unit

private def stages : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ forgetLabels

private def lastStage : Cocone stages := coconeOfDiagramTerminal (Fin.isTerminalLast 1) stages

private theorem lastStage_ι_zero : lastStage.ι.app (0 : Fin 2) = forgetLabels := by
  change stages.map ((Fin.isTerminalLast 1).from (0 : Fin 2)) = _
  rw [show (Fin.isTerminalLast 1).from (0 : Fin 2) = homOfLE (by decide : (0 : Fin 2) ≤ 1)
    from Subsingleton.elim _ _]
  rfl

private def label (b : Bool) : (Δ[1] : SSet.{0}) ⟶ labels := SSet.const b

private theorem distinctClasses :
    simplicialMapClass (label false) ≠ simplicialMapClass (label true) := by
  let hT : IsTerminal point := Functor.isTerminalConst _ Types.isTerminalPUnit
  let : SSet.KanComplex labels :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal forgetLabels hT).2
      (SSet.fibration_of_const _)
  intro h
  obtain ⟨H⟩ := (simplicialMapClass_eq_iff_homotopy _ _).1 h
  let e : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have hconst := stdSimplex.hom_to_const_eq (e ≫ H.h)
  have endpoint₀ : stdSimplex.δ (1 : Fin 2) ≫ e =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_fst, ι₀_fst,
        Category.comp_id, SSet.comp_const]
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_snd, ι₀_snd,
        Category.comp_id, SSet.comp_const, stdSimplex.δ_one_eq_const]
  have endpoint₁ : stdSimplex.δ (0 : Fin 2) ≫ e =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_fst, ι₁_fst,
        Category.comp_id, SSet.comp_const]
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_snd, ι₁_snd,
        Category.comp_id, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  have hsame : stdSimplex.δ (1 : Fin 2) ≫ e ≫ H.h =
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ H.h := by
    rw [hconst, SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, ← Category.assoc, endpoint₀, endpoint₁,
    Category.assoc, Category.assoc, H.h₀, H.h₁] at hsame
  have hb := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ labels ↦ SSet.yonedaEquiv f) hsame
  exact Bool.false_ne_true hb

-- The canonical comparison sends both distinct stage-zero classes to one class.
example :
    let K : SSet.{0} := Δ[1]
    let t := colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages
    let comparison := IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (stages ⋙ simplicialMapClasses K))
      (isColimit_finiteSimplicialMapClasses K (c := lastStage) t)
    simplicialMapClass (label false) ≠ simplicialMapClass (label true) ∧
      comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses K) 0
        (simplicialMapClass (label false))) =
      comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses K) 0
        (simplicialMapClass (label true))) := by
  dsimp only
  refine ⟨distinctClasses, ?_⟩
  have leg := finiteSimplicialMapClasses_colimitIso_ι (Δ[1] : SSet.{0})
    (c := lastStage) (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages) (0 : Fin 2)
  let comparison := IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (stages ⋙ simplicialMapClasses Δ[1]))
    (isColimit_finiteSimplicialMapClasses Δ[1] (c := lastStage)
      (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages))
  have legAt (a : (simplicialMapClasses (Δ[1] : SSet.{0})).obj labels) :
      comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses Δ[1]) 0 a) =
        (simplicialMapClasses Δ[1]).map forgetLabels a := by
    rw [← lastStage_ι_zero]
    exact ConcreteCategory.congr_hom leg a
  change comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses Δ[1]) 0 (simplicialMapClass (label false))) =
    comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses Δ[1]) 0 (simplicialMapClass (label true)))
  have hlabels : (simplicialMapClasses Δ[1]).map forgetLabels
      (simplicialMapClass (label false)) = (simplicialMapClasses Δ[1]).map forgetLabels
      (simplicialMapClass (label true)) := by
    rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class]
    rfl
  exact (legAt (simplicialMapClass (label false))).trans
    (hlabels.trans (legAt (simplicialMapClass (label true))).symm)

end

end HigherToposTheory.Examples.FiniteKanHomotopyClasses
