module

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.RelativeInitialityComparison

/-!
Relative initiality transfers from the identity fibration to a specified
vertex in the coherent interval over a nonterminal base.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeInitialityComparisonExamples

noncomputable section

private abbrev Base : SSet.{2} := Δ[1]
private abbrev collapse : SSet.coherentIso.{2} ⟶ ⊤_ SSet.{2} := terminal.from _
private abbrev baseMap : Base ⟶ ⊤_ SSet.{2} := terminal.from _
private abbrev Total := pullback collapse baseMap
private abbrev projection : Total ⟶ Base := pullback.snd collapse baseMap

private theorem relativeInitial_identity (x : Base _⦋0⦌) :
    IsRelativeInitial (𝟙 Base) x := by
  let : InnerFibration (𝟙 Base) := ⟨innerFibrations.id_mem _⟩
  rw [isRelativeInitial_iff_isHInitial_pullback_undercategory]
  let π := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{2}) ⟶ Base)
  have hπ := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.snd (𝟙 Base) π)
  apply (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hπ _).1
  have h := relativeInitialTargetVertex_snd (𝟙 Base) x
  change (pullback.snd (𝟙 Base) π).app (op ⦋0⦌) (relativeInitialTargetVertex (𝟙 Base) x) =
    simplicialUndercategoryIdVertex x at h
  rw [h]
  let : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{2}) ⟶ Base)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  exact (SimplicialMap.isHInitial_iff_isInitial _).2 (isInitial_simplicialUndercategoryIdVertex _)

private theorem projection_lifts : (MorphismProperty.monomorphisms SSet.{2}).rlp projection :=
  (MorphismProperty.monomorphisms SSet.{2}).rlp.pullback_snd collapse baseMap
    SSet.coherentIso.rlp_terminal_from

/-- The chosen vertex in the coherent interval lies over the top vertex
of the nonterminal base. -/
example :
    ∃ x : Total _⦋0⦌, projection.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 1 ∧
      IsRelativeInitial projection x := by
  let : InnerFibration projection := ⟨by
    rintro _ _ _ ⟨_, _, _⟩
    exact projection_lifts _ (MorphismProperty.monomorphisms.infer_property _)⟩
  let : InnerFibration (𝟙 Base) := ⟨innerFibrations.id_mem _⟩
  let : Total.Quasicategory := quasicategory_of_innerFibration projection
  let top : Base _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let a : (Δ[0] : SSet.{2}) ⟶ Total :=
    pullback.lift coherentIso.sourceInclusion (const top) (terminalIsTerminal.hom_ext _ _)
  let x := SSet.yonedaEquiv a
  have hx : projection.app (op ⦋0⦌) x = top := by
    change projection.app (op ⦋0⦌) (SSet.yonedaEquiv a) = top
    rw [← SSet.yonedaEquiv_comp, show a ≫ projection = const top from pullback.lift_snd _ _ _,
      SSet.yonedaEquiv_const]
  refine ⟨x, hx, ?_⟩
  refine (isRelativeInitial_iff_of_categoricalEquivalences
    (p := projection) (p' := 𝟙 Base) (f := projection) (g := 𝟙 Base)
    rfl (categoricalEquivalence_of_rlp_monomorphisms projection_lifts)
    (categoricalEquivalences.of_isIso _) x).2 ?_
  exact relativeInitial_identity _

end

end RelativeInitialityComparisonExamples
