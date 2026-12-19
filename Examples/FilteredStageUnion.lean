import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.FilteredStageUnion
import LeanFormalizations.Quasicategories.PosetNerveSubsets

/-! A proper vertex subcomplex of the nerve of `0 < 1`, followed by the whole nerve. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (nerveSubsetInclusion nerveSubsetInclusion_app_obj)
open scoped Simplicial

namespace FilteredStageUnionTests

private abbrev C : SSet.{0} := nerve (Fin 2)
private abbrev lowerVertices : Set (Fin 2) := Set.Iic 0

private def stages (i : Bool) : C.Subcomplex :=
  match i with
  | false => Subcomplex.range (nerveSubsetInclusion lowerVertices)
  | true => ⊤

private theorem monotoneStages : Monotone stages := by
  intro i j hij
  cases i <;> cases j
  · exact le_rfl
  · exact le_top
  · exact ((by decide : ¬ true ≤ false) hij).elim
  · exact le_rfl

private theorem unionStages : (⨆ i, stages i) = ⊤ :=
  top_unique (le_iSup stages true)

example : stages false < stages true := by
  refine lt_of_le_of_ne le_top ?_
  intro h
  let v : C _⦋0⦌ := nerveEquiv.symm (1 : Fin 2)
  have hv : v ∈ (stages false).obj (op ⦋0⦌) := by
    rw [h]
    exact Set.mem_univ v
  obtain ⟨x, hx⟩ := hv
  have he := congrArg (fun z : C _⦋0⦌ ↦ z.obj 0) hx
  rw [nerveSubsetInclusion_app_obj] at he
  change (x.obj 0).val = 1 at he
  have hlower : (x.obj 0).val ≤ 0 := (x.obj 0).property
  rw [he] at hlower
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hlower

example : (subcomplexUnionDiagram monotoneStages).map
    (homOfLE (show false ≤ true by decide)) = Subcomplex.homOfLE (show stages false ≤ stages true
      from le_top) := rfl

example (i : Bool) : (subcomplexUnionCocone monotoneStages).ι.app i = (stages i).ι := rfl

private theorem hasFinal_of_iso_nerve {P : Type} [PartialOrder P] {X : SSet.{0}}
    (e : X ≅ nerve P) {p : P} (hp : IsTerminal p) :
    X.Quasicategory ∧ ∃ y : X _⦋0⦌, SimplicialMap.IsHFinal y := by
  let _ : SSet.InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  have hFinal := (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal' p).2 ⟨hp⟩
  exact ⟨quasicategory_of_innerFibration e.hom, _,
    (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) (nerveEquiv.symm p)).2 hFinal⟩

private theorem finalStages (i : Bool) : (stages i : SSet.{0}).Quasicategory ∧
    ∃ y : (stages i : SSet.{0}) _⦋0⦌, SimplicialMap.IsHFinal y := by
  cases i
  · let _ : OrderTop (↥lowerVertices) :=
      { top := ⟨0, by simp [lowerVertices]⟩, le_top := fun x ↦ x.property }
    exact hasFinal_of_iso_nerve (asIso (Subcomplex.toRange
      (nerveSubsetInclusion lowerVertices))).symm (Preorder.isTerminalTop _)
  · exact hasFinal_of_iso_nerve (Subcomplex.topIso C) (Preorder.isTerminalTop _)

private theorem filteredIndex : IsKappaFiltered (nerve Bool) Cardinal.aleph0.{1} :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun _ _ ↦ ⟨true, fun b _ ↦ by
    cases b <;> decide⟩

example : Nonempty (IsColimit (subcomplexUnionCocone monotoneStages)) ∧
    IsKappaFiltered (nerve Bool) Cardinal.aleph0.{1} ∧
    (∀ i, IsKappaFiltered ((subcomplexUnionDiagram monotoneStages).obj i) Cardinal.aleph0.{1}) ∧
    SimplicialMap.IsCategoricalEquivalence
      (𝟙 C : C ⟶ (subcomplexUnionCocone monotoneStages).pt) :=
  filteredStageUnion_presentation monotoneStages unionStages filteredIndex finalStages
    (𝟙 C) (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

end FilteredStageUnionTests
