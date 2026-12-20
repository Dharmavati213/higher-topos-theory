module

import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace FiberwiseKanExtensionExamples

noncomputable section

universe u

private abbrev Base := (Λ[2, 1] : SSet.{u})
private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev Target := Base.{u} ⊗ Interval.{u}
private abbrev p : Base.{u} ⟶ Base.{u} := 𝟙 _
private abbrev q : Target.{u} ⟶ Base.{u} := fst _ _
private abbrev δ : Base.{u} ⟶ Target.{u} := SSet.ι₀

private theorem w : δ.{u} ≫ q = p := SSet.ι₀_fst _

private theorem hp : IsCocartesianFibration p.{u} :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)

private theorem hProduct :
    IsPullback (snd Base.{u} Interval.{u}) q (terminal.from Interval.{u}) (terminal.from Base.{u}) :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct Base Interval)
    terminalIsTerminal).flip

private theorem hq : IsCocartesianFibration q.{u} := by
  open LeanFormalizations.Quasicategories in
  exact (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback hProduct (cocartesianFibrations_of_isTerminal _
      terminalIsTerminal))

private theorem hδ (e : Interval.{u} ⟶ Base.{u}) :
    IsCocartesianEdge q (e ≫ δ) := by
  open LeanFormalizations.Quasicategories in
  apply (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback hProduct
  rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : Interval.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (terminal.from Interval.{u}) :=
    (quasicategory_iff_innerFibration _).1 inferInstance
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _

/-- The inclusion at time zero over the inner horn gives a nonidentity map over a base
that need not have the missing composite edge. The test retains the specified
target of the restricted original transformation. -/
example {C : SSet.{u}} [C.Quasicategory] {f : Base.{u} ⟶ C}
    (α : LeftExtension δ f) (s : Base.{u} _⦋0⦌) :
    (FiberwiseKanMap.restrictExtension w s α).target = FiberwiseKanMap.fiberIn q s ≫ α.target ∧
      (α.IsLeftKan ↔ ∀ t, (FiberwiseKanMap.restrictExtension w t α).IsLeftKan) :=
  ⟨FiberwiseKanMap.restrictExtension_target w s α,
   LeftExtension.isLeftKan_iff_strictFibers w hp hq (fun e _ ↦ hδ e) α⟩

end
end FiberwiseKanExtensionExamples
