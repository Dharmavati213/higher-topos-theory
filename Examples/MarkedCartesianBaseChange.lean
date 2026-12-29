module

import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory Limits CartesianMonoidalCategory SSet
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.MarkedSSet

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private noncomputable def toPoint : interval ⟶ point := stdSimplex.isTerminalObj₀.from _

private theorem square :
    IsPullback (fst interval interval) (snd interval interval) toPoint toPoint :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal
    (tensorProductIsBinaryProduct interval interval) stdSimplex.isTerminalObj₀

private theorem cartesian : IsCartesianFibration toPoint := by
  have : interval.Quasicategory := quasicategory_stdSimplex 1
  exact isCartesianFibration_toPoint interval

private noncomputable abbrev total :=
  natural (snd interval interval) (isCartesianFibration_of_isPullback square cartesian)

-- Both edges run along the nondegenerate edge of the base. The marking
-- distinguishes the constant and nondegenerate first projections.
example (x : interval _⦋0⦌) :
    (naturalBaseChangeMap square cartesian).hom = fst interval interval ∧
    lift (SSet.const x : interval ⟶ interval) (𝟙 interval) ∈ total.marked ∧
    ∃ e : interval ⟶ interval, (¬ ∃ y : interval _⦋0⦌, SSet.const y = e) ∧
      lift e (𝟙 interval) ∉ total.marked := by
  have h := isPullback_naturalHom_of_isPullback square cartesian
  have marked_iff (e : interval ⟶ interval) :
      lift e (𝟙 interval) ∈ total.marked ↔ e ∈ (natural toPoint cartesian).marked := by
    have he : lift e (𝟙 interval) ≫ (naturalBaseChangeMap square cartesian).hom = e :=
      (congrArg (lift e (𝟙 interval) ≫ ·) (naturalBaseChangeMap_hom square cartesian)).trans
        (lift_fst _ _)
    exact (mem_marked_iff_of_isPullback h (lift e (𝟙 interval))).trans
      ⟨fun hm ↦ he ▸ hm.1, fun hm ↦ ⟨he.symm ▸ hm, trivial⟩⟩
  refine ⟨naturalBaseChangeMap_hom _ _, (marked_iff _).2 ((natural toPoint cartesian).const_mem x), ?_⟩
  have he : ∃ e : interval ⟶ interval, e ∉ (natural toPoint cartesian).marked := by
    by_contra! hall
    obtain ⟨hId, _, hne⟩ := natural_marked_ne.{0}
    apply hne
    exact Set.ext fun e ↦ ⟨fun _ ↦ hall e, fun _ ↦
      (mem_natural_marked_iff hId e).2 (isCartesianEdge_of_isIso (𝟙 interval) e)⟩
  obtain ⟨e, he⟩ := he
  refine ⟨e, ?_, fun hm ↦ he ((marked_iff _).1 hm)⟩
  rintro ⟨y, rfl⟩
  exact he ((natural toPoint cartesian).const_mem y)

end HigherToposTheory.MarkedSSet
