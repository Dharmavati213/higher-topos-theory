module

import HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
Over the interval, take the mapping simplex whose final fiber is the walking
isomorphism. The marked lift of the actual projection is a Cartesian
equivalence and has exactly that projection as its underlying map.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev interval : SSet.{0} := Δ[1]
private abbrev collapse : (coherentIso : SSet.{0}) ⟶ point := stdSimplex.isTerminalObj₀.from _

private def reverseIndex : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

private abbrev diagram : (Fin 2)ᵒᵖ ⥤ SSet.{0} := reverseIndex ⋙ ComposableArrows.mk₁ collapse

private abbrev projection : cartesianMappingSimplex diagram ⟶ interval :=
  cartesianMappingSimplexProjection diagram

private theorem overBase : projection ≫ 𝟙 interval = cartesianMappingSimplexProjection diagram :=
  Category.comp_id _

private theorem quasiEquivalence : IsCartesianMappingSimplexQuasiEquivalence diagram (𝟙 interval) projection := by
  refine ⟨cartesianFibrations.id_mem _, overBase, ?_, ?_⟩
  · intro e _
    exact HigherToposTheory.isCartesianEdge_of_isIso (𝟙 interval) (e ≫ projection)
  · intro i
    let f := cartesianMappingSimplexFiberComparison diagram (𝟙 interval) projection overBase i
    let v : point ⟶ interval := cartesianMappingSimplexVertexMap i
    let _ : IsIso (pullback.snd (𝟙 interval) v) :=
      (IsPullback.of_hasPullback (𝟙 interval) v).isIso_snd_of_isIso
    have hf : f ≫ pullback.snd (𝟙 interval) v = stdSimplex.isTerminalObj₀.from (diagram.obj (op i)) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    apply categoricalEquivalences.of_postcomp f (pullback.snd (𝟙 interval) v)
      (categoricalEquivalences.of_isIso _)
    rw [hf]
    fin_cases i
    · change categoricalEquivalences (stdSimplex.isTerminalObj₀.from point)
      rw [show stdSimplex.isTerminalObj₀.from point = 𝟙 point from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact categoricalEquivalences.id_mem _
    · change categoricalEquivalences collapse
      let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{0})
      have hc : collapse = terminal.from coherentIso ≫ e.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hc]
      exact categoricalEquivalences.comp_mem _ _
        (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
        (categoricalEquivalences.of_isIso _)

example :
    (markedCartesianMappingSimplexComparison quasiEquivalence).left.hom = projection ∧
      MarkedSSet.IsCartesianEquivalence (markedCartesianMappingSimplexComparison quasiEquivalence) :=
  ⟨markedCartesianMappingSimplexComparison_left_hom quasiEquivalence,
    isCartesianEquivalence_markedCartesianMappingSimplexComparison quasiEquivalence⟩

example {Z : SSet.{0}} (r : Z ⟶ interval) (hr : IsCartesianFibration r) :
    SimplicialMap.IsCategoricalEquivalence
      (MarkedSSet.flatMapOverPrecomp (markedCartesianMappingSimplexComparison quasiEquivalence)
        (MarkedSSetOver.mk (MarkedSSet.natural r hr) r)) :=
  isCartesianEquivalence_markedCartesianMappingSimplexComparison quasiEquivalence r hr

end
