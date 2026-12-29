module

import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]
private abbrev diagram : (Fin 2)ᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj coherentIso
private abbrev q : cartesianMappingSimplex diagram ⟶ interval := cartesianMappingSimplexProjection diagram

private theorem quasi : IsCartesianMappingSimplexQuasiEquivalence diagram (𝟙 interval) q := by
  refine ⟨cartesianFibrations.id_mem _, Category.comp_id _, ?_, ?_⟩
  · intro e _
    exact HigherToposTheory.isCartesianEdge_of_isIso _ _
  · intro i
    let v : (Δ[0] : SSet.{0}) ⟶ interval := cartesianMappingSimplexVertexMap i
    let f := cartesianMappingSimplexFiberComparison diagram (𝟙 interval) q (Category.comp_id _) i
    let _ : IsIso (pullback.snd (𝟙 interval) v) := (IsPullback.of_hasPullback (𝟙 interval) v).isIso_snd_of_isIso
    let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{0})
    have hf : f ≫ pullback.snd (𝟙 interval) v = terminal.from coherentIso ≫ e.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    apply categoricalEquivalences.of_postcomp f (pullback.snd (𝟙 interval) v)
      (categoricalEquivalences.of_isIso _)
    rw [hf]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
      (categoricalEquivalences.of_isIso _)

/-- A positive-dimensional Cartesian fibration admits a printed approximation. -/
example : ∃ (D : (Fin 2)ᵒᵖ ⥤ SSet.{0}) (f : cartesianMappingSimplex D ⟶ interval),
    IsCartesianMappingSimplexQuasiEquivalence D (𝟙 interval) f :=
  exists_cartesianMappingSimplexQuasiEquivalence
    ((isCartesianFibration_iff_shared _).2 (cartesianFibrations.id_mem interval))

/-- Change base of the actual constant walking-isomorphism comparison along
the first projection from a product of intervals. -/
example : categoricalEquivalences
    (baseChangeMap quasi.overBase (fst interval interval)) :=
  quasi.categoricalEquivalences_baseChangeMap (fst interval interval)

end
