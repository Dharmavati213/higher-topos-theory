module

import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-! Neither invariance test needs the inner horn used as a source to be
a quasicategory. For restriction, the horn inclusion is itself a
categorical equivalence. -/

open CategoryTheory HigherToposTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

private abbrev K := (Λ[2, 1] : SSet.{0})

example : ¬ K.Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence ((ihom K).map coherentIso.sourceInclusion.{0}) ∧
    SimplicialMap.IsCategoricalEquivalence ((pre (horn.{0} 2 1).ι).app (nerve (Fin 2))) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hPoint : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} :=
    .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion
  have hHorn : SimplicialMap.IsCategoricalEquivalence (horn.{0} 2 1).ι :=
    .of_categoricalEquivalences _
      ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence)
  exact ⟨not_quasicategory_horn_two_one, hPoint.functorSimplicialSet_postcomp K,
    hHorn.functorSimplicialSet_precomp (nerve (Fin 2))⟩
