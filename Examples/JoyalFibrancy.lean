import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter2.InitialFinalObjects

open CategoryTheory CategoryTheory.Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace JoyalFibrancyExamples

private theorem sourceEquivalence :
    SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{u} :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    coherentIso.categoricalEquivalence_sourceInclusion

-- The source inclusion of the walking isomorphism tests Joyal fibrancy
-- even though it is outside the inner anodyne class.
example : HasLiftingProperty coherentIso.sourceInclusion.{0}
    (terminal.from (nerve (Fin 2))) ∧
    ¬ innerAnodyneExtensions coherentIso.sourceInclusion.{0} := by
  let : Mono coherentIso.sourceInclusion.{0} := stdSimplex.isTerminalObj₀.mono_from _
  exact ⟨(quasicategory_iff_lifts_mono_categoricalEquivalence _).1 inferInstance _
    sourceEquivalence, coherentIso.not_innerAnodyne_sourceInclusion⟩

example : ∃ r : coherentIso.{u} ⟶ (Δ[0] : SSet.{u}),
    coherentIso.sourceInclusion ≫ r = 𝟙 _ := by
  let : Mono coherentIso.sourceInclusion.{u} := stdSimplex.isTerminalObj₀.mono_from _
  exact sourceEquivalence.exists_retraction

-- The terminal map of the inner horn fails the Book lifting criterion.
example : ¬ (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], SimplicialMap.IsCategoricalEquivalence i →
    HasLiftingProperty i (terminal.from (Λ[2, 1] : SSet.{u}))) :=
  fun h ↦ not_quasicategory_horn_two_one ((quasicategory_iff_lifts_mono_categoricalEquivalence _).2 h)

end JoyalFibrancyExamples
