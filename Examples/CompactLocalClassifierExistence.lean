module

public import HigherToposTheory.Chapter6.CompactLocalClassifierExistence
public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples: HTT 6.1.3.7 (2) ⇔ (3), 6.1.6.7 and 6.1.6.8 without hypotheses

Examples for `HigherToposTheory.Chapter6.ArrowClassLocalityLimits` and
`HigherToposTheory.Chapter6.CompactLocalClassifierExistence` in `spaces.{0}`, which is
presentable with universal small colimits.

* The classifying presheaves of two different local classes, all morphisms and the equivalences,
  preserve small limits, by HTT Lemma 6.1.3.7 (2) ⇔ (3).
* Above `ℵ₀` there is an uncountable regular rank `τ` at which HTT Lemma 6.1.6.6 holds and the
  class of all relatively `τ`-compact morphisms is local and has a classifying object.
* The relatively `τ`-compact equivalences have a classifying object at every uncountable regular
  `τ ≥ σ` sharply larger than an accessibility rank.
* HTT Theorem 6.1.6.8: the classifiers of `spaces.{0}` at the sharp ranks exist, and they give back
  that `spaces.{0}` is an ∞-topos.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.LocalMorphismClasses (equivalenceArrows isLocalMorphismClass_univ_spaces)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactLocalClassifierExistence

noncomputable section

private theorem presentable_spaces : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
  isPresentableQuasicategory_spaces.{0}

private theorem universal_spaces : HasSmallUniversalColimits.{1, 0} spaces.{0} :=
  fun K _ ↦ @spaces_hasSmallUniversalColimits_original.{0} K _

private theorem local_equivalences :
    LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) :=
  LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows spaces.{0}

/-- In `spaces.{0}`, the classifying presheaves of the class of all morphisms and of the class of
equivalences preserve small limits. -/
theorem spaces_arrowClassPresheaf_preservesSmallLimits :
    PreservesSmallLimits.{0, 2}
        (arrowClassPresheaf (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) ∧
      PreservesSmallLimits.{0, 2} (arrowClassPresheaf (equivalenceArrows spaces.{0})) :=
  ⟨(arrowClassLocalityPreservesLimits presentable_spaces.2 universal_spaces
      isLocalMorphismClass_univ_spaces.{0}.1).1 isLocalMorphismClass_univ_spaces.{0},
    (arrowClassLocalityPreservesLimits presentable_spaces.2 universal_spaces
      local_equivalences.1).1 local_equivalences⟩

/-- In `spaces.{0}`, above `ℵ₀` there is an uncountable regular rank `τ` at which HTT Lemma
6.1.6.6 holds and the relatively `τ`-compact morphisms form a local class with a classifying
object. -/
theorem spaces_relativelyCompact_local_and_classified :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧
      RelativeCompactCartesianPushoutHypothesis spaces.{0} τ ∧
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) ∧
      ∃ y : spaces.{0} _⦋0⦌,
        IsClassifyingObject (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) y := by
  obtain ⟨κ, τ, -, hτ, -, hκτ, hτ₀, hAcc, -, hPull, hLoc, -, hCl⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_presentable
      presentable_spaces universal_spaces isLocalMorphismClass_univ_spaces.{0} Cardinal.aleph0
  exact ⟨τ, hτ, hτ₀,
    relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible presentable_spaces
      universal_spaces hAcc hτ hκτ hPull, hLoc, hCl⟩

/-- In `spaces.{0}`, the relatively `τ`-compact equivalences form a local class with a
classifying object at every uncountable regular `τ ≥ σ` sharply larger than an accessibility
rank `κ`. -/
theorem spaces_equivalenceArrows_classified_at_sharp_ranks :
    ∃ κ σ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
      HasSharpCardinalBound κ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
          (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) ∧
        ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject
          (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) y := by
  obtain ⟨κ, σ, -, -, hT⟩ :=
    exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_presentable
      presentable_spaces universal_spaces local_equivalences
  exact ⟨κ, σ, fun hτ hτ₀ hστ hSh ↦
    ⟨(hT hτ hτ₀ hστ hSh).2.2.2.1, (hT hτ hτ₀ hστ hSh).2.2.2.2.2⟩⟩

/-- HTT Theorem 6.1.6.8 for `spaces.{0}`: it has classifying objects for the relatively
`τ`-compact morphisms at all sufficiently large sharp ranks, and these give back that it is an
∞-topos. -/
theorem spaces_sharpRelativelyCompactClassifiers :
    (∃ κ σ : Cardinal.{0}, IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ ∧
      ∀ τ : Cardinal.{0}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows spaces.{0} τ) y) ∧
      IsInfinityTopos.{0, 1} spaces.{0} := by
  have h := isInfinityTopos_spaces.exists_sharpRelativelyCompactClassifiers_of_presentable
  exact ⟨h, (isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_presentable
    presentable_spaces).2 ⟨universal_spaces, h⟩⟩

end

end HigherToposTheory.Examples.CompactLocalClassifierExistence
