module

public import HigherToposTheory.Chapter6.CompactLocalClassifierPushouts
public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples: HTT Lemma 6.1.6.6 in HTT 6.1.6.7 and 6.1.6.8

Examples for `HigherToposTheory.Chapter6.CompactLocalClassifierPushouts` in `spaces.{0}`, which
is presentable with universal small colimits and in which every morphism forms a local class.

* Above `ℵ₀` there is an uncountable regular rank `τ` at which HTT Lemma 6.1.6.6 holds in the
  form `RelativeCompactCartesianPushoutHypothesis spaces.{0} τ`, the class of all relatively
  `τ`-compact morphisms is local, and the local class of relatively `τ`-compact equivalences is
  local as well. No hypothesis is assumed.
* The forward direction of HTT Theorem 6.1.6.8 for `spaces.{0}` takes only the HTT 6.1.3.7
  clause, and the backward direction recovers that `spaces.{0}` is an ∞-topos.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.LocalMorphismClasses (equivalenceArrows isLocalMorphismClass_univ_spaces)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactLocalClassifierPushouts

noncomputable section

private theorem presentable_spaces : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
  isPresentableQuasicategory_spaces.{0}

private theorem universal_spaces : HasSmallUniversalColimits.{1, 0} spaces.{0} :=
  fun K _ ↦ @spaces_hasSmallUniversalColimits_original.{0} K _

/-- In `spaces.{0}`, above `ℵ₀` there is an uncountable regular rank `τ` at which HTT Lemma
6.1.6.6 holds and the relatively `τ`-compact morphisms form a local class, with no hypothesis. -/
theorem spaces_relativeCompactPushouts_and_local :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧
      RelativeCompactCartesianPushoutHypothesis spaces.{0} τ ∧
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) := by
  obtain ⟨κ, τ, -, hτ, -, hκτ, hτ₀, hAcc, -, hPull, hLoc, -, -⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_locality
      presentable_spaces universal_spaces isLocalMorphismClass_univ_spaces.{0} Cardinal.aleph0
  exact ⟨τ, hτ, hτ₀,
    relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible presentable_spaces
      universal_spaces hAcc hτ hκτ hPull, hLoc⟩

/-- The same at the sharp ranks for a second local class, the equivalences of `spaces.{0}`:
the relatively `τ`-compact equivalences form a local class at every uncountable regular `τ ≥ σ`
sharply larger than an accessibility rank. -/
theorem spaces_equivalenceArrows_local_at_sharp_ranks :
    ∃ κ σ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
      HasSharpCardinalBound κ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) := by
  have hS : LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) :=
    LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows spaces.{0}
  obtain ⟨κ, σ, -, -, hT⟩ :=
    exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_locality
      presentable_spaces universal_spaces hS
  exact ⟨κ, σ, fun hτ hτ₀ hστ hSh ↦ (hT hτ hτ₀ hστ hSh).2.2.2.1⟩

/-- HTT Theorem 6.1.6.8 for `spaces.{0}` with HTT Lemma 6.1.6.6 discharged: given only the
HTT 6.1.3.7 clause, `spaces.{0}` has classifying objects for the relatively `τ`-compact morphisms
at all sufficiently large sharp ranks, and these give back that it is an ∞-topos. -/
theorem spaces_sharpRelativelyCompactClassifiers_of_locality
    (h6137 : HasSmallUniversalColimits.{1, 0} spaces.{0} → ∀ τ : Cardinal.{0}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ)) :
    (∃ κ σ : Cardinal.{0}, IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ ∧
      ∀ τ : Cardinal.{0}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows spaces.{0} τ) y) ∧
      IsInfinityTopos.{0, 1} spaces.{0} := by
  have h := isInfinityTopos_spaces.exists_sharpRelativelyCompactClassifiers_of_locality h6137
  exact ⟨h, (isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_locality
    presentable_spaces h6137).2 ⟨universal_spaces, h⟩⟩

end

end HigherToposTheory.Examples.CompactLocalClassifierPushouts
