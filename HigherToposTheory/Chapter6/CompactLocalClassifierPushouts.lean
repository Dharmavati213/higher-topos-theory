module

public import HigherToposTheory.Chapter6.CompactLocalClassifiers
public import HigherToposTheory.Chapter6.ObjectClassifierToposCharacterization
public import HigherToposTheory.Chapter6.RelativeCompactCartesianPushouts
public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison

/-!
# HTT Lemma 6.1.6.6 in HTT Proposition 6.1.6.7 and Theorem 6.1.6.8

[HTT Lemma 6.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=586)
(April 9, 2017, printed p. 568) is proved as
`isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares`. Its printed preconditions are:
`X` presentable with universal colimits, `X` `κ`-accessible for a regular `κ < τ` with `τ`
regular, and the `τ`-compact objects of `X` closed under pullbacks. Every consumer of
`RelativeCompactCartesianPushoutHypothesis X τ` in HTT Proposition 6.1.6.7
(`CompactLocalClassifiers`) and Theorem 6.1.6.8 (`ObjectClassifierToposCharacterization`) has
those preconditions available, so the hypothesis is discharged here.

## Main results

* `relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible`: HTT Lemma 6.1.6.6 at rank
  `τ` in the form `RelativeCompactCartesianPushoutHypothesis X τ` taken by HTT 6.1.6.7, for
  `X : SSet.{u + 1}` presentable with universal small colimits, `κ`-accessible
  (`IsKappaAccessibleQuasicategory`) with `κ < τ` regular, and `X^τ` pullback-closed.
* `isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed`: the first half of
  HTT 6.1.6.7, unconditionally: `S_τ` is local at every such rank `τ`.
* `exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed_of_locality`,
  `exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_locality` and
  `exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_locality`: the three
  forms of HTT 6.1.6.7 with HTT 6.1.6.6 discharged. They keep only the `(2) ⇔ (3)` clause of
  HTT Lemma 6.1.3.7 for `S_τ` (`ArrowClassLocalityPreservesLimits`).
* `IsInfinityTopos.exists_sharpRelativelyCompactClassifiers_of_locality` and
  `isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_locality`: HTT
  Theorem 6.1.6.8 (threshold form) with HTT 6.1.6.6 discharged; only the HTT 6.1.3.7 clause
  remains, and only for `⇒`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### 1. HTT Lemma 6.1.6.6 in the form taken by HTT 6.1.6.7 -/

/-- **HTT Lemma 6.1.6.6 at rank `τ`**, for `X : SSet.{u + 1}` under its printed preconditions:
`X` is presentable with universal small colimits and `κ`-accessible for a regular `κ < τ`, `τ`
is regular, and the `τ`-compact objects of `X` are closed under pullbacks. Then relative
`τ`-compactness passes to the fourth component of a Cartesian transformation of pushout squares
(`RelativeCompactCartesianPushoutHypothesis X τ`). -/
theorem relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ) (hPull : IsPullbackClosedCompactObjects X τ) :
    RelativeCompactCartesianPushoutHypothesis X τ := by
  have hAmb : IsKappaAccessibleQuasicategoryInAmbient.{u, u, 0} X κ :=
    IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient.{u, u, 0} hAcc
  intro α hα hσ h00 h10 h01
  exact isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares.{u, u, 0}
    hAcc.1.isRegular hτ hκτ hPres hAmb hUniv hPull α hα hσ h00 h10 h01

/-! ### 2. HTT Proposition 6.1.6.7 with HTT Lemma 6.1.6.6 discharged -/

/-- **Locality of `S_τ`** (first half of HTT Proposition 6.1.6.7), unconditionally: in a
presentable quasicategory `X : SSet.{u + 1}` with universal small colimits and a local class `S`,
for every regular `τ > κ` with `X` `κ`-accessible and `X^τ` closed under pullbacks, the class
`S_τ = S ∩ relativelyKappaCompactArrows X τ` is local. -/
theorem isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ) (hPull : IsPullbackClosedCompactObjects X τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (relativelyKappaCompactLocalClass X S τ) :=
  isLocalMorphismClass_relativelyKappaCompactLocalClass hPres.2 hUniv hAcc hτ hκτ hPull hS
    (relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible hPres hUniv hAcc hτ hκτ hPull)

/-- **HTT Proposition 6.1.6.7 (fixed pullback-closed rank `τ`)**, with HTT Lemma 6.1.6.6
discharged. Let `X : SSet.{u + 1}` be a presentable quasicategory with universal small colimits,
`κ`-accessible, `S` a local class and `τ > κ` regular with `X^τ` closed under pullbacks. Given the
`(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7 for `S_τ` (`ArrowClassLocalityPreservesLimits`), `S_τ` is
local, has essentially small restricted slices, and admits a classifying object. -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed_of_locality
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ) (hPull : IsPullbackClosedCompactObjects X τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    (h6137 : ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ)) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
        (relativelyKappaCompactLocalClass X S τ) ∧
      (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
        (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y :=
  exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed hPres.1.1 hPres.2
    hUniv hAcc hτ hκτ hPull hS
    (relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible hPres hUniv hAcc hτ hκτ hPull)
    h6137

/-- **HTT Proposition 6.1.6.7 (cofinal existence above any cutoff `κ₀`)**, with HTT Lemma
6.1.6.6 discharged. Let `X` be a presentable quasicategory with universal small colimits and `S`
a local class. Above every cutoff `κ₀` there are regular `κ < τ` with `κ₀ ≤ τ` and `ℵ₀ < τ`
such that `X` is `κ`- and `τ`-accessible, `X^τ` is pullback-closed, `S_τ` is local and has
essentially small restricted slices, and `S_τ` has a classifying object given the `(2) ⇔ (3)`
clause of HTT Lemma 6.1.3.7 for `S_τ`. -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_locality
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    (κ₀ : Cardinal.{u}) :
    ∃ (κ τ : Cardinal.{u}), κ.IsRegular ∧ τ.IsRegular ∧ κ₀ ≤ τ ∧ κ < τ ∧
      Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      IsPullbackClosedCompactObjects X τ ∧
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
        (relativelyKappaCompactLocalClass X S τ) ∧
      (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
        (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
      (ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ) →
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y) := by
  obtain ⟨κ, τ, hκ, hτ, hκ₀τ, hκτ, hτ₀, hAcc, hAccτ, hPull, -, -, hEss, -, hCl⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_above hPres hUniv hS κ₀
  have h6166 :=
    relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible hPres hUniv hAcc hτ hκτ hPull
  exact ⟨κ, τ, hκ, hτ, hκ₀τ, hκτ, hτ₀, hAcc, hAccτ, hPull,
    isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed
      hPres hUniv hAcc hτ hκτ hPull hS, hEss, hCl h6166⟩

/-- **HTT Proposition 6.1.6.7 (threshold form for all sharp regular `τ`)**, with HTT Lemma
6.1.6.6 discharged. In a presentable quasicategory `X` with universal small colimits and a local
class `S`, there are a regular accessibility rank `κ` of `X` and a cutoff `σ` such that for every
uncountable regular `τ ≥ σ` sharply larger than `κ`, `S_τ` is local with essentially small
restricted slices, and `S_τ` has a classifying object given the `(2) ⇔ (3)` clause of HTT Lemma
6.1.3.7 for `S_τ`. -/
theorem exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_locality
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    ∃ (κ σ : Cardinal.{u}), κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ {τ : Cardinal.{u}}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        κ < τ ∧
        IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
        IsPullbackClosedCompactObjects X τ ∧
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (relativelyKappaCompactLocalClass X S τ) ∧
        (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
          (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
        (ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ) →
          ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y) := by
  obtain ⟨κ, σ, hκ, hAcc, hT⟩ :=
    exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass hPres hUniv hS
  refine ⟨κ, σ, hκ, hAcc, fun {τ} hτ hτ₀ hστ hSh ↦ ?_⟩
  obtain ⟨hκτ, hAccτ, hPull, -, -, hEss, -, hCl⟩ := hT hτ hτ₀ hστ hSh
  exact ⟨hκτ, hAccτ, hPull,
    isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed
      hPres hUniv hAcc hτ hκτ hPull hS, hEss,
    hCl (relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible
      hPres hUniv hAcc hτ hκτ hPull)⟩

/-! ### 3. HTT Theorem 6.1.6.8 with HTT Lemma 6.1.6.6 discharged -/

/-- **HTT Theorem 6.1.6.8, `⇒`**, with HTT Lemma 6.1.6.6 discharged. An ∞-topos
`X : SSet.{u + 1}` has, for some accessibility rank `κ` and cutoff `σ`, a classifying object for
the relatively `τ`-compact morphisms at every uncountable regular `τ ≥ σ` sharply larger than
`κ`. The remaining hypothesis `h6137` is the `(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7 for the class
of relatively `τ`-compact morphisms. -/
theorem IsInfinityTopos.exists_sharpRelativelyCompactClassifiers_of_locality {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (h6137 : HasSmallUniversalColimits.{u + 1, u} X → ∀ τ : Cardinal.{u}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X Set.univ τ)) :
    ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y :=
  hX.exists_sharpRelativelyCompactClassifiers
    (fun hU _ _ hAcc hτ hκτ hPull ↦ relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible
      hX.isPresentableQuasicategory hU hAcc hτ hκτ hPull) h6137

/-- **HTT Theorem 6.1.6.8 (threshold form)**, with HTT Lemma 6.1.6.6 discharged. A presentable
quasicategory `X : SSet.{u + 1}` is an ∞-topos if and only if small colimits in `X` are universal
and, for some accessibility rank `κ` and cutoff `σ`, there is a classifying object for the
relatively `τ`-compact morphisms at every uncountable regular `τ ≥ σ` sharply larger than `κ`.
The hypothesis `h6137` (the `(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7) is only used for `⇒`. -/
theorem isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_locality
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (h6137 : HasSmallUniversalColimits.{u + 1, u} X → ∀ τ : Cardinal.{u}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X Set.univ τ)) :
    IsInfinityTopos.{u, u + 1} X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
          ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
            HasSharpCardinalBound κ τ →
            ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y :=
  isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers hX
    (fun hU _ _ hAcc hτ hκτ hPull ↦
      relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible hX hU hAcc hτ hκτ hPull)
    h6137

end

end HigherToposTheory
