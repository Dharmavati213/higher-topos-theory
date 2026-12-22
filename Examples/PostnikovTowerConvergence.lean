module

import Examples.LocalHomotopyDimensionHypercomplete
import all Examples.LocalHomotopyDimensionHypercomplete
import Examples.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PostnikovTowerLimits

/-!
# Postnikov pretowers of presheaves on a span

Let `X = P(a ← x → b)` be the ∞-topos of presheaves on the partially ordered set `a ← x → b`. It is
locally of homotopy dimension `≤ 0` (HTT Example 7.2.1.9), but its homotopy dimension is not at
most `0`. We check, for this `X`:

* every pretower `N(ℤ_{≥ 0})^op ⟶ X` has a limit, so Postnikov pretowers can be completed to limit
  towers (the input to HTT Proposition 5.5.6.26);
* every `τ≤k`-localization morphism, `k ≥ 0`, is `(k + 1)`-connective;
* Postnikov towers in `X` converge (HTT Proposition 7.2.1.10), conditional on the implication
  (2) ⇒ (1) of HTT Proposition 5.5.6.26. The hypotheses on the ∞-topos and on its local homotopy
  dimension are met by `X`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheoryExamples.PresheafHomotopyDimension
open HigherToposTheoryExamples.LocalHomotopyDimensionHypercomplete
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples.PostnikovTowerConvergence

/-- Every pretower of presheaves on `a ← x → b` has a limit. -/
example (G : pretowerIndex.{1} ⟶ presheaves span) :
    ∃ c : simplicialLeftCone pretowerIndex.{1} ⟶ presheaves span,
      simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ c = G ∧ IsLimitDiagram c :=
  (isInfinityTopos_presheaves span).exists_isLimitDiagram_pretower G

/-- A `τ≤k`-localization morphism of presheaves on `a ← x → b` is `(k + 1)`-connective. -/
example (k : ℕ) {x y : (presheaves span) _⦋0⦌} (f : Edge x y)
    (hf : IsLocalizationMorphism (truncatedObjectProperty (k : ℤ) (presheaves span))
      (SSet.yonedaEquiv.symm f.edge)) :
    IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  (isInfinityTopos_presheaves span).isNConnective_succ_of_isLocalizationMorphism k hf

/-- Postnikov towers of presheaves on `a ← x → b` converge, given the implication (2) ⇒ (1) of HTT
Proposition 5.5.6.26, although the homotopy dimension of this ∞-topos is not at most `0`. -/
example
    (hPost : ∀ F : postnikovIndex.{1} ⟶ presheaves span, IsLimitTower F →
      IsPostnikovPretower (pretowerInclusion.{1} ≫ F) → IsPostnikovTower F) :
    (letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory;
      PostnikovTowersConverge (presheaves span)) ∧
      ∃ t, IsFinal (presheaves span) t ∧ ¬ HasHomotopyDimensionLE (presheaves span) t 0 := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves span
  exact ⟨(isInfinityTopos_presheaves span).postnikovTowersConverge_of_forall
      (isLocallyOfHomotopyDimensionLE_zero_presheaves span) hPost,
    t, ht, not_hasHomotopyDimensionLE_zero_span ht⟩

end HigherToposTheoryExamples.PostnikovTowerConvergence
