module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.ToposInputs
public import HigherToposTheory.Chapter6.InfinityToposCountableColimits
public import HigherToposTheory.Chapter6.InfinityToposUniversalRealizations
public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal

/-!
# Effectivity of coskeletal hypercovers in an ∞-topos

[HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695).
The coskeletality test uses `N(Δᵒᵖ)` as in Lemma 6.5.3.8. Only this test changes
index presentation: the matching maps and the realization use the original
`U : N(Δ)ᵒᵖ ⟶ X` throughout.
-/

public section

open CategoryTheory

universe u v

namespace HigherToposTheory

open CoskeletalHypercoverEffectivity SemiSimplexCoskeletal

variable {X : SSet.{max (u + 1) v}}

/-- The target of the left exact localization in Definition 6.1.0.4 is a quasicategory. -/
theorem IsInfinityTopos.quasicategory (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, _, _, hLex, _⟩ := hX
  exact hLex.2.1

/-- Fix the adjunctions of Notation 6.5.3.1, including restriction to the empty
index for the matching map in degree zero. -/
noncomputable def IsInfinityTopos.matchingAdjunction (hX : IsInfinityTopos.{u, v} X)
    (k : WithBot ℕ) : letI := hX.quasicategory; MatchingAdjunction k X :=
  letI := hX.quasicategory
  Classical.choice (nonempty_matchingAdjunction k X hX.admitsCountableLimits)

namespace CoskeletalHypercoverEffectivity

/-- HTT 6.5.3.9 for any specified choice of right extensions and units.
The same choice is used in the hypothesis and throughout the induction. -/
theorem exists_finalGeometricRealization_of_isInfinityTopos [X.Quasicategory]
    (hX : IsInfinityTopos.{u, v} X) (R : ∀ k, MatchingAdjunction k X)
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsCoskeletal n ((nerveOpIso (AsSmall.{max (u + 1) v} SimplexCategory)).hom ≫ U))
    (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  exists_finalGeometricRealization_of_universalColimits hX.admitsCountableLimits
    hX.admitsCountableColimits hX.hasUniversalGeometricRealizations R n U
    ((isCoskeletal_iff_pointwiseRightKan n U).1 hU) hCover

/-- **HTT Lemma 6.5.3.9.** In an ∞-topos, every `n`-coskeletal hypercovering
is effective (Definition 6.5.3.2): its colimit is a final object. -/
theorem exists_finalGeometricRealization (hX : IsInfinityTopos.{u, v} X)
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsCoskeletal n ((nerveOpIso (AsSmall.{max (u + 1) v} SimplexCategory)).hom ≫ U))
    (hCover : letI := hX.quasicategory; IsHypercover hX.matchingAdjunction U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  letI := hX.quasicategory
  exists_finalGeometricRealization_of_isInfinityTopos hX hX.matchingAdjunction n U hU hCover

end CoskeletalHypercoverEffectivity

end HigherToposTheory
