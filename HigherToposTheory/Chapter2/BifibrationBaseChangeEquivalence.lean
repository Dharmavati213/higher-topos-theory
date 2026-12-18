module

public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

/-!
# Equivalences under base change of a bifibration

[HTT Proposition 2.4.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159),
April 2017, printed p. 141, with an isomorphism on the first factor.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped MonoidalCategory

universe u

namespace HigherToposTheory

private theorem isPullback_snd_tensorHom_of_isIso {S S' T T' : SSet.{u}}
    (f : S' ⟶ S) [IsIso f] (g : T' ⟶ T) :
    IsPullback (snd S' T') (f ⊗ₘ g) g (snd S T) := by
  apply IsPullback.mk' (CartesianMonoidalCategory.tensorHom_snd f g).symm
  · intro U a b hSnd hTensor
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono f).1
      simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst] using
        congrArg (· ≫ fst S T) hTensor
    · exact hSnd
  · intro U a b h
    refine ⟨lift (b ≫ fst S T ≫ inv f) a, by simp, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc] using h

/-- The isomorphic-first-factor case of HTT Proposition 2.4.7.7. The same pullback
is a base change of the Cartesian fibration `p ≫ snd S T` along `g`. -/
theorem IsBifibration.isCategoricalEquivalence_pullback_fst_of_isIso_fst
    {X S S' T T' : SSet.{u}} [S.Quasicategory] [T.Quasicategory] [T'.Quasicategory]
    {p : X ⟶ S ⊗ T} (hp : IsBifibration p) (f : S' ⟶ S) [IsIso f] {g : T' ⟶ T}
    (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p (f ⊗ₘ g)) := by
  have h := (IsPullback.of_hasPullback p (f ⊗ₘ g)).paste_vert
    (isPullback_snd_tensorHom_of_isIso f g).flip
  rw [← h.isoPullback_hom_fst]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso h.isoPullback.hom).comp
    (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hp.isCartesianFibration_snd hg)

end HigherToposTheory
