module

public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Equivalences under base change of a bifibration

[HTT Proposition 2.4.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159),
April 2017, printed p. 141. When the first factor is an isomorphism the
projection is a base change of a Cartesian fibration. Passing to opposites
exchanges the factors and gives the second case. Pasting the two pullback
squares proves the comparison for two categorical equivalences.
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

private theorem isPullback_fst_tensorHom_of_isIso {S S' T T' : SSet.{u}}
    (f : S' ⟶ S) (g : T' ⟶ T) [IsIso g] :
    IsPullback (fst S' T') (f ⊗ₘ g) f (fst S T) := by
  apply IsPullback.mk' (CartesianMonoidalCategory.tensorHom_fst f g).symm
  · intro U a b hFst hTensor
    apply CartesianMonoidalCategory.hom_ext
    · exact hFst
    · apply (cancel_mono g).1
      simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd] using
        congrArg (· ≫ snd S T) hTensor
  · intro U a b h
    refine ⟨lift a (b ≫ snd S T ≫ inv g), by simp, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc] using h
    · simp

/-- The isomorphic-second-factor case of HTT Proposition 2.4.7.7.
After taking opposites, the projection is a base change of a Cartesian fibration. -/
theorem IsBifibration.isCategoricalEquivalence_pullback_fst_of_isIso_snd
    {X S S' T T' : SSet.{u}} [S.Quasicategory] [S'.Quasicategory] [T.Quasicategory]
    {p : X ⟶ S ⊗ T} (hp : IsBifibration p) {f : S' ⟶ S}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (g : T' ⟶ T) [IsIso g] :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p (f ⊗ₘ g)) := by
  let : S.op.Quasicategory := quasicategory_op
  let : S'.op.Quasicategory := quasicategory_op
  let : T.op.Quasicategory := quasicategory_op
  have hCart : IsCartesianFibration (SSet.opFunctor.map (p ≫ fst S T)) := by
    rw [← bifibrationOp_snd]
    exact ((isBifibration_iff_bifibrationOp p).1 hp).isCartesianFibration_snd
  have hFop : SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map f) :=
    .of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff f).2 hf.categoricalEquivalences)
  have hs := (IsPullback.of_hasPullback p (f ⊗ₘ g)).paste_vert
    (isPullback_fst_tensorHom_of_isIso f g).flip
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hOp := hs.map SSet.opFunctor
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (SSet.categoricalEquivalences_op_iff _).1
  have h : SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map (pullback.fst p (f ⊗ₘ g))) := by
    rw [← hOp.isoPullback_hom_fst]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso hOp.isoPullback.hom).comp
      (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart hFop)
  exact h.categoricalEquivalences

/-- HTT Proposition 2.4.7.7. Base change of a bifibration along a categorical
equivalence in each factor induces a categorical equivalence of total spaces. -/
theorem IsBifibration.isCategoricalEquivalence_pullback_fst
    {X S S' T T' : SSet.{u}} [S.Quasicategory] [S'.Quasicategory] [T.Quasicategory] [T'.Quasicategory]
    {p : X ⟶ S ⊗ T} (hp : IsBifibration p) {f : S' ⟶ S} {g : T' ⟶ T}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p (f ⊗ₘ g)) := by
  let p' := pullback.snd p (f ⊗ₘ 𝟙 T)
  have hFirst := hp.isCategoricalEquivalence_pullback_fst_of_isIso_snd hf (𝟙 T)
  have hp' : IsBifibration p' := hp.of_isPullback (IsPullback.of_hasPullback p (f ⊗ₘ 𝟙 T))
  have hSecond := hp'.isCategoricalEquivalence_pullback_fst_of_isIso_fst (𝟙 S') hg
  have hs := (IsPullback.of_hasPullback p' ((𝟙 S') ⊗ₘ g)).paste_horiz
    (IsPullback.of_hasPullback p (f ⊗ₘ 𝟙 T))
  have hBase : ((𝟙 S') ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 T) = f ⊗ₘ g := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hBase] at hs
  rw [← hs.isoPullback_inv_fst]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso hs.isoPullback.inv).comp
    (hSecond.comp hFirst)

end HigherToposTheory
