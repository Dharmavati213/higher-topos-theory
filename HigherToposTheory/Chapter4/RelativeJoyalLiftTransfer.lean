module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.LiftingProperties.Basic
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Relative lifting under categorical equivalences

The relative use of Proposition A.2.3.1 in the proof of
[HTT Lemma 4.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=298),
printed p. 280, changes the source pair of a lifting problem. The
comparison keeps the categorical fibration and the prescribed map to
its base fixed.
-/

public section

open CategoryTheory Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

/-- Compare two monomorphisms `i : A ⟶ B` and `j : A' ⟶ B'` by
categorical equivalences `a : A ⟶ A'` and `b : B ⟶ B'`. A lifting
square `f, j, p, g` lifts against the categorical fibration `p` if and
only if its restriction `a ≫ f, i, p, b ≫ g` lifts. -/
theorem hasLift_iff_of_categoricalEquivalences
    {A B A' B' X Y : SSet.{u}} {i : A ⟶ B} {j : A' ⟶ B'} [Mono i] [Mono j]
    {a : A ⟶ A'} {b : B ⟶ B'} (comparison : CommSq i a b j)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    {p : X ⟶ Y} (hp : categoricalFibrations p) {f : A' ⟶ X} {g : B' ⟶ Y}
    (sq : CommSq f j p g) :
    sq.HasLift ↔ (comparison.flip.horiz_comp sq).HasLift := by
  constructor
  · rintro ⟨⟨lift⟩⟩
    exact CommSq.HasLift.mk' ⟨b ≫ lift.l, by
      rw [← Category.assoc, comparison.w, Category.assoc, lift.fac_left], by
      rw [Category.assoc, lift.fac_right]⟩
  · rintro ⟨⟨lift⟩⟩
    let m : pushout i a ⟶ B' := pushout.desc b j comparison.w
    let k : pushout i a ⟶ X := pushout.desc lift.l f lift.fac_left
    have hm : categoricalEquivalences m := by
      apply categoricalEquivalences.of_precomp (pushout.inl i a) m
        (categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout i a).flip ha)
      rw [show pushout.inl i a ≫ m = b from pushout.inl_desc _ _ _]
      exact hb
    have hk : k ≫ p = m ≫ g := by
      apply pushout.hom_ext
      · rw [← Category.assoc, ← Category.assoc]
        exact (pushout.inl_desc_assoc _ _ _ _).trans
          (lift.fac_right.trans (pushout.inl_desc_assoc _ _ _ _).symm)
      · rw [← Category.assoc, ← Category.assoc]
        exact (pushout.inr_desc_assoc _ _ _ _).trans
          (sq.w.trans (pushout.inr_desc_assoc _ _ _ _).symm)
    let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp m
    have hi : categoricalAnodyneExtensions F.i := by
      refine ⟨F.hi, categoricalEquivalences.of_postcomp F.i F.p
        (categoricalEquivalence_of_rlp_monomorphisms F.hp) ?_⟩
      rw [F.fac]
      exact hm
    have extension : CommSq k F.i p (F.p ≫ g) := ⟨by
      rw [← Category.assoc, F.fac]
      exact hk⟩
    obtain ⟨extensionLift⟩ := (hp F.i hi).sq_hasLift extension |>.exists_lift
    have sectionSquare : CommSq (pushout.inr i a ≫ F.i) j F.p (𝟙 B') := ⟨by
      rw [Category.assoc, F.fac, Category.comp_id]
      exact pushout.inr_desc _ _ _⟩
    obtain ⟨sectionLift⟩ := (F.hp j inferInstance).sq_hasLift sectionSquare |>.exists_lift
    refine CommSq.HasLift.mk' ⟨sectionLift.l ≫ extensionLift.l, ?_, ?_⟩
    · rw [← Category.assoc, sectionLift.fac_left, Category.assoc, extensionLift.fac_left]
      exact pushout.inr_desc _ _ _
    · rw [Category.assoc, extensionLift.fac_right, ← Category.assoc,
        sectionLift.fac_right, Category.id_comp]

end HigherToposTheory
