module

public import HigherToposTheory.Chapter3.CartesianJoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization

/-! Over a quasicategory base, the varying-base fibrant-cospan test of HTT Corollary 3.3.1.4
agrees with the fixed-base test used in HTT Lemma 5.4.5.2. -/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

private theorem equiv_pullback_fst_of_categoricalFibration
    {Y Y' X' : SSet.{u}} [Y.Quasicategory] [Y'.Quasicategory]
    {k : Y ⟶ Y'} (hk : categoricalEquivalences k) {p' : X' ⟶ Y'}
    (hp' : categoricalFibrations p') : categoricalEquivalences (pullback.fst p' k) := by
  have hf := (categoricalFibrations_iff_quasicategoryIsofibrations p').1 hp'
  exact categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p' k).flip
    (IsPullback.id_vert p') hf hf (by simp) (by simp) hk (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _) pullback.condition (by simp)

/-- For a quasicategory base, a fibrant replacement may be taken over that same base.
The two tests use the original gap maps, related by a comparison of strict pullbacks. -/
theorem isJoyalHomotopyCartesianOver_iff
    {P X B Y : SSet.{u}} [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B}
    {p : X ⟶ Y} {q : B ⟶ Y} :
    IsJoyalHomotopyCartesianOver a b p q ↔ IsJoyalHomotopyCartesian a b p q := by
  constructor
  · rintro ⟨sq, X', B', Y', hY', p', q', k, i, j, hi, hj, hp', hq', hk, ei, ej, hgap⟩
    let : Y'.Quasicategory := hY'
    let p₀ := pullback.snd p' k
    let q₀ := pullback.snd q' k
    have hp₀ : categoricalFibrations p₀ :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback p' k) hp'
    have hq₀ : categoricalFibrations q₀ :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback q' k) hq'
    have : InnerFibration q₀ :=
      ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q₀).1 hq₀).1
    have : InnerFibration q' :=
      ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q').1 hq').1
    let : (pullback q' k).Quasicategory := quasicategory_of_innerFibration q₀
    let : B'.Quasicategory := quasicategory_of_innerFibration q'
    let i₀ := pullback.lift i p hi
    let j₀ := pullback.lift j q hj
    have hi₀ : i₀ ≫ p₀ = p := pullback.lift_snd _ _ _
    have hj₀ : j₀ ≫ q₀ = q := pullback.lift_snd _ _ _
    have ep := equiv_pullback_fst_of_categoricalFibration hk hp'
    have eq := equiv_pullback_fst_of_categoricalFibration hk hq'
    let m : pullback p₀ q₀ ⟶ pullback p' q' :=
      pullback.lift (pullback.fst p₀ q₀ ≫ pullback.fst p' k)
        (pullback.snd p₀ q₀ ≫ pullback.fst q' k) (by
          rw [Category.assoc, Category.assoc, pullback.condition (f := p'),
            pullback.condition (f := q')]
          exact (IsPullback.of_hasPullback p₀ q₀).toCommSq.w_assoc k)
    have em : categoricalEquivalences m :=
      categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p₀ q₀).flip
        (IsPullback.of_hasPullback p' q').flip
        ((categoricalFibrations_iff_quasicategoryIsofibrations p₀).1 hp₀)
        ((categoricalFibrations_iff_quasicategoryIsofibrations p').1 hp')
        pullback.condition.symm pullback.condition.symm eq hk ep
        (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    have hm : joyalPullbackGap sq i₀ j₀ hi₀ hj₀ ≫ m = joyalPullbackGapOver sq k i j hi hj := by
      apply pullback.hom_ext <;> simp [m, i₀, j₀]
    exact ⟨sq, _, _, inferInstance, p₀, q₀, i₀, j₀, hi₀, hj₀, hp₀,
      categoricalEquivalences.of_postcomp i₀ _ ep (by simpa [i₀] using ei),
      categoricalEquivalences.of_postcomp j₀ _ eq (by simpa [j₀] using ej),
      categoricalEquivalences.of_postcomp _ m em (hm.symm ▸ hgap)⟩
  · rintro ⟨sq, X', B', hB', p', q', i, j, hi, hj, hp', ei, ej, hgap⟩
    let : B'.Quasicategory := hB'
    let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations q'
    have ed := (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
    have hi' : i ≫ p' = p ≫ 𝟙 Y := by simpa using hi
    have hj' : (j ≫ d.i) ≫ d.p = q ≫ 𝟙 Y := by rw [Category.assoc, d.fac, hj, Category.comp_id]
    let m : pullback p' q' ⟶ pullback p' d.p :=
      pullback.lift (pullback.fst p' q') (pullback.snd p' q' ≫ d.i) (by
        rw [Category.assoc, d.fac, pullback.condition])
    have hf := (categoricalFibrations_iff_quasicategoryIsofibrations p').1 hp'
    let : InnerFibration d.p := ((quasicategoryIsofibrations_iff d.p).1 d.hp).1
    let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
    have em : categoricalEquivalences m :=
      categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p' q').flip
        (IsPullback.of_hasPullback p' d.p).flip hf hf
        (by simp [d.fac]) (by simp) ed (categoricalEquivalences.id_mem _)
        (categoricalEquivalences.id_mem _) (pullback.lift_snd _ _ _)
        (by simp [m])
    have hm : joyalPullbackGap sq i j hi hj ≫ m =
        joyalPullbackGapOver sq (𝟙 Y) i (j ≫ d.i) hi' hj' := by
      apply pullback.hom_ext <;> simp [m]
    exact ⟨sq, X', d.Z, Y, inferInstance, p', d.p, 𝟙 Y, i, j ≫ d.i, hi', hj', hp',
      categoricalFibrations_of_quasicategoryIsofibrations d.hp, categoricalEquivalences.id_mem _,
      ei, categoricalEquivalences.comp_mem _ _ ej ed,
      hm ▸ categoricalEquivalences.comp_mem _ _ hgap em⟩

end HigherToposTheory
