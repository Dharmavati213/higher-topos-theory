module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
public import HigherToposTheory.Chapter4.RelativeJoyalLiftTransfer
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Lifting the fat joined boundary

The boundary-cell proof of HTT Lemma 4.3.2.12 transfers the exact lifting
square from thin joins to fat joins. The fixed diagram then becomes the
indexing diagram of an ordinary fat undercategory.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

/-- A lift on the fat joined boundary gives a lift on the thin joined boundary
over the same categorical fibration. The other implication is restriction. -/
theorem hasLift_join_iff_fatJoin {K A B C D : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : C ⟶ D) (hp : categoricalFibrations p)
    {b : simplicialJoin K A ⟶ C} {g : simplicialJoin K B ⟶ D}
    (sq : CommSq b (simplicialJoinBifunctor.map (𝟙 K ×ₘ i)) p g) :
    sq.HasLift ↔
      (show CommSq (fatJoinComparison K A ≫ b) (fatJoin.map (𝟙 K) i) p
        (fatJoinComparison K B ≫ g) from ⟨by
          rw [Category.assoc, sq.w, ← Category.assoc, ← fatJoinComparison_naturality, Category.assoc]
        ⟩).HasLift := by
  let : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ i)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono (𝟙 K) i
  exact hasLift_iff_of_categoricalEquivalences ⟨fatJoinComparison_naturality (𝟙 K) i⟩
    (categoricalEquivalences_fatJoinComparison K A) (categoricalEquivalences_fatJoinComparison K B)
    hp sq

/-- The universal property of the ordinary fat undercategory identifies
lifts there with extensions on the actual fat joined boundary, keeping
both equations of the prescribed square. -/
theorem hasLift_fatUndercategoryPostcomp_iff_fatJoin {K A B C D : SSet.{u}}
    (i : A ⟶ B) (q : K ⟶ C) (p : C ⟶ D)
    {b : A ⟶ fatUndercategory q} {g : B ⟶ fatUndercategory (q ≫ p)}
    (sq : CommSq b i (fatUndercategoryPostcomp q p) g) :
    sq.HasLift ↔
      ∃ F : fatJoin K B ⟶ C, fatJoin.map (𝟙 K) i ≫ F = (fatUndercategoryHomEquiv q A b).val ∧
        F ≫ p = (fatUndercategoryHomEquiv (q ≫ p) B g).val := by
  constructor
  · rintro ⟨⟨h⟩⟩
    refine ⟨(fatUndercategoryHomEquiv q B h.l).val, ?_, ?_⟩
    · rw [← fatUndercategoryHomEquiv_naturality, h.fac_left]
    · rw [← fatUndercategoryHomEquiv_postcomp, h.fac_right]
  · rintro ⟨F, hF, hp⟩
    have hq : fatJoinInl K B ≫ F = q := by
      have h : fatJoinInl K A ≫ fatJoin.map (𝟙 K) i = fatJoinInl K B := by
        simpa only [Category.id_comp] using fatJoin.inl_map (𝟙 K) i
      rw [← h, Category.assoc, hF]
      exact (fatUndercategoryHomEquiv q A b).property
    let z := (fatUndercategoryHomEquiv q B).symm ⟨F, hq⟩
    have hz : (fatUndercategoryHomEquiv q B z).val = F :=
      congrArg Subtype.val ((fatUndercategoryHomEquiv q B).apply_symm_apply ⟨F, hq⟩)
    refine CommSq.HasLift.mk' ⟨z, ?_, ?_⟩
    · apply (fatUndercategoryHomEquiv q A).injective
      apply Subtype.ext
      rw [fatUndercategoryHomEquiv_naturality, hz, hF]
    · apply (fatUndercategoryHomEquiv (q ≫ p) B).injective
      apply Subtype.ext
      rw [fatUndercategoryHomEquiv_postcomp, hz, hp]

/-- Present a thin joined lifting problem in an ordinary fat undercategory.
The hypothesis receives the exact represented bottom map so its evaluated
cones can be compared with the original diagram. -/
theorem hasLift_join_of_fatUndercategoryLift {K A B C D : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : C ⟶ D) (hp : categoricalFibrations p)
    {a : simplicialJoin K A ⟶ C} {b : simplicialJoin K B ⟶ D}
    (sq : CommSq a (simplicialJoinBifunctor.map (𝟙 K ×ₘ i)) p b)
    (h : ∀ (q : K ⟶ C) (a' : A ⟶ fatUndercategory q) (b' : B ⟶ fatUndercategory (q ≫ p)),
      (fatUndercategoryHomEquiv (q ≫ p) B b').val = fatJoinComparison K B ≫ b →
      ∀ sq' : CommSq a' i (fatUndercategoryPostcomp q p) b', sq'.HasLift) : sq.HasLift := by
  let aFat := fatJoinComparison K A ≫ a
  let bFat := fatJoinComparison K B ≫ b
  let q := fatJoinInl K A ≫ aFat
  have sqFat : CommSq aFat (fatJoin.map (𝟙 K) i) p bFat := ⟨by
    dsimp only [aFat, bFat]
    rw [Category.assoc, sq.w, ← Category.assoc, ← fatJoinComparison_naturality, Category.assoc]⟩
  have hq : fatJoinInl K B ≫ bFat = q ≫ p := by
    have hinl : fatJoinInl K A ≫ fatJoin.map (𝟙 K) i = fatJoinInl K B := by
      simpa only [Category.id_comp] using fatJoin.inl_map (𝟙 K) i
    rw [← hinl, Category.assoc, ← sqFat.w, ← Category.assoc]
  let a' := (fatUndercategoryHomEquiv q A).symm ⟨aFat, rfl⟩
  let b' := (fatUndercategoryHomEquiv (q ≫ p) B).symm ⟨bFat, hq⟩
  have ha : (fatUndercategoryHomEquiv q A a').val = aFat :=
    congrArg Subtype.val ((fatUndercategoryHomEquiv q A).apply_symm_apply ⟨aFat, rfl⟩)
  have hb : (fatUndercategoryHomEquiv (q ≫ p) B b').val = bFat :=
    congrArg Subtype.val ((fatUndercategoryHomEquiv (q ≫ p) B).apply_symm_apply ⟨bFat, hq⟩)
  have sq' : CommSq a' i (fatUndercategoryPostcomp q p) b' := ⟨by
    apply (fatUndercategoryHomEquiv (q ≫ p) A).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_postcomp, fatUndercategoryHomEquiv_naturality, ha, hb, sqFat.w]⟩
  obtain ⟨F, hF, hFp⟩ := (hasLift_fatUndercategoryPostcomp_iff_fatJoin i q p sq').1 (h q a' b' hb sq')
  exact (hasLift_join_iff_fatJoin i p hp sq).2
    (CommSq.HasLift.mk' ⟨F, hF.trans ha, hFp.trans hb⟩)

end HigherToposTheory.PointwiseKanExtension
