module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonSimplexTests

/-!
# Categorical-equivalence tests over a product

The reduction to pairs of simplices in the proof of
[HTT Proposition 2.4.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159),
April 2017, printed pp. 140–141.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem categoricalEquivalence_baseChangeMap_iff_shared {X Y Z W : SSet.{u}}
    (r : X ⟶ Y) (q : Y ⟶ Z) (v : W ⟶ Z) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ q) rfl v) ↔
      categoricalEquivalences ((simplicialPullbackComparisonNatTrans r (p := r ≫ q) rfl).app
        (Over.mk v)) := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  apply categoricalEquivalences.arrow_mk_iso_iff
  refine Arrow.isoMk (pullbackSymmetry (r ≫ q) v) (pullbackSymmetry q v) ?_
  let c := (simplicialPullbackComparisonNatTrans r (p := r ≫ q) rfl).app (Over.mk v)
  let f := baseChangeMap (r := r) (p := r ≫ q) rfl v
  have hc₁ : c ≫ pullback.fst v q = pullback.fst v (r ≫ q) :=
    simplicialPullbackComparisonNatTrans_app_fst r rfl (Over.mk v)
  have hc₂ : c ≫ pullback.snd v q = pullback.snd v (r ≫ q) ≫ r :=
    simplicialPullbackComparisonNatTrans_app_snd r rfl (Over.mk v)
  have hf₁ : f ≫ pullback.fst q v = pullback.fst (r ≫ q) v ≫ r := baseChangeMap_fst rfl v
  have hf₂ : f ≫ pullback.snd q v = pullback.snd (r ≫ q) v := baseChangeMap_snd rfl v
  change (pullbackSymmetry (r ≫ q) v).hom ≫ c = f ≫ (pullbackSymmetry q v).hom
  apply pullback.hom_ext
  · change ((pullbackSymmetry (r ≫ q) v).hom ≫ c) ≫ pullback.fst v q =
      (f ≫ (pullbackSymmetry q v).hom) ≫ pullback.fst v q
    simp only [Category.assoc, hc₁, pullbackSymmetry_hom_comp_fst, hf₂]
  · change ((pullbackSymmetry (r ≫ q) v).hom ≫ c) ≫ pullback.snd v q =
      (f ≫ (pullbackSymmetry q v).hom) ≫ pullback.snd v q
    simp only [Category.assoc, hc₂, pullbackSymmetry_hom_comp_snd,
      pullbackSymmetry_hom_comp_snd_assoc, hf₁]

private theorem categoricalEquivalence_of_baseChangeMap_simplex_tests {X Y Z : SSet.{u}}
    (r : X ⟶ Y) (q : Y ⟶ Z)
    (h : ∀ (n : ℕ) (v : (Δ[n] : SSet.{u}) ⟶ Z),
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ q) rfl v)) :
    SimplicialMap.IsCategoricalEquivalence r := by
  have hAll := (categoricalEquivalences_simplicialPullbackComparison_iff_simplex_tests r
    (p := r ≫ q) rfl).2 (fun n v ↦ (categoricalEquivalence_baseChangeMap_iff_shared r q v).1 (h n v))
  have hc := (categoricalEquivalence_baseChangeMap_iff_shared r q (𝟙 Z)).2 (hAll (Over.mk (𝟙 Z)))
  have : IsIso (pullback.fst (r ≫ q) (𝟙 Z)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have : IsIso (pullback.fst q (𝟙 Z)) := (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst (r ≫ q) (𝟙 Z))).of_precomp
  rw [← baseChangeMap_fst (q := q) (r := r) rfl (𝟙 Z)]
  exact hc.comp (.of_isIso _)

private theorem categoricalEquivalence_iff_baseChangeMap_of_isPullback
    {X Y Z W U V : SSet.{u}} (r : X ⟶ Y) (q : Y ⟶ Z) (v : W ⟶ Z)
    {a : U ⟶ X} {s : U ⟶ W} {b : V ⟶ Y} {t : V ⟶ W} (k : U ⟶ V)
    (hX : IsPullback a s (r ≫ q) v) (hY : IsPullback b t q v)
    (hk : k ≫ b = a ≫ r) (hs : k ≫ t = s) :
    SimplicialMap.IsCategoricalEquivalence k ↔
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ q) rfl v) := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  apply categoricalEquivalences.arrow_mk_iso_iff
  refine Arrow.isoMk hX.isoPullback hY.isoPullback ?_
  let f := baseChangeMap (r := r) (p := r ≫ q) rfl v
  have hf₁ : f ≫ pullback.fst q v = pullback.fst (r ≫ q) v ≫ r := baseChangeMap_fst rfl v
  have hf₂ : f ≫ pullback.snd q v = pullback.snd (r ≫ q) v := baseChangeMap_snd rfl v
  change hX.isoPullback.hom ≫ f = k ≫ hY.isoPullback.hom
  apply pullback.hom_ext
  · simp only [Category.assoc, hf₁, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_fst, hk]
  · simp only [Category.assoc, hf₂, IsPullback.isoPullback_hom_snd, hs]

private theorem categoricalEquivalence_baseChangeMap_iff_of_projection_pullback
    {X Y Z Z' V V' : SSet.{u}} (r : X ⟶ Y) (q : Y ⟶ Z)
    {a : Z' ⟶ Z} {p' : Z' ⟶ V'} {p : Z ⟶ V} {b : V' ⟶ V}
    (h : IsPullback a p' p b) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ q) rfl a) ↔
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ (q ≫ p)) rfl b) := by
  have hX := (IsPullback.of_hasPullback (r ≫ q) a).paste_vert h
  have hY := (IsPullback.of_hasPullback q a).paste_vert h
  have hW : (r ≫ q) ≫ p = r ≫ (q ≫ p) := Category.assoc _ _ _
  have hX' : IsPullback (pullback.fst (r ≫ q) a) (pullback.snd (r ≫ q) a ≫ p')
      (r ≫ (q ≫ p)) b := hW ▸ hX
  exact categoricalEquivalence_iff_baseChangeMap_of_isPullback r (q ≫ p) b _ hX' hY
    (baseChangeMap_fst rfl a) (by rw [baseChangeMap_snd_assoc])

private theorem categoricalEquivalence_iteratedBaseChange_iff {X Y Z V W : SSet.{u}}
    (r : X ⟶ Y) (q : Y ⟶ Z) (a : V ⟶ Z) (b : W ⟶ V)
    {pX : pullback (r ≫ q) a ⟶ V} (hXeq : pX = pullback.snd (r ≫ q) a) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap
      ((baseChangeMap_snd (r := r) (q := q) (p := r ≫ q) rfl a).trans hXeq.symm) b) ↔
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ q) rfl (b ≫ a)) := by
  subst pX
  let pX := pullback.snd (r ≫ q) a
  let pY := pullback.snd q a
  let f := baseChangeMap (r := r) (p := r ≫ q) rfl a
  have w : f ≫ pY = pX := baseChangeMap_snd rfl a
  have hX := (IsPullback.of_hasPullback pX b).paste_horiz (IsPullback.of_hasPullback (r ≫ q) a)
  have hY := (IsPullback.of_hasPullback pY b).paste_horiz (IsPullback.of_hasPullback q a)
  change SimplicialMap.IsCategoricalEquivalence (baseChangeMap w b) ↔ _
  apply categoricalEquivalence_iff_baseChangeMap_of_isPullback r q (b ≫ a) _ hX hY
  · rw [baseChangeMap_fst_assoc]
    have hf : f ≫ pullback.fst q a = pullback.fst (r ≫ q) a ≫ r := baseChangeMap_fst rfl a
    rw [hf, Category.assoc]
  · exact baseChangeMap_snd w b

private theorem isPullback_whiskerRight_fst {S A T : SSet.{u}} (a : A ⟶ S) :
    IsPullback (a ▷ T) (fst A T) (fst S T) a := by
  apply IsPullback.mk' (CartesianMonoidalCategory.whiskerRight_fst a T)
  · intro U f g h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · exact h₂
    · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd] using
        congrArg (· ≫ snd S T) h₁
  · intro U f g h
    refine ⟨lift g (f ≫ snd S T), ?_, CartesianMonoidalCategory.lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, h]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]

private theorem isPullback_whiskerLeft_snd {A T B : SSet.{u}} (b : B ⟶ T) :
    IsPullback (A ◁ b) (snd A B) (snd A T) b := by
  apply IsPullback.mk' (CartesianMonoidalCategory.whiskerLeft_snd A b)
  · intro U f g h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] using
        congrArg (· ≫ fst A T) h₁
    · exact h₂
  · intro U f g h
    refine ⟨lift (f ≫ fst A T) g, ?_, CartesianMonoidalCategory.lift_snd _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, h]

/-- A comparison over a product is a categorical equivalence if it is one on every
pullback along a pair of simplices. This is the reduction used in HTT Proposition 2.4.7.6. -/
theorem categoricalEquivalence_of_productSimplexTests {X Y S T : SSet.{u}}
    (r : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (h : ∀ (m n : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ S) (b : (Δ[n] : SSet.{u}) ⟶ T),
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := r) (p := r ≫ q) rfl (a ⊗ₘ b))) :
    SimplicialMap.IsCategoricalEquivalence r := by
  apply categoricalEquivalence_of_baseChangeMap_simplex_tests r (q ≫ fst S T)
  intro m a
  let A : SSet.{u} := Δ[m]
  let α := a ▷ T
  let r' := baseChangeMap (r := r) (p := r ≫ q) rfl α
  let q' := pullback.snd q α
  have hw : r' ≫ q' = pullback.snd (r ≫ q) α := baseChangeMap_snd rfl α
  apply (categoricalEquivalence_baseChangeMap_iff_of_projection_pullback r q
    (isPullback_whiskerRight_fst (T := T) a)).1
  change SimplicialMap.IsCategoricalEquivalence r'
  apply categoricalEquivalence_of_baseChangeMap_simplex_tests r' (q' ≫ snd A T)
  intro n b
  let β := A ◁ b
  apply (categoricalEquivalence_baseChangeMap_iff_of_projection_pullback r' q'
    (isPullback_whiskerLeft_snd (A := A) b)).1
  have hc : β ≫ α = a ⊗ₘ b := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [β, α, A, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc, CartesianMonoidalCategory.tensorHom_fst]
    · simp only [β, α, A, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.tensorHom_snd]
  apply (categoricalEquivalence_iteratedBaseChange_iff r q α β hw).2
  rw [hc]
  exact h m n a b

end HigherToposTheory
