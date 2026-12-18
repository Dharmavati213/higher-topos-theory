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

end HigherToposTheory
