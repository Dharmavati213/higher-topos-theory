module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.CovariantModelCategory
public import Mathlib.CategoryTheory.Comma.Over.Pullback

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences

/-!
# Base change of covariant model categories

[HTT Proposition 2.1.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=89)
uses the pushout of the base inclusion in a relative left cone. Gluing along
the monic base inclusions proves that actual slice postcomposition preserves
covariant equivalences. With strict pullback as its right adjoint, it is
therefore left Quillen for the covariant model structures.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S T X : SSet.{u}}

/-- Changing the base of a relative left cone acts by `j` on the base and by
the identity on the absolute cone of its source. -/
def simplicialRelativeLeftConePostcompose (f : X ⟶ S) (j : S ⟶ T) :
    simplicialRelativeLeftCone f ⟶ simplicialRelativeLeftCone (f ≫ j) :=
  pushout.desc (simplicialRelativeLeftConeLeg (f ≫ j))
    (j ≫ simplicialRelativeLeftConeBase (f ≫ j))
    (by rw [← Category.assoc, pushout.condition])

@[reassoc (attr := simp)]
theorem simplicialRelativeLeftConeLeg_postcompose (f : X ⟶ S) (j : S ⟶ T) :
    simplicialRelativeLeftConeLeg f ≫ simplicialRelativeLeftConePostcompose f j =
      simplicialRelativeLeftConeLeg (f ≫ j) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem simplicialRelativeLeftConeBase_postcompose (f : X ⟶ S) (j : S ⟶ T) :
    simplicialRelativeLeftConeBase f ≫ simplicialRelativeLeftConePostcompose f j =
      j ≫ simplicialRelativeLeftConeBase (f ≫ j) :=
  pushout.inr_desc _ _ _

/-- The new relative cone is the pushout of the original base inclusion along
the given change of base. -/
theorem isPushout_simplicialRelativeLeftConePostcompose (f : X ⟶ S) (j : S ⟶ T) :
    IsPushout (simplicialRelativeLeftConeBase f) j
      (simplicialRelativeLeftConePostcompose f j) (simplicialRelativeLeftConeBase (f ≫ j)) := by
  have h := (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) (f ≫ j)).flip
  change IsPushout (f ≫ j) (simplicialJoinInr (Δ[0] : SSet.{u}) X)
    (simplicialRelativeLeftConeBase (f ≫ j)) (simplicialRelativeLeftConeLeg (f ≫ j)) at h
  rw [← simplicialRelativeLeftConeLeg_postcompose f j] at h
  exact (h.of_left (simplicialRelativeLeftConeBase_postcompose f j).symm
    (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) f).flip).flip

/-- The cone comparison commutes with the maps induced by maps of slice objects. -/
theorem simplicialRelativeLeftConePostcompose_naturality (j : S ⟶ T) {P Q : Over S} (f : P ⟶ Q) :
    (simplicialRelativeLeftConeFunctor S).map f ≫ simplicialRelativeLeftConePostcompose Q.hom j =
      simplicialRelativeLeftConePostcompose P.hom j ≫
        (simplicialRelativeLeftConeFunctor T).map ((Over.map j).map f) := by
  let v := simplicialRelativeLeftConeMap f.left f.w
  let w := simplicialRelativeLeftConeMap f.left (g := Q.hom ≫ j) (f := P.hom ≫ j)
    (by rw [← Category.assoc, f.w])
  change v ≫ simplicialRelativeLeftConePostcompose Q.hom j = simplicialRelativeLeftConePostcompose P.hom j ≫ w
  apply (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) P.left) P.hom).hom_ext
  · change simplicialRelativeLeftConeLeg P.hom ≫ _ = simplicialRelativeLeftConeLeg P.hom ≫ _
    dsimp only [v, w]
    rw [simplicialRelativeLeftConeLeg_map_assoc, simplicialRelativeLeftConeLeg_postcompose,
      simplicialRelativeLeftConeLeg_postcompose_assoc, simplicialRelativeLeftConeLeg_map]
  · change simplicialRelativeLeftConeBase P.hom ≫ _ = simplicialRelativeLeftConeBase P.hom ≫ _
    dsimp only [v, w]
    rw [simplicialRelativeLeftConeBase_map_assoc, simplicialRelativeLeftConeBase_postcompose,
      simplicialRelativeLeftConeBase_postcompose_assoc, simplicialRelativeLeftConeBase_map]

/-- Slice postcomposition along any base map preserves the printed covariant
equivalences. -/
theorem covariantHEquivalences_over_map (j : S ⟶ T) {P Q : Over S} (f : P ⟶ Q)
    (hf : covariantHEquivalences S f) : covariantHEquivalences T ((Over.map j).map f) := by
  rw [covariantHEquivalences_iff] at hf ⊢
  let v := simplicialRelativeLeftConeMap f.left f.w
  let w := simplicialRelativeLeftConeMap f.left (g := Q.hom ≫ j) (f := P.hom ≫ j)
    (by rw [← Category.assoc, f.w])
  let hP := isPushout_simplicialRelativeLeftConePostcompose P.hom j
  let hQ := isPushout_simplicialRelativeLeftConePostcompose Q.hom j
  let : Mono (simplicialRelativeLeftConeBase P.hom) := mono_simplicialRelativeLeftConeBase _
  let : Mono (simplicialRelativeLeftConeBase Q.hom) := mono_simplicialRelativeLeftConeBase _
  have e₁ : simplicialRelativeLeftConeBase P.hom ≫ v = 𝟙 S ≫ simplicialRelativeLeftConeBase Q.hom := by
    dsimp only [v]
    rw [simplicialRelativeLeftConeBase_map, Category.id_comp]
  have e₂ : j ≫ 𝟙 T = 𝟙 S ≫ j := by simp
  let c := pushout.map (simplicialRelativeLeftConeBase P.hom) j
    (simplicialRelativeLeftConeBase Q.hom) j v (𝟙 T) (𝟙 S) e₁ e₂
  have hc : SSet.categoricalEquivalences c :=
    SSet.categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _ e₁ e₂
      (SSet.categoricalEquivalences.of_isIso _) hf.categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)
  have hNat : v ≫ simplicialRelativeLeftConePostcompose Q.hom j =
      simplicialRelativeLeftConePostcompose P.hom j ≫ w :=
    simplicialRelativeLeftConePostcompose_naturality j f
  have he : hP.isoPushout.hom ≫ c = w ≫ hQ.isoPushout.hom := by
    apply hP.hom_ext
    · rw [hP.inl_isoPushout_hom_assoc, ← Category.assoc _ w,
        ← hNat, Category.assoc, hQ.inl_isoPushout_hom]
      exact pushout.inl_desc _ _ _
    · rw [hP.inr_isoPushout_hom_assoc]
      rw [show simplicialRelativeLeftConeBase (P.hom ≫ j) ≫ w ≫ hQ.isoPushout.hom =
        simplicialRelativeLeftConeBase (Q.hom ≫ j) ≫ hQ.isoPushout.hom from
          simplicialRelativeLeftConeBase_map_assoc _ _ _, hQ.inr_isoPushout_hom]
      exact (pushout.inr_desc _ _ _ : pushout.inr _ _ ≫ c = 𝟙 T ≫ _).trans (Category.id_comp _)
  change SimplicialMap.IsCategoricalEquivalence w
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences w
  apply SSet.categoricalEquivalences.of_postcomp w hQ.isoPushout.hom
    (SSet.categoricalEquivalences.of_isIso _)
  rw [← he]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hc

/-- **HTT Proposition 2.1.4.10.** Slice postcomposition and strict pullback
form a Quillen adjunction for the covariant model structures. -/
theorem isQuillenAdjunction_covariantBaseChange (j : S ⟶ T)
    [ModelCategory (Over S)] [ModelCategory (Over T)]
    (hC : cofibrations (Over S) = covariantCofibrations S)
    (hW : weakEquivalences (Over S) = covariantHEquivalences S)
    (hC' : cofibrations (Over T) = covariantCofibrations T)
    (hW' : weakEquivalences (Over T) = covariantHEquivalences T) :
    IsQuillenAdjunction (Over.mapPullbackAdj j) where
  map_cofibration _ _ f hf := by
    rw [hC] at hf
    rw [hC']
    simpa only [covariantCofibrations_iff, Over.map_map_left] using hf
  map_trivialCofibration _ _ f hf := by
    rw [trivialCofibrations, hC, hW] at hf
    rw [trivialCofibrations, hC', hW']
    exact ⟨by simpa only [covariantCofibrations_iff, Over.map_map_left] using hf.1,
      covariantHEquivalences_over_map j f hf.2⟩

/-- The covariant model structures realize the base-change Quillen adjunction
for every map of simplicial sets. -/
theorem exists_covariantQuillenAdjunction (j : S ⟶ T) :
    ∃ (M : ModelCategory (Over S)) (N : ModelCategory (Over T)), letI := M; letI := N
      cofibrations (Over S) = covariantCofibrations S ∧
      weakEquivalences (Over S) = covariantHEquivalences S ∧
      fibrations (Over S) = covariantHFibrations S ∧
      cofibrations (Over T) = covariantCofibrations T ∧
      weakEquivalences (Over T) = covariantHEquivalences T ∧
      fibrations (Over T) = covariantHFibrations T ∧
      IsQuillenAdjunction (Over.mapPullbackAdj j) := by
  obtain ⟨M, _, _, hC, hW, hF, _, _⟩ := exists_covariantModelCategory S
  obtain ⟨N, _, _, hC', hW', hF', _, _⟩ := exists_covariantModelCategory T
  let := M
  let := N
  exact ⟨M, N, hC, hW, hF, hC', hW', hF', isQuillenAdjunction_covariantBaseChange j hC hW hC' hW'⟩

end

end HigherToposTheory
