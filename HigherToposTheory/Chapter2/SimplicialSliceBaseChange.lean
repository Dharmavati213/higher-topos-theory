/-
Copyright (c) 2026 The higher-topos-theory contributors.
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

These proofs are shared with Chapter4/RelativeFatJoin.lean.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Base change of simplicial slices

Pullback commutes with parameter products and with pushouts along
monomorphisms. The relative fat join and the mapping cylinder use the same
comparisons.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialSliceBaseChange

noncomputable section

variable {S T : SSet.{u}} (g : T ⟶ S)

/-- Pullback of a simplicial object over a base commutes with tensoring by a fixed parameter. -/
@[expose]
def pullbackTensorIso {P : SSet.{u}} (p : P ⟶ S) (I : SSet.{u}) :
    pullback p g ⊗ I ≅ pullback (fst P I ≫ p) g where
  hom := pullback.lift
    (pullback.fst p g ▷ I) (fst _ _ ≫ pullback.snd p g)
    (by rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, Category.assoc, pullback.condition (f := p) (g := g)])
  inv := lift (pullback.lift (pullback.fst _ _ ≫ fst P I) (pullback.snd _ _)
    (by simpa [Category.assoc] using pullback.condition (f := fst P I ≫ p) (g := g)))
      (pullback.fst _ _ ≫ snd P I)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

private theorem baseChangeMap_pullback {A B : Over S} (f : A ⟶ B) :
    IsPullback ((Over.pullback g).map f).left (pullback.fst A.hom g) (pullback.fst B.hom g) f.left := by
  apply IsPullback.of_right (h₁₂ := pullback.snd B.hom g) (v₁₃ := g) (h₂₂ := B.hom)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback A.hom g).flip
  · simp only [Over.pullback_map_left, pullback.lift_fst]
  · exact (IsPullback.of_hasPullback B.hom g).flip

/-- Pullback sends a simplicial slice pushout along a monomorphism to a pushout. -/
theorem isPushout_pullback_map_of_mono {A B C D : Over S} {f : A ⟶ B} {k : A ⟶ C}
    {l : B ⟶ D} {r : C ⟶ D} [Mono f.left] (h : IsPushout f.left k.left l.left r.left) :
    IsPushout ((Over.pullback g).map f).left ((Over.pullback g).map k).left
      ((Over.pullback g).map l).left ((Over.pullback g).map r).left := by
  have hf := baseChangeMap_pullback g f
  have hk := baseChangeMap_pullback g k
  have hl := baseChangeMap_pullback g l
  have hr := baseChangeMap_pullback g r
  have eq : f ≫ l = k ≫ r := Over.OverMorphism.ext h.w
  have top : CommSq ((Over.pullback g).map f).left ((Over.pullback g).map k).left
      ((Over.pullback g).map l).left ((Over.pullback g).map r).left :=
    ⟨by rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, eq]⟩
  exact (Adhesive.van_kampen h _ _ _ _ _ _ _ _ hf hk hl.toCommSq hr.toCommSq top).2 ⟨hl, hr⟩

end

end HigherToposTheory.SimplicialSliceBaseChange
