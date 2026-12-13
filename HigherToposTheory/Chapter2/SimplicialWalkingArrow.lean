/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import LeanFormalizations.Quasicategories.MarkedEnrichedFunctor

/-!
# The simplicial category with a prescribed forward Hom

For a simplicial set `K`, the category `[1]_K` in HTT Appendix A.3.2
has two objects, `K` as the forward Hom, the unit as both endomorphism
Homs, and the initial simplicial set as the reverse Hom. Enriched functors
from this category with specified object images are exactly maps from `K`
to the corresponding target Hom.

Adapted from Keima Akasaka's [shared Lean #584](https://github.com/higher-category-formalization/lean-formalizations/blob/69945f0054ff6abe9c382bcc11e832c23192067b/LeanFormalizations/Quasicategories/SimplicialWalkingArrow.lean)
under the Apache-2.0 option in the original-work license. The construction
uses the Book namespace with its fixed shared dependency and represents
the two objects by `ULift Bool`. See
`LICENSES/lean-formalizations-Apache-2.0.txt`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

/-- The two distinct objects of the simplicial category with forward Hom `K`. -/
@[expose] def SimplicialWalkingArrow (_K : SSet.{u}) : Type u := ULift.{u} Bool

namespace SimplicialWalkingArrow

/-- The source of the prescribed forward Hom. -/
abbrev source (K : SSet.{u}) : SimplicialWalkingArrow K := ⟨false⟩

/-- The target of the prescribed forward Hom. -/
abbrev target (K : SSet.{u}) : SimplicialWalkingArrow K := ⟨true⟩

noncomputable section

private abbrev empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)

private theorem empty_elim {d : SimplexCategoryᵒᵖ} (x : empty.{u}.obj d) : False :=
  x.property

/-- The four Hom simplicial sets of `[1]_K`. -/
@[expose] def hom (K : SSet.{u}) : SimplicialWalkingArrow K → SimplicialWalkingArrow K → SSet.{u}
  | ⟨false⟩, ⟨false⟩ => 𝟙_ SSet.{u}
  | ⟨false⟩, ⟨true⟩ => K
  | ⟨true⟩, ⟨false⟩ => (⊥ : (𝟙_ SSet.{u}).Subcomplex)
  | ⟨true⟩, ⟨true⟩ => 𝟙_ SSet.{u}

/-- Composition on the forward Hom removes an identity factor. Reverse Homs are initial. -/
@[expose] def composition {K : SSet.{u}} :
    ∀ a b c : SimplicialWalkingArrow K, (hom K a b ⊗ hom K b c) ⟶ hom K a c
  | ⟨false⟩, ⟨false⟩, ⟨false⟩ => fst _ _
  | ⟨false⟩, ⟨false⟩, ⟨true⟩ => snd _ _
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ => toUnit _
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ => fst _ _
  | ⟨true⟩, ⟨false⟩, ⟨false⟩ => fst _ _
  | ⟨true⟩, ⟨false⟩, ⟨true⟩ => toUnit _
  | ⟨true⟩, ⟨true⟩, ⟨false⟩ => snd _ _
  | ⟨true⟩, ⟨true⟩, ⟨true⟩ => fst _ _

instance enrichedCategory (K : SSet.{u}) : EnrichedCategory SSet.{u} (SimplicialWalkingArrow K) where
  Hom := hom K
  id
    | ⟨false⟩ => 𝟙 _
    | ⟨true⟩ => 𝟙 _
  comp := composition
  id_comp := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;>
      apply NatTrans.ext <;> funext d <;> apply ConcreteCategory.hom_ext <;> intro x
    all_goals rfl
  comp_id := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;>
      apply NatTrans.ext <;> funext d <;> apply ConcreteCategory.hom_ext <;> intro x
    all_goals rfl
  assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
    cases a <;> cases b <;> cases c <;> cases d
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, h⟩
    all_goals first
      | rfl
      | exact (empty_elim f).elim
      | exact (empty_elim g).elim

/-- The two-object simplicial category `[1]_K`. -/
abbrev asSCat (K : SSet.{u}) : SCat.{u} := EnrichedCat.of SSet.{u} (SimplicialWalkingArrow K)

/-- The first and second objects exhibit the two-object enriched shape of `[1]_K`. -/
theorem markedShape (K : SSet.{u}) : EnrichedMarkedShape (A := asSCat K) (source K) (target K) where
  distinct := by intro h; cases h
  cover := by
    rintro ⟨a⟩
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  endo := by
    rintro ⟨a⟩ d
    cases a <;> exact inferInstanceAs (Subsingleton PUnit)
  back d := ⟨fun a ↦ empty_elim a⟩

/-- Marked enriched functors out of `[1]_K` are classified by maps from `K` to the marked Hom. -/
@[expose] def markedFunctorEquiv (K : SSet.{u}) {C : SCat.{u}} (x y : C) :
    MarkedEnrichedFunctor (A := asSCat K) (source K) (target K) x y ≃ (K ⟶ (x ⟶[SSet.{u}] y)) :=
  (markedShape K).functorEquiv x y

/-- The classification evaluates the original Hom map with both specified endpoints. -/
theorem markedFunctorEquiv_apply (K : SSet.{u}) {C : SCat.{u}} (x y : C)
    (F : MarkedEnrichedFunctor (A := asSCat K) (source K) (target K) x y) :
    markedFunctorEquiv K x y F = homMap F.val F.property.1 F.property.2 := rfl


end
end SimplicialWalkingArrow
end HigherToposTheory
