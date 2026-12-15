/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Adapted from Keima Akasaka's `SimplicialJoinMonomorphisms.lean`
in lean-formalizations at revision 4b62365a2b2130cb92820c178226c23c0a58192f.
The Book adaptation uses the Book cut blocks and degreewise join.
See LICENSES/lean-formalizations-Apache-2.0.txt.
`simplicialJoin_vertex_mem_range` and its private helpers are not adapted from that module.
-/
module

public import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all HigherToposTheory.Chapter1.SimplicialJoinDegreewise
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import all LeanFormalizations.Quasicategories.JoinCutIndex

/-!
# Images of simplicial join maps

In a cut of the degreewise join formula from HTT Definition 1.2.8.1,
the image is the product of the two augmented images. This implies
that joining monomorphisms gives a monomorphism, and that every vertex
of a join comes from one of its two factors.

The Book statements directly reuse [Keima Akasaka's companion module](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SimplicialJoinMonomorphisms.lean)
under the Apache-2.0 option of its license.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- A simplex of the joined image has both coordinates in their augmented images. -/
theorem simplicialJoin_map_mem_range_iff {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (d : SimplexCategoryᵒᵖ) (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (p : simplicialJoinCutTerms X' Y' d k) :
    simplicialJoinDegreeEquiv X' Y' d ⟨k, p⟩ ∈
        Set.range ((simplicialJoinBifunctor.map (f ×ₘ g)).app d) ↔
      let B := augmentedOrdinalCutBlocks (WithInitial.of d.unop) k
      p.1 ∈ Set.range ((terminalAugmentation.map f).app (op B.1)) ∧
        p.2 ∈ Set.range ((terminalAugmentation.map g).app (op B.2)) := by
  exact LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff f g d k p

/-- The simplicial join of two monomorphisms is a monomorphism. -/
theorem simplicialJoin_map_mono {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono f] [Mono g] : Mono (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  exact LeanFormalizations.Quasicategories.simplicialJoin_map_mono f g

private theorem terminalAugmentation_mem_range_id (Y : SSet.{u}) (a : AugmentedSimplexCategoryᵒᵖ)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj Y).obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (𝟙 Y)).app a) :=
  ⟨z, by rw [CategoryTheory.Functor.map_id]; rfl⟩

private theorem terminalAugmentation_mem_range_of_eq_star {X X' : SSet.{u}} (f : X ⟶ X')
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op WithInitial.star)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X').obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map f).app a) := by
  subst ha
  exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩

open Limits in
/-- Every vertex of a join comes from one of its two factors. -/
theorem simplicialJoin_vertex_mem_range (K Y : SSet.{u})
    (z : (simplicialJoin K Y) _⦋0⦌) :
    z ∈ Set.range ((simplicialJoinInl K Y).app (op ⦋0⦌)) ∨
      z ∈ Set.range ((simplicialJoinInr K Y).app (op ⦋0⦌)) := by
  obtain ⟨⟨c, w⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Y (op ⦋0⦌)).surjective z
  let E := ⊥_ SSet.{u}
  fin_cases c
  · right
    have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
      (initial.to K) (𝟙 Y) (op ⦋0⦌) 0 w).2
      ⟨terminalAugmentation_mem_range_of_eq_star _
          ((congrArg Prod.fst (LeanFormalizations.Quasicategories.joinCutObject_left _ _)).trans
            rfl) w.1,
        terminalAugmentation_mem_range_id Y _ w.2⟩
    obtain ⟨a, ha⟩ := hmem
    let : IsIso (simplicialJoinInr E Y) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
    refine ⟨(inv (simplicialJoinInr E Y)).app (op ⦋0⦌) a, ?_⟩
    have h := simplicialJoinInr_naturality (initial.to K) (𝟙 Y)
    rw [Category.id_comp] at h
    have h' : inv (simplicialJoinInr E Y) ≫ simplicialJoinInr K Y =
        simplicialJoinBifunctor.map (initial.to K ×ₘ 𝟙 Y) := by
      rw [← h, IsIso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom (congr_app h' (op ⦋0⦌)) a).trans ha
  · left
    have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
      (𝟙 K) (initial.to Y) (op ⦋0⦌) 1 w).2
      ⟨terminalAugmentation_mem_range_id K _ w.1,
        terminalAugmentation_mem_range_of_eq_star _
          ((congrArg Prod.snd (LeanFormalizations.Quasicategories.joinCutObject_left _ _)).trans
            rfl) w.2⟩
    obtain ⟨a, ha⟩ := hmem
    let : IsIso (simplicialJoinInl K E) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial K
    refine ⟨(inv (simplicialJoinInl K E)).app (op ⦋0⦌) a, ?_⟩
    have h := simplicialJoinInl_naturality (𝟙 K) (initial.to Y)
    rw [Category.id_comp] at h
    have h' : inv (simplicialJoinInl K E) ≫ simplicialJoinInl K Y =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ initial.to Y) := by
      rw [← h, IsIso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom (congr_app h' (op ⦋0⦌)) a).trans ha

end HigherToposTheory
