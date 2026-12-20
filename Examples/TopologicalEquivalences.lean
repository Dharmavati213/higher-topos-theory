module

import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import HigherToposTheory.Chapter1.TopologicalEquivalences
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Category.ULift

/-!
A discrete enrichment contrasts with the monoid [0, 1] of Remark 1.1.3.7: there a point is an
equivalence exactly when the original arrow is an isomorphism. The identity functor of the
discrete enrichment of a three-element chain passes the concrete test of Definition 1.1.3.6,
and an equivalence of topological categories is bijective on the path components of each hom
space.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory

namespace TopologicalEquivalencesExamples

noncomputable section

/-- In a discretely enriched category, the equivalences are the isomorphisms. -/
example {C : Type 1} [Category.{0} C] {x y : C} (f : x ⟶ y) :
    IsMorphismEquivalence (C := discreteTopologicalCategory C) (x := x) (y := y) f ↔ IsIso f := by
  change IsIso (classOf (C := discreteTopologicalCategory C) (x := x) (y := y) f) ↔ IsIso f
  rw [← discreteHomotopyCategoryEquivalence_functor_map]
  exact isIso_iff_of_reflects_iso f (discreteHomotopyCategoryEquivalence C).functor

attribute [local instance] CategoryTheory.uliftCategory

private abbrev Objects := ULift.{1} (Fin 3)

private abbrev T : TopologicalCategory.{0, 1} := discreteTopologicalCategory Objects

/-- Both conditions of the concrete test hold for the identity of the discrete chain. -/
example : IsGeometricEquivalence (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{0} T) :=
  (isGeometricEquivalence_iff_weakHomotopyEquivalence _).2
    ⟨fun x y ↦ isWeakHomotopyEquivalence_id (homSpace (C := T) x y),
      fun d ↦ ⟨d, ⟨Iso.refl _⟩⟩⟩

/-- An equivalence induces bijections on path components of every hom space. -/
example {C : TopologicalCategory.{0, 0}} {D : TopologicalCategory.{0, 0}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} C D) (hF : IsGeometricEquivalence F)
    (x y : C) : Function.Bijective (zerothHomotopyMap (cgContinuousMap (F.map x y))) :=
  ((isGeometricEquivalence_iff_weakHomotopyEquivalence F).1 hF).1 x y |>.1

end

end TopologicalEquivalencesExamples
