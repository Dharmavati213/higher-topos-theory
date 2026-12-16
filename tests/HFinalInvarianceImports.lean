module
import HigherToposTheory.Chapter2.HFinalInvariance

/-!
Narrow-import API checks for HTT Remark 1.2.12.2 and its initial form. Run with
`lake env lean -DwarningAsError=true tests/HFinalInvarianceImports.lean` after building the
Book. This file is itself a module, so it sees only what `HFinalInvariance` exports.
-/

open CategoryTheory Limits Opposite MonoidalCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u v w

namespace HFinalInvarianceImportTests

noncomputable section

/-! (a) Enriched categories over an arbitrary monoidal base. -/

example {V : Type v} [Category.{w} V] [MonoidalCategory V] {C D : Type u}
    [EnrichedCategory V C] [EnrichedCategory V D] {F : EnrichedFunctor V C D}
    (hF : EnrichedEquivalence.IsEquivalence F) (c : C) :
    (IsEnrichedFinal V (F.obj c) ↔ IsEnrichedFinal V c) ∧
      (IsEnrichedInitial V (F.obj c) ↔ IsEnrichedInitial V c) :=
  ⟨isEnrichedFinal_iff_of_isEquivalence hF c, isEnrichedInitial_iff_of_isEquivalence hF c⟩

example {V : Type v} [Category.{w} V] [MonoidalCategory V] {C : Type u}
    [EnrichedCategory V C] {c c' : C} (e : ForgetEnrichment.of V c ≅ ForgetEnrichment.of V c') :
    (IsEnrichedFinal V c ↔ IsEnrichedFinal V c') ∧
      (IsEnrichedInitial V c ↔ IsEnrichedInitial V c') :=
  ⟨isEnrichedFinal_iff_of_iso e, isEnrichedInitial_iff_of_iso e⟩

-- Change of base along an equivalence of monoidal categories.
example {V W : Type v} [Category.{w} V] [MonoidalCategory V] [Category.{w} W]
    [MonoidalCategory W] (Φ : V ⥤ W) [Φ.LaxMonoidal] [Φ.IsEquivalence] {C : Type u}
    [EnrichedCategory V C] (c : C) :
    (IsEnrichedFinal W (C := TransportEnrichment Φ C) c ↔ IsEnrichedFinal V c) ∧
      (IsEnrichedInitial W (C := TransportEnrichment Φ C) c ↔ IsEnrichedInitial V c) :=
  ⟨isEnrichedFinal_transport_iff Φ c, isEnrichedInitial_transport_iff Φ c⟩

-- The two presentations of H are compared along such an equivalence.
example (C : TopologicalCategory.{u, v}) (x : C) :
    IsEnrichedFinal SimplicialGeometricHomotopyCategory.{u}
        (C := TransportEnrichment cgSingularOnHomotopyCategory (geometricHomotopyEnrichment C)) x ↔
      TopologicalCategory.IsHFinal x :=
  isEnrichedFinal_transport_iff cgSingularOnHomotopyCategory (C := geometricHomotopyEnrichment C) x

/-! (b) Topological categories. -/

example {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    {F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D}
    (hF : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F)) (x : C) :
    (TopologicalCategory.IsHFinal (F.obj x) ↔ TopologicalCategory.IsHFinal x) ∧
      (TopologicalCategory.IsHInitial (F.obj x) ↔ TopologicalCategory.IsHInitial x) :=
  ⟨TopologicalCategory.isHFinal_iff_of_isGeometricEquivalence hF x,
    TopologicalCategory.isHInitial_iff_of_isGeometricEquivalence hF x⟩

example {C : TopologicalCategory.{u, v}} {x y : C}
    (e : TopologicalCategory.toHo x ≅ TopologicalCategory.toHo y) :
    (TopologicalCategory.IsHFinal x ↔ TopologicalCategory.IsHFinal y) ∧
      (TopologicalCategory.IsHInitial x ↔ TopologicalCategory.IsHInitial y) :=
  ⟨TopologicalCategory.isHFinal_iff_of_homotopyCategoryIso e,
    TopologicalCategory.isHInitial_iff_of_homotopyCategoryIso e⟩

-- The public comparison keeps the objects.
example (C : TopologicalCategory.{u, v}) (x : C) :
    (TopologicalCategory.compareComponents C).obj (TopologicalCategory.toHo x) =
      ForgetEnrichment.of GeometricHomotopyCategory.{u} (C := geometricHomotopyEnrichment C) x :=
  rfl

example {C : TopologicalCategory.{u, v}} (x : C) :
    (TopologicalCategory.IsHFinal x ↔ IsHFinal (C := singularEnrichment C) x) ∧
      (TopologicalCategory.IsHInitial x ↔ IsHInitial (C := singularEnrichment C) x) :=
  ⟨TopologicalCategory.isHFinal_iff_singular x, TopologicalCategory.isHInitial_iff_singular x⟩

/-! (c) Simplicial categories. -/

example {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    {F : EnrichedFunctor SSet.{u} C D} (hF : SimplicialFunctor.IsGeometricEquivalence F)
    (x : C) :
    (IsHFinal (F.obj x) ↔ IsHFinal x) ∧ (IsHInitial (F.obj x) ↔ IsHInitial x) :=
  ⟨isHFinal_iff_of_isGeometricEquivalence hF x, isHInitial_iff_of_isGeometricEquivalence hF x⟩

example {C : Type v} [EnrichedCategory SSet.{u} C] {x y : C} (e : of.{u} x ≅ of.{u} y) :
    (IsHFinal x ↔ IsHFinal y) ∧ (IsHInitial x ↔ IsHInitial y) :=
  ⟨isHFinal_iff_of_componentIso e, isHInitial_iff_of_componentIso e⟩

example {C : Type v} [EnrichedCategory SSet.{u} C] (x : C) :
    (IsHFinal x ↔ TopologicalCategory.IsHFinal (C := cgRealizationEnrichment C) x) ∧
      (IsHInitial x ↔ TopologicalCategory.IsHInitial (C := cgRealizationEnrichment C) x) :=
  ⟨isHFinal_iff_realization x, isHInitial_iff_realization x⟩

/-! (d) Simplicial sets. -/

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (y : X _⦋0⦌) :
    (SimplicialMap.IsHFinal (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHFinal y) ∧
      (SimplicialMap.IsHInitial (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHInitial y) :=
  ⟨SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hf y,
    SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hf y⟩

example {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    (SimplicialMap.IsHFinal x ↔ SimplicialMap.IsHFinal y) ∧
      (SimplicialMap.IsHInitial x ↔ SimplicialMap.IsHInitial y) :=
  ⟨SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e,
    SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e⟩

-- Passing to C[X] is the definition.
example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ IsHFinal (C := coherentRealization.obj X)
      (vertex coherentRealization coherentRealizationObjectsIso y) :=
  Iff.rfl

example {X : SSet.{u}} (y : X _⦋0⦌) :
    (SimplicialMap.IsHFinal y ↔ IsHFinal (C := coherentRealization.obj X)
        (vertex coherentRealization coherentRealizationObjectsIso y)) ∧
      (SimplicialMap.IsHInitial y ↔ IsHInitial (C := coherentRealization.obj X)
        (vertex coherentRealization coherentRealizationObjectsIso y)) :=
  ⟨SimplicialMap.isHFinal_iff_simplicial y, SimplicialMap.isHInitial_iff_simplicial y⟩

example {X : SSet.{u}} (y : X _⦋0⦌) :
    (SimplicialMap.IsHFinal y ↔ TopologicalCategory.IsHFinal
        (C := cgRealizationEnrichment (coherentRealization.obj X))
        (vertex coherentRealization coherentRealizationObjectsIso y)) ∧
      (SimplicialMap.IsHInitial y ↔ TopologicalCategory.IsHInitial
        (C := cgRealizationEnrichment (coherentRealization.obj X))
        (vertex coherentRealization coherentRealizationObjectsIso y)) :=
  ⟨SimplicialMap.isHFinal_iff_topological y, SimplicialMap.isHInitial_iff_topological y⟩

-- Joyal equivalences, given the map of Proposition 2.2.4.1 on every quasicategory.
example (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} {f : X ⟶ Y} (hf : categoricalEquivalences f) (y : X _⦋0⦌) :
    (SimplicialMap.IsHFinal (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHFinal y) ∧
      (SimplicialMap.IsHInitial (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHInitial y) :=
  ⟨SimplicialMap.isHFinal_iff_of_categoricalEquivalences_of_rightMappingComparison H hf y,
    SimplicialMap.isHInitial_iff_of_categoricalEquivalences_of_rightMappingComparison H hf y⟩

end

end HFinalInvarianceImportTests

#print axioms HigherToposTheory.TopologicalCategory.compareComponents
#print axioms HigherToposTheory.isEnrichedFinal_iff_of_iso
#print axioms HigherToposTheory.isEnrichedInitial_iff_of_iso
#print axioms HigherToposTheory.isEnrichedFinal_iff_of_isEquivalence
#print axioms HigherToposTheory.isEnrichedInitial_iff_of_isEquivalence
#print axioms HigherToposTheory.isEnrichedFinal_transport_iff
#print axioms HigherToposTheory.isEnrichedInitial_transport_iff
#print axioms HigherToposTheory.TopologicalCategory.isHFinal_iff_of_isGeometricEquivalence
#print axioms HigherToposTheory.TopologicalCategory.isHInitial_iff_of_isGeometricEquivalence
#print axioms HigherToposTheory.TopologicalCategory.isHFinal_iff_of_homotopyCategoryIso
#print axioms HigherToposTheory.TopologicalCategory.isHInitial_iff_of_homotopyCategoryIso
#print axioms HigherToposTheory.TopologicalCategory.isHFinal_iff_singular
#print axioms HigherToposTheory.TopologicalCategory.isHInitial_iff_singular
#print axioms HigherToposTheory.isHFinal_iff_of_isGeometricEquivalence
#print axioms HigherToposTheory.isHInitial_iff_of_isGeometricEquivalence
#print axioms HigherToposTheory.isHFinal_iff_of_componentIso
#print axioms HigherToposTheory.isHInitial_iff_of_componentIso
#print axioms HigherToposTheory.isHFinal_iff_realization
#print axioms HigherToposTheory.isHInitial_iff_realization
#print axioms HigherToposTheory.SimplicialMap.isHFinal_iff_simplicial
#print axioms HigherToposTheory.SimplicialMap.isHInitial_iff_simplicial
#print axioms HigherToposTheory.SimplicialMap.isHFinal_iff_topological
#print axioms HigherToposTheory.SimplicialMap.isHInitial_iff_topological
#print axioms HigherToposTheory.SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
#print axioms HigherToposTheory.SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
#print axioms HigherToposTheory.SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
#print axioms HigherToposTheory.SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
#print axioms
  HigherToposTheory.SimplicialMap.isHFinal_iff_of_categoricalEquivalences_of_rightMappingComparison
#print axioms
  HigherToposTheory.SimplicialMap.isHInitial_iff_of_categoricalEquivalences_of_rightMappingComparison
