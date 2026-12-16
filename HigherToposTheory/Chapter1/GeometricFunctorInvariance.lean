module

public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCriterion

/-!
# Invariance under equivalences in the same enrichment

[HTT Remark 1.2.10.2, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
asserts invariance of full faithfulness and essential surjectivity under equivalences.
In a fixed monoidal enrichment, the hom condition follows by cancellation and
conjugation along isomorphisms. The ordinary condition follows by transferring
isomorphisms that exhibit membership in the essential image.

The postcomposition case also gives two-out-of-three: if `E` and the composite of `F` with `E`
are equivalences, then so is `F` (`GeometricFunctorInvariance.isEquivalence_of_comp_right`, and
`TopologicalCategory.isGeometricEquivalence_of_comp_right` for the H-enrichment of topological
functors).
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory
open LeanFormalizations.Quasicategories

universe u v u₁ u₂ u₃

namespace HigherToposTheory
noncomputable section

namespace GeometricFunctorInvariance

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The identity enriched functor is an equivalence. -/
theorem isEquivalence_id (A : Type u₁) [EnrichedCategory V A] :
    EnrichedEquivalence.IsEquivalence (EnrichedFunctor.id V A) :=
  (EnrichedEquivalence.isEquivalence_iff _).2
    ⟨fun _ _ ↦ IsIso.id _, ⟨fun y ↦ ⟨y, ⟨Iso.refl _⟩⟩⟩⟩

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]

/-- Precomposition by an enriched equivalence preserves and reflects both predicates. -/
theorem precomp_iff (E : EnrichedFunctor V A B) (F : EnrichedFunctor V B C)
    (equivE : EnrichedEquivalence.IsEquivalence E) :
    (EnrichedEquivalence.FullyFaithful (E.comp V F) ↔ EnrichedEquivalence.FullyFaithful F) ∧
      ((E.comp V F).forget.EssSurj ↔ F.forget.EssSurj) := by
  obtain ⟨fullE, surjE⟩ := (EnrichedEquivalence.isEquivalence_iff E).1 equivE
  constructor
  · constructor
    · intro h x y
      obtain ⟨a, ⟨i⟩⟩ := surjE.mem_essImage (ForgetEnrichment.of V x)
      obtain ⟨b, ⟨j⟩⟩ := surjE.mem_essImage (ForgetEnrichment.of V y)
      have : IsIso (E.map a b) := fullE a b
      have fullF : IsIso (F.map (E.obj a) (E.obj b)) := (isIso_comp_left_iff _ _).1 (h a b)
      let targetIso : (F.obj (E.obj a) ⟶[V] F.obj (E.obj b)) ≅ (F.obj x ⟶[V] F.obj y) :=
        Iso.eHomCongr V (F.forget.mapIso i) (F.forget.mapIso j)
      have congr : (Iso.eHomCongr V i j).hom ≫ F.map x y =
          F.map (E.obj a) (E.obj b) ≫ targetIso.hom :=
        EnrichedEquivalence.map_congr F i j
      apply (isIso_comp_left_iff (Iso.eHomCongr V i j).hom _).1
      rw [congr]
      exact (isIso_comp_right_iff (F.map (E.obj a) (E.obj b)) targetIso.hom).2 fullF
    · intro h x y
      have : IsIso (E.map x y) := fullE x y
      have : IsIso (F.map (E.obj x) (E.obj y)) := h (E.obj x) (E.obj y)
      change IsIso (E.map x y ≫ F.map (E.obj x) (E.obj y))
      infer_instance
  · constructor
    · intro h
      constructor
      intro y
      obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage y
      exact ⟨E.forget.obj x, ⟨i⟩⟩
    · intro h
      constructor
      intro y
      obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage y
      obtain ⟨a, ⟨j⟩⟩ := surjE.mem_essImage x
      exact ⟨a, ⟨F.forget.mapIso j ≪≫ i⟩⟩

/-- Postcomposition by an enriched equivalence preserves and reflects both predicates. -/
theorem postcomp_iff (F : EnrichedFunctor V A B) (E : EnrichedFunctor V B C)
    (equivE : EnrichedEquivalence.IsEquivalence E) :
    (EnrichedEquivalence.FullyFaithful (F.comp V E) ↔ EnrichedEquivalence.FullyFaithful F) ∧
      ((F.comp V E).forget.EssSurj ↔ F.forget.EssSurj) := by
  obtain ⟨fullE, surjE⟩ := (EnrichedEquivalence.isEquivalence_iff E).1 equivE
  constructor
  · constructor
    · intro h x y
      have : IsIso (E.map (F.obj x) (F.obj y)) := fullE (F.obj x) (F.obj y)
      exact (isIso_comp_right_iff (F.map x y) (E.map (F.obj x) (F.obj y))).1 (h x y)
    · intro h x y
      have : IsIso (F.map x y) := h x y
      have : IsIso (E.map (F.obj x) (F.obj y)) := fullE (F.obj x) (F.obj y)
      change IsIso (F.map x y ≫ E.map (F.obj x) (F.obj y))
      infer_instance
  · constructor
    · intro h
      constructor
      intro y
      obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage (E.forget.obj y)
      exact ⟨x, ⟨(EnrichedEquivalence.forgetFullyFaithful E fullE).preimageIso i⟩⟩
    · intro h
      constructor
      intro y
      obtain ⟨b, ⟨i⟩⟩ := surjE.mem_essImage y
      obtain ⟨x, ⟨j⟩⟩ := h.mem_essImage b
      exact ⟨x, ⟨E.forget.mapIso j ≪≫ i⟩⟩

/-- Two-out-of-three for enriched equivalences: if `E` and `F.comp V E` are equivalences, then
so is `F`. -/
theorem isEquivalence_of_comp_right (F : EnrichedFunctor V A B) (E : EnrichedFunctor V B C)
    (equivE : EnrichedEquivalence.IsEquivalence E)
    (equivFE : EnrichedEquivalence.IsEquivalence (F.comp V E)) :
    EnrichedEquivalence.IsEquivalence F := by
  have h := postcomp_iff F E equivE
  obtain ⟨ff, es⟩ := (EnrichedEquivalence.isEquivalence_iff _).1 equivFE
  exact (EnrichedEquivalence.isEquivalence_iff F).2 ⟨h.1.1 ff, h.2.1 es⟩

end GeometricFunctorInvariance

namespace SimplicialFunctor

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B] [EnrichedCategory SSet.{u} C]

/-- Both simplicial functor predicates are invariant under precomposition by a geometric equivalence. -/
theorem precomp_geometricEquivalence_iff (E : EnrichedFunctor SSet.{u} A B)
    (F : EnrichedFunctor SSet.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor E)) :
    (IsFullyFaithful (E.comp SSet.{u} F) ↔ IsFullyFaithful F) ∧
      (IsEssentiallySurjective (E.comp SSet.{u} F) ↔ IsEssentiallySurjective F) := by
  have hcomp : simplicialGeometricHomotopyFunctor (E.comp SSet.{u} F) =
      (simplicialGeometricHomotopyFunctor E).comp _ (simplicialGeometricHomotopyFunctor F) :=
    enrichedFunctorTransport_comp _ E F
  simpa only [isFullyFaithful_iff_geometric, isEssentiallySurjective_iff_geometric, hcomp] using
    GeometricFunctorInvariance.precomp_iff _ _ equivE

/-- Both simplicial functor predicates are invariant under postcomposition by a geometric equivalence. -/
theorem postcomp_geometricEquivalence_iff (F : EnrichedFunctor SSet.{u} A B)
    (E : EnrichedFunctor SSet.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor E)) :
    (IsFullyFaithful (F.comp SSet.{u} E) ↔ IsFullyFaithful F) ∧
      (IsEssentiallySurjective (F.comp SSet.{u} E) ↔ IsEssentiallySurjective F) := by
  have hcomp : simplicialGeometricHomotopyFunctor (F.comp SSet.{u} E) =
      (simplicialGeometricHomotopyFunctor F).comp _ (simplicialGeometricHomotopyFunctor E) :=
    enrichedFunctorTransport_comp _ F E
  simpa only [isFullyFaithful_iff_geometric, isEssentiallySurjective_iff_geometric, hcomp] using
    GeometricFunctorInvariance.postcomp_iff _ _ equivE

end SimplicialFunctor

namespace TopologicalCategory

/-- The identity functor of a topological category is an equivalence in the sense of HTT
Definition 1.1.3.6. -/
theorem isGeometricEquivalence_id (A : TopologicalCategory.{u, u₁}) :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} A)) := by
  have hid : geometricHomotopyFunctor (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} A) =
      EnrichedFunctor.id _ _ :=
    enrichedFunctorTransport_id _
  rw [hid]
  exact GeometricFunctorInvariance.isEquivalence_id _

variable {A : TopologicalCategory.{u, u₁}} {B : TopologicalCategory.{u, u₂}}
  {C : TopologicalCategory.{u, u₃}}

/-- Both topological functor predicates are invariant under precomposition by a geometric equivalence. -/
theorem precomp_geometricEquivalence_iff (E : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} A B)
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor E)) :
    (IsFullyFaithful (E.comp CompactlyGeneratedWeakHausdorff.{u} F) ↔ IsFullyFaithful F) ∧
      (IsEssentiallySurjective (E.comp CompactlyGeneratedWeakHausdorff.{u} F) ↔ IsEssentiallySurjective F) := by
  have hcomp : geometricHomotopyFunctor (E.comp CompactlyGeneratedWeakHausdorff.{u} F) =
      (geometricHomotopyFunctor E).comp _ (geometricHomotopyFunctor F) :=
    enrichedFunctorTransport_comp _ E F
  simpa only [IsFullyFaithful, isEssentiallySurjective_iff, hcomp] using
    GeometricFunctorInvariance.precomp_iff _ _ equivE

/-- Both topological functor predicates are invariant under postcomposition by a geometric equivalence. -/
theorem postcomp_geometricEquivalence_iff (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} A B)
    (E : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor E)) :
    (IsFullyFaithful (F.comp CompactlyGeneratedWeakHausdorff.{u} E) ↔ IsFullyFaithful F) ∧
      (IsEssentiallySurjective (F.comp CompactlyGeneratedWeakHausdorff.{u} E) ↔ IsEssentiallySurjective F) := by
  have hcomp : geometricHomotopyFunctor (F.comp CompactlyGeneratedWeakHausdorff.{u} E) =
      (geometricHomotopyFunctor F).comp _ (geometricHomotopyFunctor E) :=
    enrichedFunctorTransport_comp _ F E
  simpa only [IsFullyFaithful, isEssentiallySurjective_iff, hcomp] using
    GeometricFunctorInvariance.postcomp_iff _ _ equivE

/-- Two-out-of-three for topological functors: if `E` and `F.comp _ E` are equivalences in the
sense of HTT Definition 1.1.3.6, then so is `F`. -/
theorem isGeometricEquivalence_of_comp_right
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} A B)
    (E : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor E))
    (equivFE : EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (F.comp CompactlyGeneratedWeakHausdorff.{u} E))) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) := by
  have hcomp : geometricHomotopyFunctor (F.comp CompactlyGeneratedWeakHausdorff.{u} E) =
      (geometricHomotopyFunctor F).comp _ (geometricHomotopyFunctor E) :=
    enrichedFunctorTransport_comp _ F E
  rw [hcomp] at equivFE
  exact GeometricFunctorInvariance.isEquivalence_of_comp_right _ _ equivE equivFE

end TopologicalCategory

namespace SimplicialMap

variable {X Y Z : SSet.{u}}

/-- Both simplicial-map predicates are invariant under precomposition by a geometric equivalence. -/
theorem precomp_geometricEquivalence_iff (e : X ⟶ Y) (f : Y ⟶ Z)
    (equivE : EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor (coherentRealization.map e))) :
    (IsFullyFaithful (e ≫ f) ↔ IsFullyFaithful f) ∧
      (IsEssentiallySurjective (e ≫ f) ↔ IsEssentiallySurjective f) := by
  have hcomp : coherentRealization.map (e ≫ f) =
      EnrichedFunctor.comp SSet.{u} (coherentRealization.map e) (coherentRealization.map f) :=
    coherentRealization.map_comp e f
  simpa only [IsFullyFaithful, isEssentiallySurjective_iff, hcomp] using
    SimplicialFunctor.precomp_geometricEquivalence_iff (coherentRealization.map e)
      (coherentRealization.map f) equivE

/-- Both simplicial-map predicates are invariant under postcomposition by a geometric equivalence. -/
theorem postcomp_geometricEquivalence_iff (f : X ⟶ Y) (e : Y ⟶ Z)
    (equivE : EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor (coherentRealization.map e))) :
    (IsFullyFaithful (f ≫ e) ↔ IsFullyFaithful f) ∧
      (IsEssentiallySurjective (f ≫ e) ↔ IsEssentiallySurjective f) := by
  have hcomp : coherentRealization.map (f ≫ e) =
      EnrichedFunctor.comp SSet.{u} (coherentRealization.map f) (coherentRealization.map e) :=
    coherentRealization.map_comp f e
  simpa only [IsFullyFaithful, isEssentiallySurjective_iff, hcomp] using
    SimplicialFunctor.postcomp_geometricEquivalence_iff (coherentRealization.map f)
      (coherentRealization.map e) equivE

end SimplicialMap

end
end HigherToposTheory
