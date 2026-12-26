module

import HigherToposTheory.Chapter1.ReedyMeetMonoid
import HigherToposTheory.Chapter4.StrictificationReedyCompletion
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter1.SpacesComponents
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Two commuting idempotents on the weighted diagram

The two generators retain different coordinates of a two-bit label.
Splitting the indexing idempotents lets the Reedy factorization preserve the
commuting relation and the distinct actions on components.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

namespace HigherToposTheory.Examples.StrictificationReedyCompletion

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Mask := Finset (Fin 2)

local instance : Monoid Mask where
  one := Finset.univ
  mul := (· ∩ ·)
  one_mul := Finset.univ_inter
  mul_one := Finset.inter_univ
  mul_assoc := Finset.inter_assoc

private abbrev I := SingleObj Mask
private abbrev star : I := SingleObj.star Mask
private abbrev first : star ⟶ star := ({0} : Mask)
private abbrev second : star ⟶ star := ({1} : Mask)
private abbrev Label := Fin 2 → Bool
private abbrev Space := (discreteKan Label).obj

private def underlyingMask {x y : I} (f : x ⟶ y) : Mask := f

private def retain (m : Mask) (x : Label) (k : Fin 2) : Bool := decide (k ∈ m) && x k

private def retainMap (m : Mask) : Space ⟶ Space where
  app _ := ↾retain m
  naturality _ _ _ := rfl

private def seed : I ⥤ SSet.{0} where
  obj _ := Space
  map e := retainMap e
  map_id _ := by
    ext d x
    funext k
    change (decide (k ∈ (Finset.univ : Mask)) && x k) = x k
    simp
  map_comp m n := by
    ext d x
    funext k
    change (decide (k ∈ underlyingMask n ∩ underlyingMask m) && x k) =
      (decide (k ∈ underlyingMask n) && (decide (k ∈ underlyingMask m) && x k))
    by_cases hm : k ∈ underlyingMask m <;> by_cases hn : k ∈ underlyingMask n <;>
      simp [Finset.mem_inter, hm, hn]

private abbrev augmentation := coherentRealizationOrdinaryAugmentation I

private abbrev coherent :=
  (restriction SSet.{0} augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich seed))

private theorem coherentCofibrant (x : coherentRealization.obj (nerve I)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private def weighted : Result coherent :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherent coherentCofibrant

private def chosen := weakFibrantDiagramReplacement isSimplicialModelCategory_kanQuillen weighted.strict

private theorem distinctActions :
    π₀Functor.map (seed.map first) ≠ π₀Functor.map (seed.map second) := by
  intro h
  let x : Label := fun _ ↦ true
  have hv := ConcreteCategory.congr_hom h (π₀.mk (X := Space) x)
  change π₀.mk (X := Space) (retain first x) = π₀.mk (X := Space) (retain second x) at hv
  have hw := congrFun (congrArg (π₀DiscreteKanEquiv Label) hv) 0
  exact Bool.false_ne_true hw.symm

private theorem actions_eq_iff_of_weak {D E : I ⥤ SSet.{0}} (h : D ⟶ E)
    (hw : WeakEquivalence (h.app star)) :
    π₀Functor.map (D.map first) = π₀Functor.map (D.map second) ↔
      π₀Functor.map (E.map first) = π₀Functor.map (E.map second) := by
  let := simplicialGeometricWeakEquivalences_invertedBy_components (h.app star)
    ((weakEquivalence_iff _).1 hw)
  have hnat (m : star ⟶ star) := congrArg (fun f ↦ π₀Functor.map f) (h.naturality m)
  have hfirst := hnat first
  have hsecond := hnat second
  rw [Functor.map_comp, Functor.map_comp] at hfirst hsecond
  constructor
  · intro he
    apply (cancel_epi (π₀Functor.map (h.app star))).1
    rw [← hfirst, ← hsecond, he]
  · intro he
    apply (cancel_mono (π₀Functor.map (h.app star))).1
    rw [hfirst, hsecond, he]

private theorem commute : first ≫ second = second ≫ first := by
  change underlyingMask second ∩ underlyingMask first = underlyingMask first ∩ underlyingMask second
  exact Finset.inter_comm _ _

/-- The actual weighted comparison factors in the original model with
strictly commuting idempotents whose actions on components are distinct. -/
theorem weightedCommutingIdempotents_has_bifibrantFactorization :
    ∃ (Q : I ⥤ SSet.{0}) (i : weighted.strict ⟶ Q) (p : Q ⟶ chosen.target),
      i ≫ p = chosen.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations SSet.{0} (i.app j) ∧ trivialFibrations SSet.{0} (p.app j)) ∧
      Q.map first ≫ Q.map second = Q.map second ≫ Q.map first ∧
      (∀ m : star ⟶ star, Q.map m ≫ Q.map m = Q.map m) ∧
      π₀Functor.map (Q.map first) ≠ π₀Functor.map (Q.map second) := by
  obtain ⟨Q, i, p, fac, h⟩ := ReedyCategory.exists_pointwiseFactorization_of_karoubi
    (ReedyCategory.meetMonoidKaroubi_hasTrivialEndomorphisms
      (M := Mask) (fun _ _ ↦ rfl)) chosen.η
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover seed
    (𝟙 coherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  refine ⟨Q, i, p, fac, ?_, ?_, ?_, fun he ↦ distinctActions ((actions_eq_iff_of_weak q (hq star)).1 ?_)⟩
  · intro j
    let := weighted.cofibrant j
    let := chosen.fibrant j
    let := chosen.weakEquivalence j
    let htc := (mem_trivialCofibrations_iff _).1 (h j).1
    let := htc.1
    let := htc.2
    let := (h j).2
    exact ⟨isCofibrant_of_cofibration (i.app j), isFibrant_of_fibration (p.app j), (h j).1,
      (fibration_iff _).1 (h j).2,
      (weakEquivalence_iff _).1 (weakEquivalence_of_precomp_of_fac (NatTrans.congr_app fac j))⟩
  · rw [← Q.map_comp, ← Q.map_comp, commute]
  · intro m
    have hm : m ≫ m = m := by
      change underlyingMask m ∩ underlyingMask m = underlyingMask m
      exact Finset.inter_self _
    rw [← Q.map_comp, hm]
  · exact (actions_eq_iff_of_weak i ((mem_trivialCofibrations_iff _).1 (h star).1).2).2 he

end

end HigherToposTheory.Examples.StrictificationReedyCompletion
