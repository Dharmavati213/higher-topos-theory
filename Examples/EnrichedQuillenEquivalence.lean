module

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.SimplicialTensorMate
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory CategoryTheory.MonoidalCategory HomotopicalAlgebra

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false

universe u v u' v'

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]

private def enrichedIdentityIso :
    𝟭 C ≅ enrichedUnderlying (EnrichedFunctor.id V C) :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ (eHomEquiv V).symm (eHomEquiv V f ≫ 𝟙 _)
    simp)

private def enrichedIdentityAdjunction :
    𝟭 C ⊣ enrichedUnderlying (EnrichedFunctor.id V C) :=
  (Adjunction.id (C := C)).ofNatIsoRight enrichedIdentityIso

private theorem identityHomEquiv {X Y : C} (f : X ⟶ Y) :
    ((enrichedIdentityAdjunction (V := V) (C := C)).homEquiv X Y) f = f := by
  change (((Adjunction.id (C := C)).ofNatIsoRight enrichedIdentityIso).homEquiv X Y) f = f
  rw [Adjunction.homEquiv_ofNatIsoRight_apply]
  change ((Adjunction.id (C := C)).homEquiv X Y) f ≫ 𝟙 Y = f
  have h : ((Adjunction.id (C := C)).homEquiv X Y) f = f := by
    rw [Adjunction.homEquiv_unit]
    exact Category.id_comp f
  exact (Category.comp_id _).trans h

private theorem identityUnit (X : C) :
    (enrichedIdentityAdjunction (V := V) (C := C)).unit.app X = 𝟙 X :=
  ((enrichedIdentityAdjunction (V := V) (C := C)).homEquiv_id X).symm.trans
    (identityHomEquiv (V := V) (𝟙 X))

private theorem identityAdjunctionHom (X Y : C) :
    enrichedAdjunctionHom (enrichedIdentityAdjunction (V := V)) X Y = 𝟙 (X ⟶[V] Y) := by
  change 𝟙 (X ⟶[V] Y) ≫
    eHomWhiskerRight V ((enrichedIdentityAdjunction (V := V)).unit.app X) Y = 𝟙 _
  have h := identityUnit (V := V) X
  rw [h]
  simp

variable [ModelCategory V] [ModelCategory C]

-- The comparison of the identity adjunction is the actual identity tensor map.
example (M : EnrichedModelTensors V C) (X : C) (S : V) :
    enrichedTensorMate M enrichedIdentityAdjunction M X S = 𝟙 _ := by
  let adj := enrichedIdentityAdjunction (V := V) (C := C)
  let Y := (M.tensor.obj S).obj X
  have h := identityAdjunctionHom (V := V) X Y
  have e := enrichedTensorMate_comp_homEquiv M adj M X Y S (𝟙 Y)
  change ((M.tensorHom X).homEquiv S Y)
      (adj.homEquiv Y Y (enrichedTensorMate M adj M X S ≫ 𝟙 Y)) =
    ((M.tensorHom X).homEquiv S Y) (𝟙 Y) ≫ enrichedAdjunctionHom adj X Y at e
  rw [h] at e
  have e' := ((M.tensorHom X).homEquiv S Y).injective (e.trans (Category.comp_id _))
  let b : Y ⟶ Y := enrichedTensorMate M adj M X S
  exact (Category.comp_id b).symm.trans ((identityHomEquiv (V := V) (b ≫ 𝟙 Y)).symm.trans e')

end HigherToposTheory

namespace HigherToposTheory.Examples.TensorMate

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open scoped Simplicial MonoidalClosed

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev SimplicialSets := SSet.{0}
local instance : ModelCategory SimplicialSets := kanQuillenModelCategory

private theorem allCofibrant (X : SimplicialSets) : IsCofibrant X := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

private def selfHomIso (X : SimplicialSets) :
    ihom X ≅ enrichedHomFunctor SimplicialSets SimplicialSets X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro Y Z f
    change (ihom X).map f ≫ 𝟙 _ = 𝟙 _ ≫ eHomWhiskerLeft SimplicialSets X f
    simp only [Category.comp_id, Category.id_comp, enrichedOrdinaryCategorySelf_eHomWhiskerLeft])

private def leftProductAdj (X : SimplicialSets) :
    tensorLeft X ⊣ enrichedHomFunctor SimplicialSets SimplicialSets X :=
  (ihom.adjunction X).ofNatIsoRight (selfHomIso X)

private def rightProductAdj (X : SimplicialSets) :
    tensorRight X ⊣ enrichedHomFunctor SimplicialSets SimplicialSets X :=
  (leftProductAdj X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X)

private theorem leftProductHomEquiv {X K Y : SimplicialSets} (f : X ⊗ K ⟶ Y) :
    (leftProductAdj X).homEquiv K Y f = curry f := by
  rw [leftProductAdj, Adjunction.homEquiv_ofNatIsoRight_apply]
  exact Category.comp_id _

private theorem rightProductHomEquiv {X K Y : SimplicialSets} (f : K ⊗ X ⟶ Y) :
    (rightProductAdj X).homEquiv K Y f = curry ((β_ X K).hom ≫ f) := by
  rw [rightProductAdj, Adjunction.homEquiv_ofNatIsoLeft_apply]
  exact leftProductHomEquiv _

private theorem leftProductQuillen (X : SimplicialSets) : IsQuillenAdjunction (leftProductAdj X) := by
  let := allCofibrant X
  let (K : SimplicialSets) : (tensorRight K).IsLeftAdjoint := (rightProductAdj K).isLeftAdjoint
  constructor
  · intro K L f hf
    let P := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SimplicialSets) (initial.to X) f initialIsInitial
    exact (cofibration_iff _).1
      (kanQuillen_cartesian_pushoutProduct P inferInstance ((cofibration_iff _).2 hf)).1
  · intro K L f hf
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff f).1 hf
    let P := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SimplicialSets) (initial.to X) f initialIsInitial
    exact (kanQuillen_cartesian_pushoutProduct P inferInstance hc).2 (Or.inr hw)

private theorem rightProductQuillen (X : SimplicialSets) : IsQuillenAdjunction (rightProductAdj X) := by
  let := allCofibrant X
  constructor
  · intro K L f hf
    let P := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SimplicialSets) f (initial.to X) initialIsInitial
    exact (cofibration_iff _).1
      (kanQuillen_cartesian_pushoutProduct P ((cofibration_iff _).2 hf) inferInstance).1
  · intro K L f hf
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff f).1 hf
    let P := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SimplicialSets) f (initial.to X) initialIsInitial
    exact (kanQuillen_cartesian_pushoutProduct P hc inferInstance).2 (Or.inl hw)

private abbrev objectFirst : EnrichedModelTensors SimplicialSets SimplicialSets where
  tensor := (curriedTensor SimplicialSets).flip
  tensorHom X := leftProductAdj X
  tensorHomQuillen X := leftProductQuillen X
  hom_naturality {X X' Y K} f a := by
    change (leftProductAdj X).homEquiv K Y ((f ▷ K) ≫ a) =
      (leftProductAdj X').homEquiv K Y a ≫ _
    rw [leftProductHomEquiv, leftProductHomEquiv, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      curry_pre_app]
  cotensorQuillen K := ⟨_, rightProductAdj K, rightProductQuillen K⟩
  unitIso := rightUnitorNatIso SimplicialSets
  unit_homEquiv f := leftProductHomEquiv _

private abbrev parameterFirst : EnrichedModelTensors SimplicialSets SimplicialSets where
  tensor := curriedTensor SimplicialSets
  tensorHom X := rightProductAdj X
  tensorHomQuillen X := rightProductQuillen X
  hom_naturality {X X' Y K} f a := by
    change (rightProductAdj X).homEquiv K Y ((K ◁ f) ≫ a) =
      (rightProductAdj X').homEquiv K Y a ≫ _
    rw [rightProductHomEquiv, rightProductHomEquiv, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      curry_pre_app, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left]
  cotensorQuillen K := ⟨_, leftProductAdj K, leftProductQuillen K⟩
  unitIso := leftUnitorNatIso SimplicialSets
  unit_homEquiv {X Y} f := by
    change (rightProductAdj X).homEquiv _ Y ((λ_ X).hom ≫ f) = _
    rw [rightProductHomEquiv, ← Category.assoc, braiding_leftUnitor]
    rfl

private abbrev adj := enrichedIdentityAdjunction (V := SimplicialSets) (C := SimplicialSets)

private theorem identityQuillen : IsQuillenAdjunction adj :=
  ⟨by intro X Y f hf; exact hf, by intro X Y f hf; exact hf⟩

private theorem tensorMate_eq_braiding (X K : SimplicialSets) :
    enrichedTensorMate objectFirst adj parameterFirst X K = (β_ X K).hom := by
  let Y := K ⊗ X
  let t := enrichedTensorMate objectFirst adj parameterFirst X K
  have h := identityAdjunctionHom (V := SimplicialSets) X Y
  have ht := enrichedTensorMate_comp_homEquiv objectFirst adj parameterFirst X Y K (𝟙 Y)
  have ha : adj.homEquiv (X ⊗ K) Y (t ≫ 𝟙 Y) = t :=
    (identityHomEquiv (V := SimplicialSets) _).trans (Category.comp_id _)
  apply curry_injective
  calc
    curry t = (leftProductAdj X).homEquiv K Y t := (leftProductHomEquiv t).symm
    _ = (leftProductAdj X).homEquiv K Y (adj.homEquiv (X ⊗ K) Y (t ≫ 𝟙 Y)) :=
      congrArg ((leftProductAdj X).homEquiv K Y) ha.symm
    _ = (rightProductAdj X).homEquiv K Y (𝟙 Y) ≫ enrichedAdjunctionHom adj X Y := ht
    _ = (rightProductAdj X).homEquiv K Y (𝟙 Y) := by
      rw [h]
      exact Category.comp_id _
    _ = curry ((β_ X K).hom) := by rw [rightProductHomEquiv, Category.comp_id]

private def endpoint (i : Fin 2) : (Δ[1] : SimplicialSets) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

-- The weak equivalence is the original mate and moves the two distinct
-- off-diagonal vertices of the actual product.
example :
    let K : SimplicialSets := Δ[1]
    let t := enrichedTensorMate objectFirst adj parameterFirst K K
    WeakEquivalence t ∧ t.app (op ⦋0⦌) (endpoint 0, endpoint 1) = (endpoint 1, endpoint 0) ∧
      ((endpoint 0, endpoint 1) : (K ⊗ K) _⦋0⦌) ≠ (endpoint 1, endpoint 0) := by
  let := allCofibrant (Δ[1] : SimplicialSets)
  refine ⟨enrichedTensorMate_weakEquivalence objectFirst parameterFirst identityQuillen _ _, ?_, ?_⟩
  · rw [tensorMate_eq_braiding]
    rfl
  · intro h
    have he := congrArg (fun p : (Δ[1] : SimplicialSets) _⦋0⦌ × (Δ[1] : SimplicialSets) _⦋0⦌ ↦ p.1) h
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective he)

end

end HigherToposTheory.Examples.TensorMate
