module

public import HigherToposTheory.Chapter2.ContravariantSimplicialModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter1.GeometricKanLifting

import all Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Tensor-parameter adjunction in the contravariant slice

The representing object is the original simplicial slice Hom.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

/-- The slice Hom representation is natural in the simplicial parameter. -/
theorem sliceTensorHom_naturality (A : Over S) (K L : SSet.{u}) (B : Over S)
    (k : K ⟶ L) (f : (sliceSimplicialTensor S L).obj A ⟶ B) :
    (sliceSimplicialMappingHomEquiv A B K).symm
        ((Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S).map k ≫ f) =
      k ≫ (sliceSimplicialMappingHomEquiv A B L).symm f :=
  sliceSimplicialMappingHomEquiv_symm_comp_parameter A B k f

/-- The original slice Hom as a functor in the target. -/
@[expose] def sliceTensorHomFunctor (A : Over S) : Over S ⥤ SSet.{u} :=
  Adjunction.rightAdjointOfEquiv
    (F := Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S) (fun K B ↦ (sliceSimplicialMappingHomEquiv A B K).symm)
    (sliceTensorHom_naturality A)

/-- Tensoring the original slice object represents its actual simplicial Hom. -/
def sliceTensorHomAdjunction (A : Over S) :
    (Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S) ⊣ sliceTensorHomFunctor A :=
  Adjunction.adjunctionOfEquivRight
    (F := Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S)
    (fun K B ↦ (sliceSimplicialMappingHomEquiv A B K).symm) (sliceTensorHom_naturality A)

theorem sliceTensorHomAdjunction_homEquiv (A B : Over S) (K : SSet.{u}) :
    (sliceTensorHomAdjunction A).homEquiv K B = (sliceSimplicialMappingHomEquiv A B K).symm :=
  by
    unfold sliceTensorHomAdjunction Adjunction.adjunctionOfEquivRight
    exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) K) B

/-- The actual tensor-parameter adjunction is Quillen for the contravariant classes. -/
theorem isQuillenAdjunction_sliceTensorHom (A : Over S)
    [ModelCategory (Over S)] [ModelCategory SSet.{u}]
    (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hSC : cofibrations SSet.{u} = monomorphisms SSet.{u})
    (hSW : weakEquivalences SSet.{u} = simplicialGeometricWeakEquivalences) :
    IsQuillenAdjunction (sliceTensorHomAdjunction A) where
  map_cofibration K L k hk := by
    rw [hSC] at hk
    rw [hC, contravariantCofibrations_iff]
    change Mono (𝟙 A.left ⊗ₘ k)
    rw [id_tensorHom]
    let : Mono k := hk
    exact (tensorLeft A.left).map_mono k
  map_trivialCofibration K L k hk := by
    rw [trivialCofibrations, hSC, hSW] at hk
    rw [trivialCofibrations, hC, hW]
    refine ⟨(contravariantCofibrations_iff _).2 ?_, ?_⟩
    · change Mono (𝟙 A.left ⊗ₘ k)
      rw [id_tensorHom]
      let : Mono k := hk.1
      exact (tensorLeft A.left).map_mono k
    · apply (contravariantHEquivalences_iff _).2
      have he : (overOpFunctor S).map (sliceSimplicialTensorMap (𝟙 A) k) =
          sliceSimplicialTensorMap (𝟙 ((overOpFunctor S).obj A)) (SSet.opFunctor.map k) := by
        apply Over.OverMorphism.ext
        rfl
      change covariantHEquivalences S.op ((overOpFunctor S).map (sliceSimplicialTensorMap (𝟙 A) k))
      rw [he]
      exact covariantHEquivalences_sliceSimplicialTensorParameter _ _
        ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hk.2)

end

end HigherToposTheory
