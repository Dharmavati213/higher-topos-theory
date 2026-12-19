module

import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CoherentBoundary
open HigherToposTheory.CoherentNerveBoundaryFillers HigherToposTheory.RealizedCoherentBoundary
open scoped Simplicial

namespace CoherentNerveBoundaryFillerExamples

noncomputable section

private abbrev target := cosimplicialThickening.{0}.obj ⦋2⦌

private def edgeLabels : Vertices.{0} 0 →o Vertices.{0} 1 :=
  ⟨fun i ↦ ULift.up (if i.down = 0 then 0 else 2), by
    rintro ⟨i⟩ ⟨j⟩ hij
    change i ≤ j at hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def boundaryFunctor : coherentRealization.obj (∂Δ[1] : SSet.{0}) ⟶ target :=
  coherentBoundaryToThickening 0 ≫ SimplicialThickening.functor edgeLabels

private def fixedBoundary : (∂Δ[1] : SSet.{0}) ⟶ simplicialNerveFunctor.obj target :=
  coherentRealizationAdjunction.homEquiv _ _ boundaryFunctor

private def edge : NerveFillers fixedBoundary := by
  refine ⟨coherentRealizationAdjunction.homEquiv _ _
    ((coherentRealizationStdSimplexIso.app ⦋1⦌).hom ≫
      SimplicialThickening.functor edgeLabels), ?_⟩
  rw [← coherentRealizationAdjunction.homEquiv_naturality_left]
  exact congrArg (coherentRealizationAdjunction.homEquiv _ _) (Category.assoc _ _ _).symm

-- The edge between the two designated vertices obtained by the ordinal map
-- can also be recovered from the cubical filler extracted from it.
example : (fillerEquiv fixedBoundary).symm (endpointFiller fixedBoundary edge) = edge := by
  rw [← fillerEquiv_apply, Equiv.symm_apply_apply]

private theorem endpoint_label (j : Fin 2) :
    (boundaryAdjunct fixedBoundary).obj (boundaryVertex 0 j) =
      ⟨edgeLabels (ULift.up j)⟩ := by
  have h : boundaryAdjunct fixedBoundary = boundaryFunctor :=
    (coherentRealizationAdjunction.homEquiv _ _).symm_apply_apply boundaryFunctor
  rw [h]
  change SimplicialThickening.mk
    (edgeLabels ((coherentBoundaryToThickening 0).obj (boundaryVertex 0 j)).as) = _
  rw [boundaryVertex_label]

-- The vertices selected by the fixed boundary really are distinct in the target.
example : (boundaryAdjunct fixedBoundary).obj (boundaryVertex 0 0) ≠
    (boundaryAdjunct fixedBoundary).obj (boundaryVertex 0 1) := by
  rw [endpoint_label, endpoint_label]
  intro h
  have h' := congrArg (fun a : target ↦ a.as.down.val) h
  exact (by decide : (0 : ℕ) ≠ 2) h'

private def toEndpoints :
    (SimplicialThickening.mk (⊥ : Vertices.{0} 1) ⟶[SSet.{0}] SimplicialThickening.mk ⊤) ≅
      endpointHom fixedBoundary :=
  eqToIso (congrArg₂ (fun x y : target ↦ x ⟶[SSet.{0}] y)
    (endpoint_label 0).symm (endpoint_label 1).symm)

private def cubeVertex (s : Set (ULift.{0} (Fin 1))) : (simplicialCube.{0} 1) _⦋0⦌ :=
  nerveEquiv.symm s

private def pointFiller (s : Set (ULift.{0} (Fin 1))) : CubeFillers fixedBoundary := by
  refine ⟨SSet.const (cubeVertex s) ≫ (endpointCubeIso 1).inv ≫ toEndpoints.hom, ?_⟩
  have h : simplicialCubeBoundary.{0} 0 = ⊥ := by
    simp [simplicialCubeBoundary]
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro v
  exact False.elim (show False from by simpa [h] using v.prop)

private theorem twoCubeFillers :
    pointFiller ∅ ≠ pointFiller Set.univ := by
  intro h
  have hv := congrArg Subtype.val h
  change SSet.const (cubeVertex ∅) ≫ (endpointCubeIso 1).inv ≫ toEndpoints.hom =
    SSet.const (cubeVertex Set.univ) ≫ (endpointCubeIso 1).inv ≫ toEndpoints.hom at hv
  have hConst : (SSet.const (cubeVertex ∅) : simplicialCube.{0} 0 ⟶ _) =
      SSet.const (cubeVertex Set.univ) := by
    exact (cancel_mono (endpointCubeIso 1).inv).mp
      ((cancel_mono toEndpoints.hom).mp (by simpa only [Category.assoc] using hv))
  let x : (simplicialCube.{0} 0) _⦋0⦌ := nerveEquiv.symm ∅
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hConst (op ⦋0⦌)) x
  have hSets : (∅ : Set (ULift.{0} (Fin 1))) = Set.univ := by
    exact nerveEquiv.symm.injective (by
      change cubeVertex ∅ = cubeVertex Set.univ at he
      exact he)
  exact Set.empty_ne_univ hSets

-- The two points of the endpoint interval give distinct edges of the same
-- coherent nerve boundary, and restricting each edge recovers its chosen point.
example :
    (fillerEquiv fixedBoundary).symm (pointFiller ∅) ≠
      (fillerEquiv fixedBoundary).symm (pointFiller Set.univ) ∧
    endpointFiller fixedBoundary ((fillerEquiv fixedBoundary).symm (pointFiller ∅)) =
      pointFiller ∅ ∧
    endpointFiller fixedBoundary ((fillerEquiv fixedBoundary).symm (pointFiller Set.univ)) =
      pointFiller Set.univ := by
  refine ⟨fun h ↦ twoCubeFillers ((fillerEquiv fixedBoundary).symm.injective h), ?_, ?_⟩
  · rw [← fillerEquiv_apply, Equiv.apply_symm_apply]
  · rw [← fillerEquiv_apply, Equiv.apply_symm_apply]

end

end CoherentNerveBoundaryFillerExamples
