module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.CGGeometricRealization
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Homotopy invariance of simplicial mapping spaces

Ordinary simplicial homotopies induce ordinary cylinder homotopies on the
actual simplicial exponentials. These homotopies give weak-equivalence
invariance in Kan targets and, by Kan replacement, under restriction
from arbitrary simplicial sources.

This supplies a comparison step for the topological model in
[HTT Remark 1.2.16.3, printed p. 52](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open CategoryTheory.MorphismProperty
open SSet

open scoped Simplicial

universe u

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

local notation "I" => (Δ[1] : SSet)

private def endpoint (X : SSet.{u}) (i : Fin 2) : X ⟶ X ⊗ I :=
  lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm i))

private def keepSource (A E : SSet.{u}) : A ⊗ (E ⊗ I) ⟶ A :=
  fst _ _

private def keepMap (A E : SSet.{u}) : A ⊗ (E ⊗ I) ⟶ E :=
  snd _ _ ≫ fst _ _

private def keepParameter (A E : SSet.{u}) : A ⊗ (E ⊗ I) ⟶ I :=
  snd _ _ ≫ snd _ _

private theorem postCylinder_endpoint {A X Y : SSet.{u}}
    (h : X ⊗ I ⟶ Y) (i : Fin 2) :
    let E := (ihom A).obj X
    endpoint E i ≫ curry
        (lift (lift (keepSource A E) (keepMap A E) ≫ (ihom.ev A).app X)
          (keepParameter A E) ≫ h) =
      (ihom A).map (endpoint X i ≫ h) := by
  dsimp only
  rw [← curry_natural_left, ← Category.assoc]
  have he : A ◁ endpoint ((ihom A).obj X) i ≫
      lift (lift (keepSource A _) (keepMap A _) ≫ (ihom.ev A).app X) (keepParameter A _) =
      (ihom.ev A).app X ≫ endpoint X i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [keepSource, keepMap, keepParameter, endpoint, SSet.comp_const]
    rw [← Category.assoc, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst,
      Category.comp_id, lift_fst_snd, Category.id_comp]
  rw [he, Category.assoc, curry_natural_right, ← uncurry_id_eq_ev, curry_uncurry, Category.id_comp]

/-- Postcomposition transports a simplicial homotopy of target maps into an
ordinary simplicial homotopy between the maps of exponentials. -/
def simplicialHomotopyPostcompose (A : SSet.{u}) {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy ((ihom A).map f) ((ihom A).map g) :=
  let E := (ihom A).obj X
  simplicialHomotopyOfCylinder (curry
    (lift (lift (keepSource A E) (keepMap A E) ≫ (ihom.ev A).app X)
      (keepParameter A E) ≫ H.h))
    ((postCylinder_endpoint H.h 0).trans (congrArg (ihom A).map H.h₀))
    ((postCylinder_endpoint H.h 1).trans (congrArg (ihom A).map H.h₁))

private theorem preCylinder_endpoint {X Y B : SSet.{u}}
    (h : X ⊗ I ⟶ Y) (i : Fin 2) :
    let E := (ihom Y).obj B
    endpoint E i ≫ curry
        (lift (lift (keepSource X E) (keepParameter X E) ≫ h)
          (keepMap X E) ≫ (ihom.ev Y).app B) =
      (pre (endpoint X i ≫ h)).app B := by
  dsimp only
  rw [← curry_natural_left, ← Category.assoc]
  have he : X ◁ endpoint ((ihom Y).obj B) i ≫
      lift (lift (keepSource X _) (keepParameter X _) ≫ h) (keepMap X _) =
      (endpoint X i ≫ h) ▷ ((ihom Y).obj B) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [keepSource, keepMap, keepParameter, endpoint]
    rw [← Category.assoc, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_snd,
      SSet.comp_const, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  rw [he]
  exact (curry_pre_app (endpoint X i ≫ h) ((ihom.ev Y).app B)).symm.trans
    (by
      rw [← uncurry_id_eq_ev, curry_uncurry, Category.id_comp]
      rfl)

/-- Restriction transports a simplicial homotopy of source maps into an
ordinary simplicial homotopy between the maps of exponentials. -/
def simplicialHomotopyRestrict (B : SSet.{u}) {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy ((pre f).app B) ((pre g).app B) :=
  let E := (ihom Y).obj B
  simplicialHomotopyOfCylinder (curry
    (lift (lift (keepSource X E) (keepParameter X E) ≫ H.h)
      (keepMap X E) ≫ (ihom.ev Y).app B))
    ((preCylinder_endpoint H.h 0).trans (congrArg (fun f' ↦ (pre f').app B) H.h₀))
    ((preCylinder_endpoint H.h 1).trans (congrArg (fun g' ↦ (pre g').app B) H.h₁))

/-- Postcomposition preserves actual simplicial homotopy inverses. -/
theorem hasSimplicialHomotopyInverse_ihom_map (A : SSet.{u}) {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse ((ihom A).map f) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  have hX := (ihom A).map_id X
  have hY := (ihom A).map_id Y
  refine ⟨(ihom A).map g, ?_, ?_⟩
  · exact ⟨by simpa only [Functor.map_comp, hX] using simplicialHomotopyPostcompose A H⟩
  · exact ⟨by simpa only [Functor.map_comp, hY] using simplicialHomotopyPostcompose A K⟩

/-- Restriction preserves actual simplicial homotopy inverses. -/
theorem hasSimplicialHomotopyInverse_pre_app (B : SSet.{u}) {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse ((pre f).app B) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  refine ⟨(pre g).app B, ?_, ?_⟩
  · exact ⟨by simpa only [pre_map, pre_id, NatTrans.comp_app, NatTrans.id_app] using
      simplicialHomotopyRestrict B K⟩
  · exact ⟨by simpa only [pre_map, pre_id, NatTrans.comp_app, NatTrans.id_app] using
      simplicialHomotopyRestrict B H⟩

/-- Mapping out of any simplicial set preserves geometric weak equivalences
between Kan targets. -/
theorem simplicialGeometricWeakEquivalences_ihom_map (A : SSet.{u})
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences ((ihom A).map f) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_ihom_map A
      ((isIso_toKanHomotopyCategory_map_iff_of_kan f).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)))

private theorem geometricWeakEquivalences_pre_unit (A K : SSet.{u}) [K.KanComplex] :
    simplicialGeometricWeakEquivalences ((pre (kanReplacementUnit.app A)).app K) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((anodyneExtensions_kanReplacementUnit A).rlp_pre (Q := K)))

/-- Restricting maps into a Kan complex carries geometric weak equivalences
of arbitrary simplicial sources to geometric weak equivalences. -/
theorem simplicialGeometricWeakEquivalences_pre_app (K : SSet.{u}) [K.KanComplex]
    {X Y : SSet.{u}} {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences ((pre f).app K) := by
  let L := toKanHomotopyCategory.{u}
  have hMap : HasSimplicialHomotopyInverse (kanReplacement.map f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := replacementClassObj X) (Y := replacementClassObj Y) _).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  have hTop : simplicialGeometricWeakEquivalences ((pre (kanReplacement.map f)).app K) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_pre_app K hMap)
  have hsquare := congrArg (fun f' : X ⟶ kanReplacement.obj Y ↦ (pre f').app K)
    (kanReplacementUnit.naturality f)
  simp only [Functor.id_map, pre_map, NatTrans.comp_app] at hsquare
  have : IsIso (L.map ((pre (kanReplacementUnit.app X)).app K)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometricWeakEquivalences_pre_unit X K)
  have : IsIso (L.map ((pre (kanReplacementUnit.app Y)).app K)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometricWeakEquivalences_pre_unit Y K)
  have : IsIso (L.map ((pre (kanReplacement.map f)).app K)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hTop
  have hcomp : IsIso (L.map ((pre (kanReplacementUnit.app Y)).app K) ≫ L.map ((pre f).app K)) := by
    rw [← Functor.map_comp, hsquare, Functor.map_comp]
    infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (IsIso.of_isIso_comp_left (L.map ((pre (kanReplacementUnit.app Y)).app K)) (L.map ((pre f).app K)))

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The actual realization–singular unit induces a geometric weak equivalence
on mapping spaces with Kan target. -/
theorem simplicialGeometricWeakEquivalences_ihom_map_cgRealizationUnit
    (A B : SSet.{u}) [B.KanComplex] :
    simplicialGeometricWeakEquivalences
      ((ihom A).map (cgGeometricRealizationAdjunction.unit.app B)) := by
  let Y := cgGeometricRealization.obj B
  let e := cgSingularIso.app Y
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  let : (cgSingular.obj Y).KanComplex := @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))
  exact simplicialGeometricWeakEquivalences_ihom_map A
    (X := B) (Y := cgSingular.obj Y) (cgGeometricRealization_unit_weakEquivalence B)

end

end HigherToposTheory
