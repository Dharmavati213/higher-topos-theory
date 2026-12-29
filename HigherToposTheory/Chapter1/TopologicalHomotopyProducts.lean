module

public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import HigherToposTheory.Chapter2.HFinalContractibility
public import Mathlib.CategoryTheory.Limits.Shapes.Products

import HigherToposTheory.Chapter2.HFinalInvariance
import Mathlib.Topology.Homotopy.Equiv
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory

/-!
# Homotopy products in topological categories

[HTT Example 1.2.13.1, printed p. 46](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=64).
A family of projections exhibits a homotopy product when the induced map
from each hom space to the product of hom spaces is a weak homotopy
equivalence. Its path-component cone is a product, since path components
commute with arbitrary products. The empty family gives enriched finality.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits
open scoped MonoidalCategory Topology

universe u v w

namespace HigherToposTheory

/-- Path components of an arbitrary topological product are the product of
the path components, with the forward map given by the projections. -/
noncomputable def zerothHomotopyPiEquiv {I : Type w} (Z : I → Type u)
    [∀ i, TopologicalSpace (Z i)] :
    ZerothHomotopy (∀ i, Z i) ≃ ∀ i, ZerothHomotopy (Z i) := by
  let project := ZerothHomotopy.lift (fun (z : ∀ i, Z i) i ↦ ZerothHomotopy.mk (z i))
    (fun _ _ p ↦ funext fun i ↦ Quotient.sound
      (Joined.map ⟨p⟩ (continuous_apply i)))
  refine Equiv.ofBijective project ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y
    exact Quotient.sound (Joined.pi (fun i ↦ Quotient.exact (congrFun h i)))
  · intro x
    choose z hz using fun i ↦ ZerothHomotopy.mk_surjective (x i)
    exact ⟨ZerothHomotopy.mk z, funext hz⟩

@[simp] theorem zerothHomotopyPiEquiv_mk {I : Type w} (Z : I → Type u)
    [∀ i, TopologicalSpace (Z i)] (z : ∀ i, Z i) :
    zerothHomotopyPiEquiv Z (.mk z) = fun i ↦ ZerothHomotopy.mk (z i) := by rfl

namespace TopologicalCategory

noncomputable section

variable {C : TopologicalCategory.{u, v}} {I : Type w} {X : I → C} {P R : C}

/-- The projections induce a continuous map to the ordinary product topology
on the family of hom spaces. -/
def homotopyProductMap (π : ∀ i, homSpace P (X i)) (Y : C) :
    C(homSpace Y P, (∀ i, homSpace Y (X i))) where
  toFun h i := composePoints h (π i)
  continuous_toFun := continuous_pi fun i ↦
    (cgContinuousMap (CartesianMonoidalCategory.lift (𝟙 _)
      (cgHom (ContinuousMap.const (homSpace Y P) (π i))) ≫
        eComp CompactlyGeneratedWeakHausdorff.{u} Y P (X i))).continuous

/-- The source's homotopy-product condition on the given projections. -/
def IsHomotopyProduct (π : ∀ i, homSpace P (X i)) : Prop :=
  ∀ Y : C, IsWeakHomotopyEquivalence (homotopyProductMap π Y)

private def pathClassEquiv (π : ∀ i, homSpace P (X i)) (hπ : IsHomotopyProduct π)
    (Y : HomotopyCategory C) :
    (Y ⟶ toHo P) ≃ (∀ i, Y ⟶ toHo (X i)) := by
  refine Equiv.ofBijective (fun f i ↦ f ≫ classOf (π i)) ?_
  have h := (zerothHomotopyPiEquiv (fun i ↦ homSpace Y (X i))).bijective.comp (hπ Y).1
  have he : (fun (f : Y ⟶ toHo P) i ↦ f ≫ classOf (π i)) =
      (zerothHomotopyPiEquiv (fun i ↦ homSpace Y (X i))) ∘
        zerothHomotopyMap (homotopyProductMap π Y) := by
    funext f
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective (X := homSpace Y P) f
    rfl
  rw [he]
  exact h

/-- The same projections exhibit a product in the path-component category. -/
def IsHomotopyProduct.isLimitFan {π : ∀ i, homSpace P (X i)} (hπ : IsHomotopyProduct π) :
    IsLimit (Fan.mk (toHo P) (fun i ↦ classOf (π i))) := by
  refine Fan.IsLimit.mk _ (fun s ↦ (pathClassEquiv π hπ s.pt).symm s.proj) ?_ ?_
  · intro s i
    exact congrFun ((pathClassEquiv π hπ s.pt).apply_symm_apply s.proj) i
  · intro s m hm
    apply (pathClassEquiv π hπ s.pt).injective
    rw [Equiv.apply_symm_apply]
    exact funext hm

/-- The unique isomorphism respecting projections between two homotopy
products, in the path-component category. -/
def IsHomotopyProduct.iso {π : ∀ i, homSpace P (X i)} {ρ : ∀ i, homSpace R (X i)}
    (hπ : IsHomotopyProduct π) (hρ : IsHomotopyProduct ρ) :
    toHo P ≅ toHo R :=
  hπ.isLimitFan.conePointUniqueUpToIso hρ.isLimitFan

@[reassoc (attr := simp)]
theorem IsHomotopyProduct.iso_hom_comp_proj {π : ∀ i, homSpace P (X i)}
    {ρ : ∀ i, homSpace R (X i)} (hπ : IsHomotopyProduct π) (hρ : IsHomotopyProduct ρ) (i : I) :
    (hπ.iso hρ).hom ≫ classOf (ρ i) = classOf (π i) :=
  hπ.isLimitFan.conePointUniqueUpToIso_hom_comp hρ.isLimitFan (Discrete.mk i)

/-- A final object of a topological category has weakly contractible hom
spaces into it, expressed by the actual maps to the one-point CG space. -/
theorem isHFinal_iff_weakEquivalences_toPoint (P : C) :
    IsHFinal P ↔ ∀ Y : C, cgWeakEquivalences
      (cgPointIsTerminal.from (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] P)) := by
  refine (isHFinal_iff_singular P).trans
    ((HigherToposTheory.isHFinal_iff_weakEquivalence (C := singularEnrichment C) P).trans ?_)
  let _ := cgGeometricRealizationAdjunction.{u}.isRightAdjoint
  let t : IsTerminal (cgSingular.obj cgPoint.{u}) :=
    IsTerminal.isTerminalObj cgSingular _ cgPointIsTerminal
  let e := t.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  apply forall_congr'
  intro Y
  let Y' : C := Y
  let A := Y' ⟶[CompactlyGeneratedWeakHausdorff.{u}] P
  let p := cgPointIsTerminal.from A
  change simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (cgSingular.obj A)) ↔
    cgWeakEquivalences p
  have h : cgSingular.map p ≫ e.hom = SSet.stdSimplex.isTerminalObj₀.from (cgSingular.obj A) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← h]
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ e.hom).trans
    (cgSingular_weakEquivalence_iff p)

/-- For an empty family of projections the homotopy-product condition is
exactly finality in the Book's enriched homotopy category. -/
theorem isHomotopyProduct_iff_isHFinal_of_isEmpty [IsEmpty I]
    (π : ∀ i, homSpace P (X i)) : IsHomotopyProduct π ↔ IsHFinal P := by
  rw [isHFinal_iff_weakEquivalences_toPoint]
  refine forall_congr' fun Y ↦ ?_
  let e : (∀ i, homSpace Y (X i)) ≃ₜ PUnit.{u + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ isEmptyElim i
      left_inv := fun _ ↦ funext fun i ↦ isEmptyElim i
      right_inv := fun _ ↦ Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let E := e.toHomotopyEquiv
  have he : IsWeakHomotopyEquivalence E.toFun :=
    isWeakHomotopyEquivalence_of_homotopyInverse E.toFun E.invFun
      E.left_inv.some E.right_inv.some
  have hcomp : E.toFun.comp (homotopyProductMap π Y) =
      cgContinuousMap (cgPointIsTerminal.from (Y ⟶[CompactlyGeneratedWeakHausdorff.{u}] P)) := by
    ext
  have h := he.comp_left_iff (homotopyProductMap π Y)
  rw [hcomp] at h
  exact h.symm.trans (cgWeakEquivalences_iff _).symm

end
end TopologicalCategory
end HigherToposTheory
