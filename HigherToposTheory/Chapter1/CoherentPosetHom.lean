module

public import HigherToposTheory.Chapter1.EndpointChainDescent
public import HigherToposTheory.Chapter1.CoherentRealization

/-!
# Coherent realization of the ordinary nerve of a poset

For HTT Example 1.1.5.9 (IAS, 9 April 2017, printed p. 23), the mapping
object from `a` to `b` is the nerve of the poset of **finite** chains with
these endpoints. The restriction is on the support, not the ambient poset.
For an infinite interval the unrestricted reading need not be correct.

Descent from the ordinal simplices gives the universal property of the
actual Book realization. The resulting enriched isomorphism identifies
its objects via the existing vertex comparison, and its identities and
composition with singleton chains and union.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {A : Type u} [PartialOrder A]

/-- Compare the actual coherent realization with the finite-chain model.
The inverse is adjoint to the direct image on ordinal paths. -/
def realizationIso (A : Type u) [PartialOrder A] :
    flagCategory A ≅ coherentRealization.obj (nerve A) where
  hom := descend (coherentRealizationAdjunction.unit.app (nerve A))
  inv := (coherentRealizationAdjunction.homEquiv _ _).symm (flagNerve A)
  hom_inv_id := by
    apply flag_hom_ext
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, factor,
      ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id,
      Category.comp_id]
  inv_hom_id := by
    apply (coherentRealizationAdjunction.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, factor,
      Adjunction.homEquiv_id]

/-- An object of the actual coherent realization, indexed by a vertex of the poset. -/
def endpoint (a : A) : coherentRealization.obj (nerve A) :=
  (realizationIso A).hom.obj ⟨a⟩

/-- Evaluate the unit of coherent realization at a vertex. -/
def unitVertex {X : SSet.{u}} (x : X _⦋0⦌) : coherentRealization.obj X :=
  ((coherentRealizationAdjunction.unit.app X).app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩

theorem unitVertex_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    unitVertex (X := Y) (f.app (op ⦋0⦌) x) =
      (coherentRealization.map f).obj (unitVertex (X := X) x) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (coherentRealizationAdjunction.unit.naturality f) (op ⦋0⦌)) x
  exact congrArg (fun F : Thick.{u} 0 ⟶ coherentRealization.obj Y ↦ F.obj ⟨⟨0⟩⟩) h

/-- Compatibility of the adjunction with the Book's given object comparison.
This follows from naturality and the unique vertex of the standard 0-simplex. -/
theorem unitVertex_eq {X : SSet.{u}} (x : X _⦋0⦌) :
    coherentRealizationObjectsIso.hom.app X (unitVertex (X := X) x) = x := by
  let v := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  let f : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  have hv : f.app (op ⦋0⦌) v = x := SSet.yonedaEquiv_symm_app_id x
  have h₀ : coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u})
      (unitVertex (X := Δ[0]) v) = v := by
    apply SSet.stdSimplex.objEquiv.injective
    exact Subsingleton.elim _ _
  rw [← hv, unitVertex_naturality]
  exact (coherentRealizationObjectsIso.hom.naturality_apply f
    (unitVertex (X := Δ[0]) v)).trans (congrArg (f.app (op ⦋0⦌)) h₀)

/-- The chosen endpoint is exactly the object corresponding to `a`. -/
theorem endpoint_vertex (a : A) :
    coherentRealizationObjectsIso.hom.app (nerve A) (endpoint a) = nerveEquiv.symm a := by
  let f := OrderHom.const (Index.{u} 0) a
  have h : simplex f = nerveEquiv.symm a := ComposableArrows.ext₀ rfl
  exact (unitVertex_eq (X := nerve A) (simplex f)).trans h

/-- An isomorphism of small simplicial categories induces an isomorphism
on the actual hom simplicial sets. -/
theorem homMap_isIso {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) (X Y : C) :
    IsIso (e.hom.map X Y) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro k
  apply (isIso_iff_bijective _).mpr
  have hi (p : Cell C k) : Cell.push e.inv (Cell.push e.hom p) = p := by
    rw [Cell.push_push, e.hom_inv_id]
    rfl
  have hj (q : Cell D k) : Cell.push e.hom (Cell.push e.inv q) = q := by
    rw [Cell.push_push, e.inv_hom_id]
    rfl
  constructor
  · intro p q h
    have hpq : Cell.push e.hom (Cell.mk X Y p) = Cell.push e.hom (Cell.mk X Y q) :=
      congrArg (Cell.mk _ _) h
    exact Cell.mk_injective X Y ((hi _).symm.trans ((congrArg (Cell.push e.inv) hpq).trans (hi _)))
  · intro q
    let y : Cell D k := ⟨e.hom.obj X, e.hom.obj Y, q⟩
    let x := Cell.push e.inv y
    have hx : x.src = X := congrArg (fun f : C ⟶ C ↦ f.obj X) e.hom_inv_id
    have hy : x.tgt = Y := congrArg (fun f : C ⟶ C ↦ f.obj Y) e.hom_inv_id
    refine ⟨x.atEndpoints hx hy, Cell.mk_injective (e.hom.obj X) (e.hom.obj Y) ?_⟩
    exact (congrArg (Cell.push e.hom) (x.mk_atEndpoints hx hy)).trans (hj y)

/-- **Finite-support form of HTT Example 1.1.5.9.** The actual simplicial hom
of the coherent realization, not just its vertices or its homotopy type. -/
def homIso (a b : A) :
    (endpoint a ⟶[SSet.{u}] endpoint b) ≅ nerve (EndpointChain a b) :=
  letI := homMap_isIso (realizationIso A) ⟨a⟩ ⟨b⟩
  (asIso ((realizationIso A).hom.map ⟨a⟩ ⟨b⟩)).symm

/-- The inverse comparison preserves the singleton identity. -/
theorem homIso_inv_unit (a : A) :
    unit a ≫ (homIso a a).inv = eId SSet.{u} (endpoint a) :=
  (realizationIso A).hom.map_id ⟨a⟩

/-- The inverse comparison sends levelwise unions to actual composition. -/
theorem homIso_inv_join (a b c : A) :
    join a b c ≫ (homIso a c).inv =
      ((homIso a b).inv ⊗ₘ (homIso b c).inv) ≫
        eComp SSet.{u} (endpoint a) (endpoint b) (endpoint c) :=
  (realizationIso A).hom.map_comp ⟨a⟩ ⟨b⟩ ⟨c⟩

/-- Actual identities correspond to singleton chains. -/
theorem homIso_hom_unit (a : A) :
    eId SSet.{u} (endpoint a) ≫ (homIso a a).hom = unit a := by
  rw [← homIso_inv_unit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Actual composition corresponds to union at every level of the two flags. -/
theorem homIso_hom_join (a b c : A) :
    eComp SSet.{u} (endpoint a) (endpoint b) (endpoint c) ≫ (homIso a c).hom =
      ((homIso a b).hom ⊗ₘ (homIso b c).hom) ≫ join a b c := by
  apply (cancel_mono (homIso a c).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, homIso_inv_join,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.hom_inv_id, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- No arrow exists unless the endpoints are in the correct order. -/
def isInitial_of_not_le {a b : A} (h : ¬a ≤ b) :
    IsInitial (endpoint a ⟶[SSet.{u}] endpoint b) := by
  apply IsInitial.ofIso _ (homIso a b).symm
  apply CategoryTheory.Functor.isInitial
  intro k
  apply Classical.choice
  rw [Types.initial_iff_empty]
  exact ⟨fun p ↦ h (p.obj 0).le⟩

end

end HigherToposTheory.EndpointChain
