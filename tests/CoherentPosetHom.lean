import HigherToposTheory.Chapter1.CoherentPosetHom

open CategoryTheory HigherToposTheory Opposite
open HigherToposTheory.EndpointChain
open scoped Simplicial

namespace CoherentPosetHomTests
noncomputable section

universe u
variable {A : Type u} [PartialOrder A] {a b c : A} {k l : SimplexCategoryᵒᵖ}

private abbrev actual (a b : A) := (endpoint a ⟶[SSet.{u}] endpoint b)

-- The endpoints agree with the inverse of the existing object comparison.
example (a : A) :
    endpoint a = coherentRealizationObjectsIso.inv.app (nerve A) (nerveEquiv.symm a) := by
  rw [← endpoint_vertex]
  exact ((coherentRealizationObjectsIso.app (nerve A)).hom_inv_id_apply (endpoint a)).symm

-- All faces and degeneracies act on the levels, even when the last one is lost.
example (α : k ⟶ l) (p : (actual a b).obj k) (i : Fin (l.unop.len + 1)) :
    ((homIso a b).hom.app l ((actual a b).map α p)).obj i =
      ((homIso a b).hom.app k p).obj (α.unop.toOrderHom i) :=
  congrArg (fun r ↦ r.obj i) ((homIso a b).hom.naturality_apply α p)

-- The actual enriched composition is union at the same level of the flags.
example (p : (actual a b).obj k) (q : (actual b c).obj k) (i : Fin (k.unop.len + 1)) (x : A) :
    x ∈ (((homIso a c).hom.app k
      ((eComp SSet.{u} (endpoint a) (endpoint b) (endpoint c)).app k ⟨p, q⟩)).obj i).chain.finset ↔
      x ∈ (((homIso a b).hom.app k p).obj i).chain.finset ∨
      x ∈ (((homIso b c).hom.app k q).obj i).chain.finset := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (homIso_hom_join a b c) k) ⟨p, q⟩
  exact Iff.trans (iff_of_eq (congrArg (fun r ↦ x ∈ (r.obj i).chain.finset) h))
    (mem_comp _ _ _)

-- Every simplex in an endomorphism space is the identity in that degree.
example (p : (actual a a).obj k) :
    p = (eId SSet.{u} (endpoint a)).app k PUnit.unit := by
  apply (ConcreteCategory.bijective_of_isIso ((homIso a a).hom.app k)).injective
  apply nerve.ext_of_isThin
  funext i
  exact (eq_single _).trans (eq_single _).symm

end
end CoherentPosetHomTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.EndpointChain.realizationIso,
  ``HigherToposTheory.EndpointChain.endpoint_vertex,
  ``HigherToposTheory.EndpointChain.homIso,
  ``HigherToposTheory.EndpointChain.homIso_hom_unit,
  ``HigherToposTheory.EndpointChain.homIso_hom_join,
  ``HigherToposTheory.EndpointChain.isInitial_of_not_le]
