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

private abbrev D := Fin 2 × Fin 2
private abbrev left : D := (1, 0)
private abbrev right : D := (0, 1)
private abbrev base : D := (0, 0)
private abbrev tip : D := (1, 1)

-- Incomparable vertices in a diamond have no hom in either direction.
example : Limits.IsInitial (actual left right) := isInitial_of_not_le (by decide)
example : Limits.IsInitial (actual right left) := isInitial_of_not_le (by decide)

-- The two arms cannot occur together, even at different levels of one flag.
example (p : (actual base tip).obj k) (i j : Fin (k.unop.len + 1)) :
    let s := (homIso base tip).hom.app k p
    left ∈ (s.obj i).chain.finset → right ∉ (s.obj j).chain.finset := by
  intro s hi hj
  let t := s.obj (Fin.last _)
  have hl : left ∈ t.chain.finset := (le_iff _ _).mp (s.monotone (Fin.le_last i)) hi
  have hr : right ∈ t.chain.finset := (le_iff _ _).mp (s.monotone (Fin.le_last j)) hj
  have h : left ≤ right ∨ right ≤ left := t.chain.comparable ⟨_, hl⟩ ⟨_, hr⟩
  exact (by decide : ¬(left ≤ right ∨ right ≤ left)) h

-- This interval is infinite. No simplex uses all its natural-number labels.
private abbrev botN : WithTop ℕ := ((0 : ℕ) : WithTop ℕ)

example (p : (actual botN ⊤).obj k) :
    ∃ n : ℕ, ∀ i, (n : WithTop ℕ) ∉ (((homIso botN ⊤).hom.app k p).obj i).chain.finset := by
  let s := (homIso botN ⊤).hom.app k p
  obtain ⟨x, ⟨n, rfl⟩, h⟩ :=
    (Set.infinite_range_of_injective (WithTop.coe_injective (α := ℕ))).exists_notMem_finset
      (s.obj (Fin.last _)).chain.finset
  exact ⟨n, fun i hi ↦ h ((le_iff _ _).mp (s.monotone (Fin.le_last i)) hi)⟩

-- Nonetheless all positive integers give distinct actual hom vertices.
private def via (n : ℕ) : EndpointChain botN ⊤ :=
  (edge (show botN ≤ ((n + 1 : ℕ) : WithTop ℕ) from WithTop.coe_le_coe.mpr (Nat.zero_le _))).comp
    (edge le_top)

private def actualVia (n : ℕ) : (actual botN ⊤) _⦋0⦌ :=
  (homIso botN ⊤).inv.app _ (nerveEquiv.symm (via n))

example : Function.Injective actualVia := by
  intro n m h
  have hh : nerveEquiv.symm (via n) = nerveEquiv.symm (via m) :=
    (ConcreteCategory.bijective_of_isIso ((homIso botN ⊤).inv.app (op ⦋0⦌))).injective h
  have e := nerveEquiv.symm.injective hh
  have hm : ((n + 1 : ℕ) : WithTop ℕ) ∈ (via m).chain.finset := by
    rw [← e]
    exact (mem_comp _ _ _).mpr (Or.inl (edge _).right)
  simpa [via, botN] using hm

end
end CoherentPosetHomTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.EndpointChain.realizationIso,
  ``HigherToposTheory.EndpointChain.endpoint_vertex,
  ``HigherToposTheory.EndpointChain.homIso,
  ``HigherToposTheory.EndpointChain.homIso_hom_unit,
  ``HigherToposTheory.EndpointChain.homIso_hom_join,
  ``HigherToposTheory.EndpointChain.isInitial_of_not_le]
