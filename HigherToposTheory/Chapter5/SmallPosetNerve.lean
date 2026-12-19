module

public import HigherToposTheory.Chapter5.Filtered
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Small poset nerves and the forward poset test for filteredness

For any infinite cardinal `κ`, a partially ordered set has fewer than `κ` elements
exactly when its nerve has fewer than `κ` nondegenerate simplices. This supplies the
size bound in the forward implication of HTT Remark 5.3.1.12
(April 9, 2017, printed p. 383,
[PDF p. 401](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)).
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u v

namespace HigherToposTheory

variable {A : Type u} [PartialOrder A]

private def posetNerveVertexFinset (s : (nerve A).N) : Finset A :=
  Finset.univ.map ⟨s.simplex.obj,
    (PartialOrder.mem_nerve_nonDegenerate_iff_injective s.simplex).1 s.nonDegenerate⟩

private theorem coe_posetNerveVertexFinset (s : (nerve A).N) :
    (posetNerveVertexFinset s : Set A) = Set.range s.simplex.obj := by
  simp [posetNerveVertexFinset]

private theorem posetNerveVertexFinset_injective :
    Function.Injective (posetNerveVertexFinset (A := A)) := by
  intro s t h
  have hr : Set.range s.simplex.obj = Set.range t.simplex.obj := by
    rw [← coe_posetNerveVertexFinset s, ← coe_posetNerveVertexFinset t, h]
  apply SSet.N.subcomplex_injective
  exact le_antisymm
    ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hr.le)
    ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hr.ge)

/-- For an infinite cardinal, a poset and the nondegenerate simplices of its nerve
satisfy the same strict cardinality bound. The forward size estimate uses the fact
that a nondegenerate simplex in a poset nerve is determined by its finite vertex set. -/
theorem hasCardinalLT_nonDegenerate_posetNerve_iff {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) : HasCardinalLT (nerve A).N κ ↔ HasCardinalLT A κ := by
  constructor
  · intro h
    let vertex (a : A) : (nerve A).N :=
      SSet.N.mk (nerveEquiv.symm a) (by
        rw [SSet.nonDegenerate_zero]
        exact Set.mem_univ _)
    apply h.of_injective vertex
    intro a b hab
    apply (nerveEquiv : (nerve A) _⦋0⦌ ≃ A).symm.injective
    apply (SSet.S.ext_iff (X := nerve A) (nerveEquiv.symm a) (nerveEquiv.symm b)).1
    exact congrArg SSet.N.toS hab
  · intro h
    have hFinset : HasCardinalLT (Finset A) κ := by
      cases finite_or_infinite A with
      | inl hFinite =>
        let _ := Fintype.ofFinite A
        exact hasCardinalLT_of_finite _ _ hκ
      | inr hInfinite =>
        simpa only [HasCardinalLT, Cardinal.mk_finset_of_infinite A] using h
    exact hFinset.of_injective _ posetNerveVertexFinset_injective

/-- The forward implication of HTT Remark 5.3.1.12. A diagram indexed by the nerve
of a `κ`-small poset in a `κ`-filtered ∞-category extends over its Book right cone. -/
theorem IsKappaFiltered.extend_posetNerve {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (hA : HasCardinalLT A κ) (f : nerve A ⟶ C) :
    ∃ g : simplicialRightCone (nerve A) ⟶ C,
      simplicialRightConeDiagram.app (nerve A) ≫ g = f :=
  hC.2.2 ((hasCardinalLT_nonDegenerate_posetNerve_iff hC.2.1.aleph0_le).2 hA) f

end HigherToposTheory
