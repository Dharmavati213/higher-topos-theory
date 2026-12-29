module

public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter5.Filtered
public import Mathlib.CategoryTheory.Category.ULift

/-!
# The universe bound for a cofinal filtered poset

The proof of [HTT Proposition 5.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=404)
uses a set of cardinality at least `κ` for the codiscrete labels. The universe
of the resulting poset matters when `κ` can lie above the simplicial universe.

If `κ` is at least the universe cardinal of `u`, a `κ`-filtered poset in
`Type u` has a greatest element. For a diagram of that poset in the walking
idempotent, the arrows `1` and `e` at the greatest element give distinct
components of the comma nerve. The Book form of Quillen's Theorem A then
rules out cofinality. The walking-idempotent nerve itself is `κ`-filtered for
every regular `κ` by HTT Example 5.3.1.9. Thus the cofinal poset of the
proposition cannot always be taken in the same universe as the input nerve.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Cardinal Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

attribute [local instance] uliftCategory

private def walkingIdempotentNerveLiftIso :
    nerve (ULift.{u} WalkingIdempotent.{u}) ≅ Idem.{u} where
  hom := { app n := ↾fun c ↦ (ULift.downFunctor.mapComposableArrows n.unop.len).obj c }
  inv := { app n := ↾fun c ↦ (ULift.upFunctor.mapComposableArrows n.unop.len).obj c }
  hom_inv_id := by ext n : 1; rfl
  inv_hom_id := by ext n : 1; rfl

variable {A : Type u} [PartialOrder A] (F : A ⥤ ULift.{u} WalkingIdempotent.{u})
  (t : A) (ht : ∀ a, a ≤ t)

/-- Label each component in the comma nerve by the endomorphism reached
after transporting its arrow to the greatest element. -/
def walkingIdempotentCommaLabel :
    π₀ (nerve (StructuredArrow (ULift.up (SingleObj.star _)) F)) →
      (ULift.up (SingleObj.star _) ⟶ F.obj t) :=
  π₀.lift (fun x ↦
    let a := nerveEquiv x
    a.hom ≫ F.map (homOfLE (ht a.right))) (fun _ _ e ↦ by
      let f := nerve.homEquiv e
      dsimp only
      rw [← StructuredArrow.w f, Category.assoc, ← F.map_comp]
      congr 2)

/-- The label on the component of a comma object is its arrow composed
with the map to the greatest element. -/
@[simp]
theorem walkingIdempotentCommaLabel_apply
    (x : StructuredArrow (ULift.up (SingleObj.star _)) F) :
    walkingIdempotentCommaLabel F t ht (π₀.mk (nerveEquiv.symm x)) =
      x.hom ≫ F.map (homOfLE (ht x.right)) := by
  let y := nerveEquiv (nerveEquiv.symm x)
  change y.hom ≫ F.map (homOfLE (ht y.right)) = _
  have hy : y = x := Equiv.apply_symm_apply _ _
  rw [hy]

/-- At the greatest element the label is the original comma arrow. -/
theorem walkingIdempotentCommaLabel_mk
    (g : ULift.up (SingleObj.star _) ⟶ F.obj t) :
    walkingIdempotentCommaLabel F t ht (π₀.mk (nerveEquiv.symm
      (StructuredArrow.mk (T := F) g))) = g := by
  have ht' : homOfLE (ht t) = 𝟙 t := Subsingleton.elim _ _
  rw [walkingIdempotentCommaLabel_apply]
  change g ≫ F.map (homOfLE (ht t)) = g
  rw [ht', F.map_id, Category.comp_id]

private theorem not_isCofinal_nerveMap_walkingIdempotent (F : A ⥤ ULift.{u} WalkingIdempotent.{u})
    (t : A) (ht : ∀ a, a ≤ t) : ¬ IsCofinal (nerveMap F) := by
  intro h
  let C := StructuredArrow (ULift.up (SingleObj.star _)) F
  have hc : IsWeaklyContractible (nerve C) := (isCofinal_nerveMap_iff F).1 h _
  let p := stdSimplex.isTerminalObj₀.from (nerve C)
  have hp : IsIso (π₀Functor.map p) :=
    simplicialGeometricWeakEquivalences_invertedBy_components p hc
  have htarget : Subsingleton (π₀ (Δ[0] : SSet.{u})) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective (by apply Fin.ext; omega))⟩
  have hinj : Function.Injective (mapπ₀ p) :=
    ((isIso_iff_bijective (π₀Functor.map p)).1 hp).injective
  have hsub : Subsingleton (π₀ (nerve C)) := ⟨fun _ _ ↦ hinj (htarget.elim _ _)⟩
  let x : C := StructuredArrow.mk (Y := t) (T := F) ⟨WalkingIdempotentEnd.identity⟩
  let y : C := StructuredArrow.mk (Y := t) (T := F) ⟨WalkingIdempotentEnd.idempotent⟩
  have he := congrArg (walkingIdempotentCommaLabel F t ht)
    (hsub.elim (π₀.mk (nerveEquiv.symm x)) (π₀.mk (nerveEquiv.symm y)))
  have he' := (walkingIdempotentCommaLabel_mk F t ht
      ⟨WalkingIdempotentEnd.identity⟩).symm.trans
    (he.trans (walkingIdempotentCommaLabel_mk F t ht ⟨WalkingIdempotentEnd.idempotent⟩))
  exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down he')

/-- Above the universe bound, no `κ`-filtered poset in `Type u` has
a cofinal nerve map to the walking-idempotent nerve in `SSet.{u}`. -/
theorem not_isCofinal_idem_of_univ_le {κ : Cardinal.{max (u + 1) v}}
    (hκu : Cardinal.univ.{u, v} ≤ κ) {A : Type u} [PartialOrder A]
    (hA : IsKappaFiltered (nerve A) κ) (f : nerve A ⟶ Idem.{u}) :
    ¬ IsCofinal f := by
  intro hf
  have hsmall : HasCardinalLT (Set.univ : Set A) κ := HasCardinalLT.of_le (by
    unfold HasCardinalLT
    rw [← Cardinal.lift_umax.{max (u + 1) v, u}, Cardinal.lift_id]
    exact Cardinal.lift_lt_univ'.{u, v} _) hκu
  obtain ⟨t, ht⟩ := (isKappaFiltered_nerve_iff hA.2.1).1 hA Set.univ hsmall
  let e := walkingIdempotentNerveLiftIso.{u}
  let g : Cat.of A ⟶ Cat.of (ULift.{u} WalkingIdempotent.{u}) :=
    nerveFunctor.fullyfaithful.{u}.preimage (f ≫ e.inv)
  have hg : nerveMap g.toFunctor = f ≫ e.inv :=
    nerveFunctor.fullyfaithful.map_preimage (X := Cat.of A)
      (Y := Cat.of (ULift.{u} WalkingIdempotent.{u})) (f ≫ e.inv)
  have hcofinal : IsCofinal (nerveMap g.toFunctor) := by
    rw [hg]
    exact hf.comp (isCofinal_of_isIso e.inv)
  exact not_isCofinal_nerveMap_walkingIdempotent (A := A) g.toFunctor t
    (fun a ↦ ht a (Set.mem_univ a)) hcofinal

/-- At such a regular cardinal the walking-idempotent nerve is a
`κ`-filtered example with no same-universe cofinal `κ`-filtered poset. -/
theorem idem_sameUniverse_poset_obstruction {κ : Cardinal.{max (u + 1) v}}
    (hκu : Cardinal.univ.{u, v} ≤ κ) (hκ : κ.IsRegular) :
    IsKappaFiltered (Idem : SSet.{u}) κ ∧
      ¬ ∃ (A : Type u) (_ : PartialOrder A),
        IsKappaFiltered (nerve A) κ ∧ ∃ f : nerve A ⟶ Idem.{u}, IsCofinal f := by
  refine ⟨isKappaFiltered_idem hκ, ?_⟩
  rintro ⟨A, _, hA, f, hf⟩
  exact not_isCofinal_idem_of_univ_le hκu hA f hf

end

end HigherToposTheory
