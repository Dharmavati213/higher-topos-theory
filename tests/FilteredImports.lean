import HigherToposTheory.Chapter5.RightExact
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
Narrow-import regressions for HTT §§5.3.1–5.3.2.
Run with `lake env lean -DwarningAsError=true tests/FilteredImports.lean`
after building the Book. The equivalence-core import is used only to show
that a witness is not a Kan complex.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v w

namespace FilteredImportTests

-- A filtered quasicategory that is not a Kan complex: the nerve of ℕ.
theorem isFiltered_nerve_nat : IsFiltered (nerve (ULift.{u} ℕ)) :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    S.toFinite.bddAbove

example : IsFiltered (nerve (ULift.{u} ℕ)) ∧ ¬ (nerve (ULift.{u} ℕ)).KanComplex := by
  refine ⟨isFiltered_nerve_nat, fun _ ↦ ?_⟩
  let e := nerve.edgeMk
    (homOfLE (show (ULift.up 0 : ULift.{u} ℕ) ≤ ULift.up 1 from ULift.up_le.2 (by decide)))
  have hm : e.edge ∈ (equivalenceCore (nerve (ULift.{u} ℕ))).obj (op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 _) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  exact (by decide : ¬ (1 : ℕ) ≤ 0) (ULift.up_le.1 (leOfHom (nerve.homEquiv ei.inv)))

-- The discrete two-point simplicial set, the nerve of a two-element
-- antichain, is a quasicategory that is not κ-filtered for any κ.
theorem not_isKappaFiltered_twoPoints {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ¬ IsKappaFiltered (nerve (ULift.{u} (Unit ⊕ Unit))) κ := by
  rw [isKappaFiltered_nerve_iff hκ]
  intro h
  obtain ⟨⟨b⟩, hb⟩ := h Set.univ (hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  have h₁ := ULift.up_le.1 (hb ⟨.inl ()⟩ trivial)
  have h₂ := ULift.up_le.1 (hb ⟨.inr ()⟩ trivial)
  cases b <;> simp_all

-- The epi bound, the subcomplex criterion and the change of the universe of κ.
example {X Y : SSet.{u}} (g : X ⟶ Y) [Epi g] {κ : Cardinal.{v}} (hX : HasCardinalLT X.N κ) :
    HasCardinalLT Y.N κ :=
  hasCardinalLT_nonDegenerate_of_epi g hX

example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      ∀ A : C.Subcomplex, HasCardinalLT (A : SSet.{u}).N κ →
        ∃ g : simplicialRightCone A ⟶ C, simplicialRightConeDiagram.app A ≫ g = A.ι :=
  isKappaFiltered_iff_subcomplex C κ

example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C (Cardinal.lift.{w} κ) ↔ IsKappaFiltered C κ :=
  isKappaFiltered_lift_iff C κ

-- The two-point nerve fails the subcomplex test.
example : ¬ ∀ A : (nerve (ULift.{u} (Unit ⊕ Unit))).Subcomplex,
    HasCardinalLT (A : SSet.{u}).N Cardinal.aleph0.{u} →
      ∃ g : simplicialRightCone A ⟶ nerve (ULift.{u} (Unit ⊕ Unit)),
        simplicialRightConeDiagram.app A ≫ g = A.ι := fun h ↦
  not_isKappaFiltered_twoPoints Cardinal.isRegular_aleph0
    ((isKappaFiltered_iff_subcomplex _ _).2 ⟨inferInstance, Cardinal.isRegular_aleph0, h⟩)

-- `Idem` is κ-filtered for every regular κ (Example 5.3.1.9).
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (LeanFormalizations.Quasicategories.Idem : SSet.{u}) κ :=
  isKappaFiltered_idem hκ

-- Remark 5.3.1.17, for a final object in the sense of Definition 1.2.12.1.
example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (y : C _⦋0⦌) (hy : SimplicialMap.IsHFinal y) : IsKappaFiltered C κ :=
  isKappaFiltered_of_isHFinal hκ y hy

-- Lemma 5.3.1.21 for a vertex of the nerve of ℕ.
example (n : ℕ) :
    IsFiltered (simplicialUndercategory
      (SSet.const (ComposableArrows.mk₀ (ULift.up.{u} n)) : (Δ[0] : SSet.{u}) ⟶ nerve _)) :=
  isFiltered_nerve_nat.simplicialUndercategory ((hasCardinalLT_aleph0_iff _).2 inferInstance) _

-- A right exact functor and a functor that is not right exact.
example : IsRightExact (prod.fst :
    nerve (ULift.{u} ℕ) ⨯ nerve (ULift.{u} ℕ) ⟶ nerve (ULift.{u} ℕ)) :=
  (isKappaRightExact_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaRightExact_prodFst
      ((isKappaFiltered_iff_shared _ _).1 isFiltered_nerve_nat))

example : ¬ IsRightExact (prod.fst :
    nerve (ULift.{u} ℕ) ⨯ nerve (ULift.{u} (Unit ⊕ Unit)) ⟶ nerve (ULift.{u} ℕ)) := by
  rw [IsRightExact, isKappaRightExact_iff_shared,
    LeanFormalizations.Quasicategories.isKappaRightExact_prodFst_iff
      (ComposableArrows.mk₀ (ULift.up 0)),
    ← isKappaFiltered_iff_shared]
  exact not_isKappaFiltered_twoPoints Cardinal.isRegular_aleph0

-- Remark 5.3.2.2.
example {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G κ ↔ IsKappaRightExact (SSet.opFunctor.map G) κ :=
  isKappaLeftExact_iff_op G κ

end FilteredImportTests

-- HTT Remark 5.3.1.17.
#print axioms HigherToposTheory.isKappaFiltered_of_isFinal
#print axioms HigherToposTheory.isKappaFiltered_of_isHFinal
