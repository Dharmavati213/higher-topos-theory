import HigherToposTheory

/-! Root-import regressions for HTT §§5.3.1–5.3.2. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v w

namespace FilteredTests

-- Definition 5.3.1.7: right cones on all diagrams with fewer than κ
-- nondegenerate simplices, for a regular κ in an independent universe.
example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ f : K ⟶ C,
        ∃ g : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ g = f :=
  Iff.rfl

example (K : SSet.{u}) (κ : Cardinal.{v}) :
    LeanFormalizations.Quasicategories.IsKappaSmall K κ ↔ HasCardinalLT K.N κ :=
  Iff.rfl

example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ LeanFormalizations.Quasicategories.IsKappaFiltered C κ :=
  isKappaFiltered_iff_shared C κ

-- The universe of the cardinal is irrelevant.
example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C (Cardinal.lift.{w} κ) ↔ IsKappaFiltered C κ :=
  isKappaFiltered_lift_iff C κ

example {A B : SSet.{u}} (F : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaRightExact F (Cardinal.lift.{w} κ) ↔ IsKappaRightExact F κ :=
  isKappaRightExact_lift_iff F κ

-- Filtered means ℵ₀-filtered, and ℵ₀-small shapes are the finite ones.
example (C : SSet.{u}) : IsFiltered C ↔ IsKappaFiltered C Cardinal.aleph0.{u} := Iff.rfl

example (C : SSet.{u}) :
    IsFiltered C ↔ C.Quasicategory ∧ ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ f : K ⟶ C,
      ∃ g : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ g = f :=
  isFiltered_iff C

-- Only the κ-small simplicial subsets of C matter.
example (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      ∀ A : C.Subcomplex, HasCardinalLT (A : SSet.{u}).N κ →
        ∃ g : simplicialRightCone A ⟶ C, simplicialRightConeDiagram.app A ≫ g = A.ι :=
  isKappaFiltered_iff_subcomplex C κ

-- The image of a κ-small diagram is κ-small.
example {K C : SSet.{u}} {κ : Cardinal.{v}} (f : K ⟶ C) (hK : HasCardinalLT K.N κ) :
    HasCardinalLT (Subcomplex.range f : SSet.{u}).N κ :=
  hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange f) hK

theorem not_hasCardinalLT_nerve_nat :
    ¬ HasCardinalLT (nerve (ULift.{u} ℕ)).N Cardinal.aleph0.{u} := by
  rw [hasCardinalLT_aleph0_iff]
  intro _
  let φ : ULift.{u} ℕ → (nerve (ULift.{u} ℕ)).N := fun n ↦
    SSet.N.mk (ComposableArrows.mk₀ n) (by rw [SSet.nonDegenerate_zero]; trivial)
  have hφ : Function.Injective φ := fun a b h ↦ by
    have h' : (ComposableArrows.mk₀ a : nerve (ULift.{u} ℕ) _⦋0⦌) = ComposableArrows.mk₀ b :=
      (SSet.S.ext_iff _ _).1 ((SSet.N.ext_iff (φ a) (φ b)).1 h)
    exact congrArg (fun F : ComposableArrows (ULift.{u} ℕ) 0 ↦ F.obj 0) h'
  have := Finite.of_injective φ hφ
  exact not_finite (ULift.{u} ℕ)

-- The bound needs an epimorphism: a vertex of the nerve of `ℕ` is a finite
-- diagram whose target is infinite.
example : ¬ ∀ {X Y : SSet.{u}}, (X ⟶ Y) → HasCardinalLT X.N Cardinal.aleph0.{u} →
    HasCardinalLT Y.N Cardinal.aleph0.{u} := fun h ↦
  not_hasCardinalLT_nerve_nat
    (h (SSet.const (ComposableArrows.mk₀ (ULift.up 0)) : (Δ[0] : SSet.{u}) ⟶ nerve _)
      ((hasCardinalLT_aleph0_iff _).2 inferInstance))

/-! The nerve of `ℕ` is filtered but not a Kan complex. -/

theorem isFiltered_nerve_nat : IsFiltered (nerve (ULift.{u} ℕ)) := by
  apply (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
  intro S hS
  have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  exact S.toFinite.bddAbove

-- The same holds with ℵ₀ taken in any universe.
example : IsKappaFiltered (nerve (ULift.{u} ℕ)) Cardinal.aleph0.{v} :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    S.toFinite.bddAbove

theorem not_kanComplex_nerve_nat : ¬ (nerve (ULift.{u} ℕ)).KanComplex := by
  intro _
  let e := nerve.edgeMk
    (homOfLE (show (ULift.up 0 : ULift.{u} ℕ) ≤ ULift.up 1 from ULift.up_le.2 (by decide)))
  have hm : e.edge ∈ (equivalenceCore (nerve (ULift.{u} ℕ))).obj (op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 _) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  exact (by decide : ¬ (1 : ℕ) ≤ 0) (ULift.up_le.1 (leOfHom (nerve.homEquiv ei.inv)))

-- It has no greatest element, so it has no final object and Remark 5.3.1.17
-- does not apply.
example : ¬ ∃ b : ULift.{u} ℕ, ∀ a, a ≤ b :=
  fun ⟨b, hb⟩ ↦ Nat.not_succ_le_self b.down (ULift.up_le.1 (hb ⟨b.down + 1⟩))

/-! The discrete two-point simplicial set is a Kan quasicategory that is not filtered. -/

/-- A two-element antichain. Its nerve is the discrete simplicial set on two points. -/
abbrev TwoPoints := ULift.{u} (Unit ⊕ Unit)

theorem not_isKappaFiltered_nerve_twoPoints {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ¬ IsKappaFiltered (nerve TwoPoints.{u}) κ := by
  rw [isKappaFiltered_nerve_iff hκ]
  intro h
  obtain ⟨⟨b⟩, hb⟩ := h Set.univ (hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  have h₁ := ULift.up_le.1 (hb ⟨.inl ()⟩ trivial)
  have h₂ := ULift.up_le.1 (hb ⟨.inr ()⟩ trivial)
  cases b <;> simp_all

-- The subcomplex form of Definition 5.3.1.7 fails for it as well.
example : ¬ ∀ A : (nerve TwoPoints.{u}).Subcomplex,
    HasCardinalLT (A : SSet.{u}).N Cardinal.aleph0.{u} →
      ∃ g : simplicialRightCone A ⟶ nerve TwoPoints.{u},
        simplicialRightConeDiagram.app A ≫ g = A.ι := fun h ↦
  not_isKappaFiltered_nerve_twoPoints Cardinal.isRegular_aleph0
    ((isKappaFiltered_iff_subcomplex _ _).2 ⟨inferInstance, Cardinal.isRegular_aleph0, h⟩)

example : (nerve TwoPoints.{u}).Quasicategory := inferInstance

-- The constant simplicial set on two points has no edge between distinct
-- vertices, so it is not κ-filtered for any κ.
example {κ : Cardinal.{v}} :
    ¬ IsKappaFiltered ((SimplicialObject.const (Type u)).obj (ULift.{u} Bool)) κ := by
  intro h
  have h' := (isKappaFiltered_iff_shared _ κ).1 h
  obtain ⟨apex, edges⟩ := h'.exists_commonTarget (A := ULift.{u} Bool)
    (hasCardinalLT_of_finite _ κ h'.isRegular.aleph0_le) id
  obtain ⟨e₀⟩ := edges ⟨false⟩
  obtain ⟨e₁⟩ := edges ⟨true⟩
  have h₀ : (⟨false⟩ : ULift.{u} Bool) = apex := e₀.src_eq.symm.trans e₀.tgt_eq
  have h₁ : (⟨true⟩ : ULift.{u} Bool) = apex := e₁.src_eq.symm.trans e₁.tgt_eq
  exact Bool.false_ne_true (congrArg ULift.down (h₀.trans h₁.symm))

/-! Examples 5.3.1.8 and 5.3.1.9 and Lemma 5.3.1.21. -/

example {A : Type u} [PartialOrder A] [OrderTop A] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve A) κ :=
  (isKappaFiltered_nerve_iff hκ).2 fun _ _ ↦ ⟨⊤, fun _ _ ↦ le_top⟩

example {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (LeanFormalizations.Quasicategories.Idem : SSet.{u}) κ :=
  isKappaFiltered_idem hκ

example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (r : simplicialRightCone C ⟶ C) (hr : simplicialRightConeDiagram.app C ≫ r = 𝟙 C) :
    IsKappaFiltered C κ :=
  isKappaFiltered_of_retraction hκ r hr

/-! Remark 5.3.1.17, for a final object in the sense of Definition 1.2.12.1. -/

example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (y : C _⦋0⦌) (hy : SimplicialMap.IsHFinal y) : IsKappaFiltered C κ :=
  isKappaFiltered_of_isHFinal hκ y hy

-- Vertex 1 of the walking arrow is final in that sense, so `Δ[1]` is κ-filtered for every
-- regular κ, in particular filtered.
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaFiltered (Δ[1] : SSet.{u}) κ :=
  isKappaFiltered_of_isHFinal hκ _ isHFinal_stdSimplex_one

example : IsFiltered (Δ[1] : SSet.{u}) :=
  isKappaFiltered_of_isHFinal Cardinal.isRegular_aleph0 _ isHFinal_stdSimplex_one

-- The undercategory of a vertex of the nerve of ℕ is filtered.
example (n : ℕ) :
    IsFiltered (simplicialUndercategory
      (SSet.const (ComposableArrows.mk₀ (ULift.up.{u} n)) : (Δ[0] : SSet.{u}) ⟶ nerve _)) :=
  isFiltered_nerve_nat.simplicialUndercategory
    ((hasCardinalLT_aleph0_iff _).2 inferInstance) _

-- The first assertion of Remark 5.3.1.11.
example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered C κ ↔ ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ C,
      Nonempty ((simplicialUndercategory p) _⦋0⦌) :=
  isKappaFiltered_iff_nonempty_simplicialUndercategory C hκ

/-! κ-right exactness (Definition 5.3.2.1). -/

example {A B : SSet.{u}} (F : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaRightExact F κ ↔ A.Quasicategory ∧ B.Quasicategory ∧ κ.IsRegular ∧
      ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ B), IsRightFibration p → IsKappaFiltered E κ →
        IsKappaFiltered (pullback F p) κ :=
  Iff.rfl

example {A B : SSet.{u}} (F : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaRightExact F κ ↔ LeanFormalizations.Quasicategories.IsKappaRightExact F κ :=
  isKappaRightExact_iff_shared F κ

private abbrev Nat' := nerve (ULift.{u} ℕ)

-- Projection away from a filtered factor is right exact.
example : IsRightExact (prod.fst : Nat'.{u} ⨯ Nat'.{u} ⟶ Nat'.{u}) :=
  (isKappaRightExact_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaRightExact_prodFst
      ((isKappaFiltered_iff_shared _ _).1 isFiltered_nerve_nat))

-- Projection away from the discrete two-point factor is not right exact.
example : ¬ IsRightExact (prod.fst : Nat'.{u} ⨯ nerve TwoPoints.{u} ⟶ Nat'.{u}) := by
  rw [IsRightExact, isKappaRightExact_iff_shared,
    LeanFormalizations.Quasicategories.isKappaRightExact_prodFst_iff
      (ComposableArrows.mk₀ (ULift.up 0)),
    ← isKappaFiltered_iff_shared]
  exact not_isKappaFiltered_nerve_twoPoints Cardinal.isRegular_aleph0

-- Isomorphisms and composites (Proposition 5.3.2.4).
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaRightExact (𝟙 Nat'.{u} ≫ 𝟙 Nat'.{u}) κ :=
  (isKappaRightExact_of_isIso hκ _).comp (isKappaRightExact_of_isIso hκ _)

-- The forward implication of Proposition 5.3.2.5.
example {A B : SSet.{u}} {F : A ⟶ B} {κ : Cardinal.{v}} (hF : IsKappaRightExact F κ)
    (y : B _⦋0⦌) :
    IsKappaFiltered
      (pullback F (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))) κ :=
  hF.isKappaFiltered_pullback_simplicialOvercategoryProjection y

-- Remark 5.3.2.2: left exactness is right exactness of the opposite.
example {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G κ ↔ IsKappaRightExact (SSet.opFunctor.map G) κ :=
  isKappaLeftExact_iff_op G κ

example {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G κ ↔ A.Quasicategory ∧ B.Quasicategory ∧ κ.IsRegular ∧
      ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ B), IsLeftFibration p → IsKappaFiltered E.op κ →
        IsKappaFiltered (pullback G p).op κ :=
  Iff.rfl

end FilteredTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_of_isFinal,
  ``HigherToposTheory.isKappaFiltered_of_isHFinal]
