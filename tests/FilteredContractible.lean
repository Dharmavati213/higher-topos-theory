import HigherToposTheory

/-!
Root-import regressions for HTT Lemma 5.3.1.20.
Run with `lake env lean -DwarningAsError=true tests/FilteredContractible.lean`
after building the Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace FilteredContractibleTests

-- Weak contractibility is the geometric notion of HTT p. 19.
example (X : SSet.{u}) : IsWeaklyContractible X ↔
    IsWeakHomotopyEquivalence (toTop.map (stdSimplex.isTerminalObj₀.from X)).hom :=
  Iff.rfl

-- Lemma 5.3.1.20, and the same conclusion for every regular κ.
example {C : SSet.{u}} (hC : IsFiltered C) : IsWeaklyContractible C :=
  hC.isWeaklyContractible

example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) :
    IsWeaklyContractible C :=
  hC.isWeaklyContractible

-- The argument uses no horn filling: right cones on finite diagrams suffice.
example {X : SSet.{u}} (h : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ f : K ⟶ X,
    ∃ g : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ g = f) :
    IsWeaklyContractible X :=
  isWeaklyContractible_of_extend_simplicialRightCone h

-- More generally, any weakly contractible factor of each finite simplicial subset suffices.
example {X : SSet.{u}}
    (h : ∀ A : X.Subcomplex, SSet.Finite A → ∃ (W : SSet.{u}) (i : (A : SSet.{u}) ⟶ W)
      (g : W ⟶ X), IsWeaklyContractible W ∧ i ≫ g = A.ι) :
    IsWeaklyContractible X :=
  isWeaklyContractible_of_finite_factorization h

/-! ### Directed posets -/

-- The nerve of a nonempty directed poset is filtered (Example 5.3.1.8),
-- hence weakly contractible.
theorem isFiltered_nerve_of_directed (A : Type u) [PartialOrder A] [IsDirectedOrder A]
    [Nonempty A] : IsFiltered (nerve A) :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    S.toFinite.bddAbove

example : IsWeaklyContractible (nerve (ULift.{u} ℕ)) :=
  (isFiltered_nerve_of_directed _).isWeaklyContractible

example (A : Type u) [PartialOrder A] [IsDirectedOrder A] [Nonempty A] :
    IsWeaklyContractible (nerve A) :=
  (isFiltered_nerve_of_directed A).isWeaklyContractible

/-! ### Negative control -/

/-- Which summand a vertex of the two-point nerve lies in. -/
def side (x : (nerve (ULift.{u} (Unit ⊕ Unit))) _⦋0⦌) : Bool :=
  (nerveEquiv x).down.isLeft

theorem side_eq_of_edge {x y : (nerve (ULift.{u} (Unit ⊕ Unit))) _⦋0⦌}
    (e : (nerve (ULift.{u} (Unit ⊕ Unit))).Edge x y) : side x = side y := by
  have hle := leOfHom (nerve.homEquiv e)
  unfold side
  generalize nerveEquiv x = p at hle ⊢
  generalize nerveEquiv y = q at hle ⊢
  obtain ⟨_ | _⟩ := p <;> obtain ⟨_ | _⟩ := q <;> simp_all [ULift.up_le]

-- The discrete two-point simplicial set has two components, so it is not
-- weakly contractible. By Lemma 5.3.1.20 it is therefore not filtered.
theorem not_isWeaklyContractible_twoPoints :
    ¬ IsWeaklyContractible (nerve (ULift.{u} (Unit ⊕ Unit))) := by
  intro h
  have hb := (isIso_iff_bijective _).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
  let a : (nerve (ULift.{u} (Unit ⊕ Unit))) _⦋0⦌ := nerveEquiv.symm (ULift.up (Sum.inl ()))
  let b : (nerve (ULift.{u} (Unit ⊕ Unit))) _⦋0⦌ := nerveEquiv.symm (ULift.up (Sum.inr ()))
  have hab : π₀.mk a = π₀.mk b := hb.1 (by
    change mapπ₀ _ (π₀.mk a) = mapπ₀ _ (π₀.mk b)
    rw [mapπ₀_mk, mapπ₀_mk]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  have := congrArg (π₀.lift side fun _ _ e ↦ side_eq_of_edge e) hab
  rw [π₀.lift_mk, π₀.lift_mk] at this
  simp [a, b, side] at this

example : ¬ IsFiltered (nerve (ULift.{u} (Unit ⊕ Unit))) :=
  fun h ↦ not_isWeaklyContractible_twoPoints h.isWeaklyContractible

/-! ### The converse fails -/

-- Two incomparable points below a common minimum: the nerve has an initial
-- object, so it is weakly contractible, but the two points have no upper bound.
example : IsWeaklyContractible (nerve (WithBot (ULift.{u} (Unit ⊕ Unit)))) ∧
    ¬ HigherToposTheory.IsFiltered (nerve (WithBot (ULift.{u} (Unit ⊕ Unit)))) := by
  refine ⟨isWeaklyContractible_nerve_of_isInitial (c := ⊥) (IsInitial.ofUnique _), ?_⟩
  rw [HigherToposTheory.IsFiltered, isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro h
  let x : WithBot (ULift.{u} (Unit ⊕ Unit)) := WithBot.some (ULift.up (Sum.inl ()))
  let y : WithBot (ULift.{u} (Unit ⊕ Unit)) := WithBot.some (ULift.up (Sum.inr ()))
  obtain ⟨c, hc⟩ := h {x, y} (hasCardinalLT_of_finite _ _ le_rfl)
  have h₁ := hc _ (Or.inl rfl)
  have h₂ := hc _ (Or.inr rfl)
  induction c using WithBot.recBotCoe with
  | bot => simp [x] at h₁
  | coe c =>
    obtain ⟨_ | _⟩ := c <;> simp_all [x, y, ULift.up_le]

end FilteredContractibleTests
