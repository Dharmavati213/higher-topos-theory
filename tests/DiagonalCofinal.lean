import HigherToposTheory

/-!
Root-import regressions for HTT Proposition 5.3.1.22.
Run with `lake env lean -DwarningAsError=true tests/DiagonalCofinal.lean`
after building the Book.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u v

namespace DiagonalCofinalTests

/-! ### The diagonal -/

-- The diagonal lands in the Book functor simplicial set of Notation 1.2.7.2 and is the
-- transpose of the projection `K × C ⟶ C`.
example (K C : SSet.{u}) : C ⟶ functorSimplicialSet K C := functorDiagonal K C

example (K C : SSet.{u}) : functorDiagonal K C = curry (snd K C) := rfl

-- It sends an object to the constant diagram at that object.
example (K C : SSet.{u}) (c : C _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C ((functorDiagonal K C).app (op ⦋0⦌) c) =
      SSet.const c :=
  functorSimplicialSetVertexEquiv_functorDiagonal K C c

/-! ### The converse of Proposition 5.3.1.22 -/

-- The printed hypothesis: the diagonal is cofinal for every `κ`-small `K`.
example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C)) :
    IsKappaFiltered C κ :=
  isKappaFiltered_of_isCofinal_functorDiagonal hκ h

-- The filtered case `κ = ℵ₀`.
example {C : SSet.{u}} [C.Quasicategory]
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N Cardinal.aleph0.{u} →
      IsCofinal (functorDiagonal K C)) :
    HigherToposTheory.IsFiltered C :=
  isKappaFiltered_of_isCofinal_functorDiagonal Cardinal.isRegular_aleph0 h

-- The weaker hypothesis that the proof uses: every `κ`-small diagram maps to a constant one.
example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ j : K ⟶ C,
      ∃ (c : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
        leftCylinderEndpoint 0 K ≫ w = j ∧ leftCylinderEndpoint 1 K ≫ w = SSet.const c) :
    IsKappaFiltered C κ :=
  isKappaFiltered_of_exists_cylinder hκ h

-- The extension step, for any quasicategory.
example {K Q : SSet.{u}} [Q.Quasicategory] (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (q : Q _⦋0⦌)
    (h₁ : leftCylinderEndpoint 1 K ≫ h = SSet.const q) :
    ∃ g : simplicialRightCone K ⟶ Q,
      simplicialRightConeDiagram.app K ≫ g = leftCylinderEndpoint 0 K ≫ h :=
  exists_simplicialRightCone_of_cylinder h q h₁

/-! ### The forward direction and the equivalence -/

-- Every `κ`-small diagonal of a `κ`-filtered ∞-category is cofinal.
example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) : IsCofinal (functorDiagonal K C) :=
  isCofinal_functorDiagonal_of_isKappaFiltered hC hK

-- The filtered case: every finite diagonal of a filtered ∞-category is cofinal.
example {C : SSet.{u}} (hC : HigherToposTheory.IsFiltered C) {K : SSet.{u}} [K.Finite] :
    IsCofinal (functorDiagonal K C) :=
  isCofinal_functorDiagonal_of_isKappaFiltered hC (hasCardinalLT_of_finite _ _ le_rfl)

-- The full statement of Proposition 5.3.1.22.
example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered C κ ↔
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C) :=
  isKappaFiltered_iff_isCofinal_functorDiagonal hκ

/-! ### A positive instance: the natural numbers -/

-- Finite sets of natural numbers are bounded above, so the nerve of `ℕ` is filtered
-- (HTT Example 5.3.1.8).
theorem isFiltered_nerve_nat : HigherToposTheory.IsFiltered (nerve ℕ) := by
  rw [HigherToposTheory.IsFiltered, isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro S hS
  have : Finite S := (hasCardinalLT_aleph0_iff _).1 hS
  obtain ⟨b, hb⟩ := (Set.toFinite S).bddAbove
  exact ⟨b, fun a ha ↦ hb ha⟩

-- The diagonals of `N(ℕ)` along `Δ¹` and along `∂Δ¹` are cofinal.
example : IsCofinal (functorDiagonal (Δ[1] : SSet.{0}) (nerve ℕ)) :=
  isCofinal_functorDiagonal_of_isKappaFiltered isFiltered_nerve_nat
    (hasCardinalLT_of_finite _ _ le_rfl)

example : IsCofinal (functorDiagonal (∂Δ[1] : SSet.{0}) (nerve ℕ)) :=
  isCofinal_functorDiagonal_of_isKappaFiltered isFiltered_nerve_nat
    (hasCardinalLT_of_finite _ _ le_rfl)

/-! ### The empty shape -/

-- `∂Δ[0]` has no simplices, so `Fun(∂Δ[0], C)` is a point.
example (n : SimplexCategoryᵒᵖ) : IsEmpty ((∂Δ[0] : SSet.{0}).obj n) :=
  ⟨fun z ↦ by simpa [boundary_zero] using z.2⟩

-- The forward direction for `K = ∅`: the map from `N(ℕ)` to the point is cofinal. Here the
-- cone in the proof sits on the image of `σ` alone.
example : IsCofinal (functorDiagonal (∂Δ[0] : SSet.{0}) (nerve ℕ)) :=
  isCofinal_functorDiagonal_of_isKappaFiltered isFiltered_nerve_nat
    (hasCardinalLT_of_finite _ _ le_rfl)

/-! ### A positive instance: the point -/

-- `Fun(K, Δ⁰)` is terminal, so every diagonal of `Δ⁰` is an isomorphism, hence cofinal.
theorem isCofinal_functorDiagonal_point (K : SSet.{u}) :
    IsCofinal (functorDiagonal K (Δ[0] : SSet.{u})) := by
  have hT : IsTerminal ((ihom K).obj (Δ[0] : SSet.{u})) :=
    stdSimplex.isTerminalObj₀.isTerminalObj (ihom K)
  have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ hT (functorDiagonal K Δ[0])
  exact isCofinal_of_isIso _

example {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaFiltered (Δ[0] : SSet.{u}) κ :=
  isKappaFiltered_of_isCofinal_functorDiagonal hκ fun K _ ↦ isCofinal_functorDiagonal_point K

/-! ### Negative control -/

/-- Two incomparable points below a common minimum. -/
abbrev Vee : Type u := WithBot (ULift.{u} (Unit ⊕ Unit))

-- The nerve has an initial object, so it is weakly contractible, but the two maximal points
-- have no upper bound, so it is not filtered.
theorem not_isFiltered_nerve_vee : ¬ HigherToposTheory.IsFiltered (nerve Vee.{u}) := by
  rw [HigherToposTheory.IsFiltered, isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro h
  let x : Vee.{u} := WithBot.some (ULift.up (Sum.inl ()))
  let y : Vee.{u} := WithBot.some (ULift.up (Sum.inr ()))
  obtain ⟨c, hc⟩ := h {x, y} (hasCardinalLT_of_finite _ _ le_rfl)
  have h₁ := hc _ (Or.inl rfl)
  have h₂ := hc _ (Or.inr rfl)
  induction c using WithBot.recBotCoe with
  | bot => simp [x] at h₁
  | coe c =>
    obtain ⟨_ | _⟩ := c <;> simp_all [x, y, ULift.up_le]

example : IsWeaklyContractible (nerve Vee.{u}) :=
  isWeaklyContractible_nerve_of_isInitial (c := ⊥) (IsInitial.ofUnique _)

-- By the converse of Proposition 5.3.1.22, some finite diagram shape has a diagonal that is
-- not cofinal.
example : ∃ K : SSet.{u}, HasCardinalLT K.N Cardinal.aleph0.{u} ∧
    ¬ IsCofinal (functorDiagonal K (nerve Vee.{u})) := by
  by_contra! h
  exact not_isFiltered_nerve_vee
    (isKappaFiltered_of_isCofinal_functorDiagonal Cardinal.isRegular_aleph0 h)

-- The same conclusion through the equivalence.
example : ¬ ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N Cardinal.aleph0.{u} →
    IsCofinal (functorDiagonal K (nerve Vee.{u})) := fun h ↦
  not_isFiltered_nerve_vee
    ((isKappaFiltered_iff_isCofinal_functorDiagonal Cardinal.isRegular_aleph0).2 h)

end DiagonalCofinalTests
