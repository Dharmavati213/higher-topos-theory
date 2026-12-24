module

import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape

/-!
# Examples for sheaves on finite Alexandrov spaces (HTT Remark 7.1.0.2)

Concrete witnesses for `HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape`:
* the hypotheses of the finite Alexandrov results are met by the four-point crown, whose
  topology is the upper Alexandrov topology by definition;
* the twisted local system with one moving edge `a ≤ c` and the untwisted local system give
  different path components of `Γ(P; Δ N(B C₂))`, while two moving edges cancel;
* no map from `[P, |N(B C₂)|]` onto these components exists.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.AlexandrovCrown
open HigherToposTheory.FiniteAlexandrovSheafShape

-- The crown's topology is its upper Alexandrov topology, and it is finite, so restriction of sheaves
-- on the crown to its four principal opens is a categorical equivalence onto `Fun(N(P), 𝒮)`.
example : SSet.categoricalEquivalences
    (principalRestriction (Q := P) (fun _ ↦ Iff.rfl)) := by
  have : Finite P := Finite.of_injective
    (fun x : P ↦ (P.casesOn x 0 1 2 3 : Fin 4)) (by
      intro x y h
      cases x <;> cases y <;> first | rfl | exact absurd h (by decide))
  exact categoricalEquivalences_principalRestriction _

-- A local system with the single moving edge `a ≤ c` is isomorphic to `norm true`, so its class
-- is the twisted one. Under any identification of `π₀ Γ(P; Δ N(B C₂))` with the homotopy classes,
-- it and the untwisted system give different components.
example (e : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
      (simplicialMapClasses (nerve P)).obj (nerve B)) :
    e.symm (simplicialMapClass (nerveMap (norm false))) ≠
      e.symm (simplicialMapClass (nerveMap (norm true))) :=
  fun h ↦ simplicialMapClass_norm_ne (e.symm.injective h)

-- Every component is the untwisted or the twisted one.
example (e : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
      (simplicialMapClasses (nerve P)).obj (nerve B))
    (x : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    x = e.symm (simplicialMapClass (nerveMap (norm false))) ∨
      x = e.symm (simplicialMapClass (nerveMap (norm true))) := by
  rcases simplicialMapClass_eq_norm (e x) with h | h
  · exact .inl (by rw [← h, Equiv.symm_apply_apply])
  · exact .inr (by rw [← h, Equiv.symm_apply_apply])

-- The real line is a path-connected `T₁` target different from `|N(B C₂)|`; no map from the
-- homotopy classes `P ⟶ ℝ` onto `π₀ Γ(P; Δ N(B C₂))` exists either.
example (φ : Quot (@ContinuousMap.Homotopic P ℝ _ _) →
      SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    ¬ Function.Surjective φ :=
  not_surjective_crown_globalSections φ
