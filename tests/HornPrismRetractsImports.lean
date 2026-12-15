import HigherToposTheory.Chapter2.HornPrismRetracts

/-!
Narrow-import regressions for the horn-prism retracts shared by HTT Propositions 2.1.2.6 and
2.3.2.1. The module imports only Mathlib. Run with
`lake env lean -DwarningAsError=true tests/HornPrismRetractsImports.lean` after building the Book.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory.HornPrism
open scoped Simplicial

universe u

namespace HornPrismRetractsImportTests

-- No other Book module and no shared-library module is imported.
run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if (`LeanFormalizations).isPrefixOf m || ((`HigherToposTheory).isPrefixOf m &&
        m != `HigherToposTheory.Chapter2.HornPrismRetracts) then
      throwError "unexpected import {m}"

-- The vertex map may land in any standard simplex.
example {n m k : ℕ} (φ : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1)) :
    (Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ Δ[k] :=
  retraction φ

-- The left-horn fold and its section at the terminal endpoint.
example {n : ℕ} (i : Fin (n + 1)) :
    section_.{u} (OrderHom.const (Fin (n + 2)) (1 : Fin 2)) ≫ retraction (leftHornFold i) =
      𝟙 _ :=
  section_retraction_leftHornFold i

example {n : ℕ} (i : Fin (n + 1)) :
    section_.{u} (OrderHom.const (Fin (n + 2)) (1 : Fin 2)) ≫ retraction (leftHornFold i) =
      𝟙 _ :=
  section_retraction fun a => by simp [leftHornFold_apply]

-- A compatible pair exhibits a horn as a retract of its prism with any `T ⊆ Δᵐ`.
noncomputable example {n m : ℕ} {i : Fin (n + 1)} (T : (Δ[m] : SSet.{u}).Subcomplex)
    {φ : Fin (n + 1) × Fin (m + 1) →o Fin (n + 1)} {g : Fin (n + 1) →o Fin (m + 1)}
    (h : ∀ a, φ (a, g a) = a) (hφ : ∀ a, φ a = a.1 ∨ φ a = i)
    (hT : ∀ ⦃d : ℕ⦄ (y : (Δ[m] : SSet.{u}) _⦋d⦌), y ∈ T.obj (op ⦋d⦌) →
      ∃ b ≠ i, ∀ a j, φ (a, y j) ≠ b) :
    RetractArrow (horn n i).ι ((horn n i).unionProd T).ι :=
  retractArrowOfSection (section_retraction h) (range_le_unionProd _ _ (section_fst g))
    (range_retraction_le T hφ hT)

-- Lifting against the prisms gives lifting against every pushout-product with `T ⊆ Y`.
example {Y : SSet.{u}} (T : Y.Subcomplex) {X Z : SSet.{u}} {p : X ⟶ Z}
    (hp : ∀ k : ℕ, HasLiftingProperty ((boundary k).unionProd T).ι p) {A B : SSet.{u}}
    (f : A ⟶ B) [Mono f] : HasLiftingProperty (f □ T.ι).hom p :=
  pushoutProduct_hasLiftingProperty T hp f

end HornPrismRetractsImportTests
