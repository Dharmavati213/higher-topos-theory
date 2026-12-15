import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
Narrow-import regressions for HTT Proposition 3.1.1.6, Corollary 3.1.1.7 (up to the small object
argument), Definition 3.1.1.8 and Remark 3.1.1.9. Run with
`lake env lean -DwarningAsError=true tests/MarkedCartesianFibrationsImports.lean` after building
the Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedCartesianFibrationsImportTests

noncomputable section

/-! Proposition 3.1.1.6. -/

example {X S : MarkedSSet.{u}} (p : X ⟶ S) :
    CartesianConditions p ↔
      InnerFibration p.hom ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
        e ∈ X.marked ↔ e ≫ p.hom ∈ S.marked ∧ IsCartesianEdge p.hom e) ∧
      (∀ (y : (Δ[0] : SSet.{u}) ⟶ X.obj) (e : (Δ[1] : SSet.{u}) ⟶ S.obj), e ∈ S.marked →
        stdSimplex.δ 0 ≫ e = y ≫ p.hom →
          ∃ e' ∈ X.marked, stdSimplex.δ 0 ≫ e' = y ∧ e' ≫ p.hom = e) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

example {X S : MarkedSSet.{u}} (p : X ⟶ S) : markedAnodyne.rlp p ↔ CartesianConditions p :=
  rlp_markedAnodyne_iff p

-- The analysis of each generating family.
example {X S : MarkedSSet.{u}} (p : X ⟶ S) :
    InnerFibration p.hom ↔ ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      HasLiftingProperty (flat.map Λ[n, i].ι) p :=
  innerFibration_iff_hasLiftingProperty_innerHorn p

example {X S : MarkedSSet.{u}} (p : X ⟶ S) :
    (∀ k : ℕ, HasLiftingProperty (lastHornInclusion (k + 1)) p) ↔
      ∀ e ∈ X.marked, IsCartesianEdge p.hom e :=
  forall_hasLiftingProperty_lastHornInclusion_succ_iff p

example {X S : MarkedSSet.{u}} (p : X ⟶ S) :
    HasLiftingProperty (markSubcomplexToSharp Λ[2, 1]) p ↔
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X.obj, (∀ j : Fin 3, j ≠ 1 → stdSimplex.δ j ≫ σ ∈ X.marked) →
        (stdSimplex.δ 1 ≫ σ) ≫ p.hom ∈ S.marked → stdSimplex.δ 1 ≫ σ ∈ X.marked :=
  hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p 1

/-! Corollary 3.1.1.7. -/

example {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : CartesianConditions p) :
    HasLiftingProperty (markSubcomplexToSharp Λ[2, 2]) p :=
  hp.hasLiftingProperty_markSubcomplexToSharp_horn_two_two

/-! Definition 3.1.1.8 and Remark 3.1.1.9. -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    (natural p hp).obj = X :=
  rfl

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    markedAnodyne.rlp (naturalHom p hp) :=
  rlp_markedAnodyne_naturalHom hp

end

end MarkedCartesianFibrationsImportTests
