module

import HigherToposTheory.Chapter4.CofinalCategoricalHomotopy
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace Examples.CofinalCategoricalHomotopy

private abbrev point := (Δ[0] : SSet.{0})
private abbrev first : point ⟶ point ⊗ coherentIso.{0} := lift (𝟙 point) (SSet.const coherentIso.x₀)
private abbrev last : point ⟶ point ⊗ coherentIso.{0} := lift (𝟙 point) (SSet.const coherentIso.x₁)

/-- The two distinct sections of the coherent cylinder projection become
equal in the categorical localization, and their cofinality agrees. -/
example : first ≠ last ∧ AreEqualizedByLocalization categoricalEquivalences first last ∧
    IsCofinal last := by
  have hDistinct : first ≠ last := by
    intro h
    have hv := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ snd point coherentIso)) h
    change SSet.yonedaEquiv (first ≫ snd point coherentIso) =
      SSet.yonedaEquiv (last ≫ snd point coherentIso) at hv
    simp only [first, last, CartesianMonoidalCategory.lift_snd, ← SSet.yonedaEquiv_symm_zero,
      Equiv.apply_symm_apply] at hv
    exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (v.obj 0)) hv)
  have hEq : AreEqualizedByLocalization categoricalEquivalences first last := by
    let Q := categoricalEquivalences.Q
    let π := fst point coherentIso.{0}
    have : IsIso (Q.map π) := categoricalEquivalences.Q_inverts π
      (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst point))
    change Q.map first = Q.map last
    apply (cancel_mono (Q.map π)).1
    simp only [← Functor.map_comp, first, last, π, CartesianMonoidalCategory.lift_fst]
  exact ⟨hDistinct, hEq, (isCofinal_iff_of_categoricalLocalization_eq hEq).1
    (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _
      (coherentIso.categoricalEquivalence_cylinder_endpoint point coherentIso.x₀)))⟩

end Examples.CofinalCategoricalHomotopy
