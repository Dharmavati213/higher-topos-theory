import HigherToposTheory.Chapter1.TopologicalHomotopyProducts
import Examples.StrictOvercategory

/-! In the one-object topological category of real multiplication, the
two identity projections give a homotopy product. The induced diagonal
on the real hom space is a homotopy equivalence and fails surjectivity. -/

open HigherToposTheory HigherToposTheory.TopologicalCategory
open StrictSliceTests (oneObject star)
open scoped Topology

namespace TopologicalHomotopyProductsExamples

private abbrev pair : Fin 2 → oneObject := fun _ ↦ star

private def projections (i : Fin 2) : homSpace star (pair i) := (1 : ℝ)

private def diagonal : C(ℝ, Fin 2 → ℝ) :=
  ⟨fun r _ ↦ r, continuous_pi fun _ ↦ continuous_id⟩

private theorem homotopyProductMap_eq_diagonal (Y : oneObject) :
    homotopyProductMap projections Y = diagonal := by
  apply ContinuousMap.ext
  intro r
  funext i
  change (show ℝ from r) * (1 : ℝ) = r
  exact mul_one _

example : IsHomotopyProduct projections ∧
    ¬ Function.Surjective (homotopyProductMap projections star) := by
  constructor
  · intro Y
    rw [homotopyProductMap_eq_diagonal]
    let pick : C(Fin 2 → ℝ, ℝ) := ⟨fun z ↦ z 0, continuous_apply 0⟩
    have leftInv : (pick.comp diagonal).Homotopy (ContinuousMap.id ℝ) := by
      change (ContinuousMap.id ℝ).Homotopy (ContinuousMap.id ℝ)
      exact ContinuousMap.Homotopy.refl _
    let rightInv : (diagonal.comp pick).Homotopy (ContinuousMap.id (Fin 2 → ℝ)) :=
      { toFun := fun (t, z) i ↦ (1 - (t : ℝ)) * z 0 + (t : ℝ) * z i
        continuous_toFun := by
          apply continuous_pi
          intro i
          fun_prop
        map_zero_left := fun z ↦ funext fun i ↦ by
          change (1 - (0 : ℝ)) * z 0 + 0 * z i = z 0
          simp
        map_one_left := fun z ↦ funext fun i ↦ by
          change (1 - (1 : ℝ)) * z 0 + 1 * z i = z i
          simp }
    exact isWeakHomotopyEquivalence_of_homotopyInverse diagonal pick leftInv rightInv
  · rw [homotopyProductMap_eq_diagonal]
    change ¬ Function.Surjective (diagonal : ℝ → Fin 2 → ℝ)
    intro h
    obtain ⟨r, hr⟩ := h (fun i ↦ if i = 0 then 0 else 1)
    have h₀ : r = (0 : ℝ) := congrFun hr 0
    have h₁ : r = (1 : ℝ) := congrFun hr 1
    exact zero_ne_one (h₀.symm.trans h₁)

end TopologicalHomotopyProductsExamples
