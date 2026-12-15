import HigherToposTheory.Chapter1.GridFaceKanComparison
import HigherToposTheory

/-!
Probes for face-preserving grid comparisons in the Kan homotopy category.
Run with `lake env lean -DwarningAsError=true tests/GridFaceKanComparison.lean`
after building the Book.
-/

open CategoryTheory Limits SSet Opposite
open CartesianMonoidalCategory (fst)
open HigherToposTheory HigherToposTheory.RealizedGrid HigherToposTheory.RealizedBooleanCube
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace GridFaceKanComparisonTests
noncomputable section

-- The pair statement in every dimension, for any compatible boundary map.
example {n d : ℕ} (ρ : cubicalGrid.{u} n d ⟶ simplicialCube d) (hρ : PreservesGridFaces n d ρ)
    (s : (gridBoundary n d : SSet.{u}) ⟶ (simplicialCubeBoundary d : SSet.{u}))
    (hs : (gridBoundary n d).ι ≫ ρ = s ≫ (simplicialCubeBoundary d).ι) :
    IsIso (toKanHomotopyCategory.map s) ∧ IsIso (toKanHomotopyCategory.map ρ) :=
  ⟨gridBoundaryComparison_isIso_kanClass hρ s hs, gridComparison_isIso_kanClass ρ⟩

-- Dimension zero: both boundaries are empty, and the grid is a point.
example (n : ℕ) :
    let ρ : cubicalGrid.{u} n 0 ⟶ simplicialCube 0 := SSet.const (nerveEquiv.symm ∅)
    IsIso (toKanHomotopyCategory.map (gridBoundaryRestriction (preservesGridFaces_zero ρ))) ∧
      IsIso (toKanHomotopyCategory.map ρ) :=
  ⟨gridBoundaryComparison_isIso_kanClass (preservesGridFaces_zero _) _
    (gridBoundaryRestriction_ι _).symm, gridComparison_isIso_kanClass _⟩

/-- Membership of the top vertex, attained only on the last half-interval of the grid. -/
def upperIndicator (n : ℕ) : ULift.{u} (IntervalNode n) → Set (ULift.{u} (Fin 1)) :=
  fun a ↦ if width n ≤ a.down.index.val + 1 then Set.univ else ∅

theorem upperIndicator_mono (n : ℕ) : Monotone (upperIndicator.{u} n) := by
  intro a b h
  change a.down = b.down ∨ (a.down.index.val % 2 = 0 ∧
    (a.down.index.val + 1 = b.down.index.val ∨ b.down.index.val + 1 = a.down.index.val)) at h
  have ha := a.down.index.isLt
  have hb := b.down.index.isLt
  unfold upperIndicator
  split_ifs with h₁ h₂
  · exact le_rfl
  · exfalso
    rcases h with h | ⟨h₀, h | h⟩
    · exact h₂ (h ▸ h₁)
    · unfold width at *
      omega
    · unfold width at *
      omega
  · exact Set.empty_subset _
  · exact le_rfl

/-- A coordinate map in dimension one that is not constant on the grid. -/
def coordinate (n : ℕ) : cubicalGrid.{u} n 1 ⟶ simplicialCube 1 :=
  fst _ _ ≫ nerveMap (upperIndicator_mono.{u} n).functor

theorem coordinate_preservesGridFaces (n : ℕ) : PreservesGridFaces n 1 (coordinate.{u} n) := by
  rw [preservesGridFaces_succ]
  intro i b
  rw [Fin.eq_zero i]
  rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
  cases b
  · change ULift.up (0 : Fin 1) ∉
      (if 2 * (n + 1) ≤ 0 + 1 then Set.univ else (∅ : Set (ULift.{u} (Fin 1))))
    rw [ite_eq_right (by omega)]
    exact Set.notMem_empty _
  · change ULift.up (0 : Fin 1) ∈
      (if 2 * (n + 1) ≤ 2 * (n + 1) + 1 then Set.univ else (∅ : Set (ULift.{u} (Fin 1))))
    rw [ite_eq_left (by omega)]
    exact Set.mem_univ _

-- Dimension one, with an actual coordinate map and its boundary restriction.
example (n : ℕ) :
    IsIso (toKanHomotopyCategory.map
        (gridBoundaryRestriction (coordinate_preservesGridFaces.{u} n))) ∧
      IsIso (toKanHomotopyCategory.map (coordinate.{u} n)) :=
  ⟨gridBoundaryComparison_isIso_kanClass (coordinate_preservesGridFaces n) _
    (gridBoundaryRestriction_ι _).symm, gridComparison_isIso_kanClass _⟩

-- Discriminating case: a constant map in dimension one misses the upper face.
example (n : ℕ) :
    ¬ PreservesGridFaces n 1
      (SSet.const (nerveEquiv.symm ∅) : cubicalGrid.{u} n 1 ⟶ simplicialCube 1) := by
  intro h
  have hx := (preservesGridFaces_succ _).mp h 0 true (op ⦋0⦌) ⟨stdSimplex.const 0 0 _, rfl⟩
  change ULift.up (0 : Fin 1) ∈ (∅ : Set (ULift.{u} (Fin 1))) at hx
  exact hx

/-- Grid prisms for the identity of the Boolean cube give the corner comparison
from `exists_gridPrism`. -/
theorem identityPrism_isIso_kanClass (d : ℕ) :
    ∃ (n : ℕ) (R : GridPrism n (𝟙 (simplicialCube.{u} d)) (simplicialCubeBoundary d).ι (𝟙 _)),
      IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ R.sides)) ∧
        IsIso (toKanHomotopyCategory.map R.upper) := by
  obtain ⟨n, ⟨R⟩⟩ := exists_gridPrism (𝟙 (simplicialCube.{u} d)) (simplicialCubeBoundary d).ι
    (𝟙 _) ⟨rfl⟩ (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ (by
      rw [CategoryTheory.Functor.map_id]
      infer_instance))
  exact ⟨n, R, R.top_isIso_kanClass⟩

-- The prism corner comparisons in dimensions 0, 1 and 2.
example : ∃ (n : ℕ) (R : GridPrism n (𝟙 (simplicialCube.{u} 0)) (simplicialCubeBoundary 0).ι (𝟙 _)),
    IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ R.sides)) ∧
      IsIso (toKanHomotopyCategory.map R.upper) :=
  identityPrism_isIso_kanClass 0

example : ∃ (n : ℕ) (R : GridPrism n (𝟙 (simplicialCube.{u} 1)) (simplicialCubeBoundary 1).ι (𝟙 _)),
    IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ R.sides)) ∧
      IsIso (toKanHomotopyCategory.map R.upper) :=
  identityPrism_isIso_kanClass 1

example : ∃ (n : ℕ) (R : GridPrism n (𝟙 (simplicialCube.{u} 2)) (simplicialCubeBoundary 2).ι (𝟙 _)),
    IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ R.sides)) ∧
      IsIso (toKanHomotopyCategory.map R.upper) :=
  identityPrism_isIso_kanClass 2

-- The contractibility statements are available separately.
example (n d : ℕ) :
    IsIso (toKanHomotopyCategory.map (terminal.from (cubicalGrid.{u} n d))) ∧
      IsIso (toKanHomotopyCategory.map (terminal.from (simplicialCube.{u} d))) :=
  ⟨cubicalGrid_terminal_isIso_kanClass n d, simplicialCube_terminal_isIso_kanClass d⟩

end
end GridFaceKanComparisonTests
