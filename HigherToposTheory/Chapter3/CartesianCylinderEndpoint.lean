module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Cartesian edges at the endpoints of a cylinder

The inverse construction in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
produces a cylinder from the inverse composite to the identity with
Cartesian vertical edges. The two triangles of the interval square
transport Cartesian-edge preservation to the initial endpoint.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialSliceCylinder

variable {A X S : SSet.{u}}

private theorem vertical_whisker (e : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ (e ▷ Δ[1]) =
      lift (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.const_comp]

/-- If a cylinder has Cartesian vertical edges, a Cartesian horizontal edge at
time one is Cartesian at time zero. Both faces of the comparison use the
actual standard prism triangles. -/
theorem isCartesianEdge_timeZero_of_timeOne {p : X ⟶ S} (hp : IsCartesianFibration p)
    (H : A ⊗ Δ[1] ⟶ X)
    (hVertical : ∀ x : A _⦋0⦌,
      IsCartesianEdge p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H))
    (e : (Δ[1] : SSet.{u}) ⟶ A)
    (hOne : IsCartesianEdge p (e ≫ SSet.ι₁ ≫ H)) :
    IsCartesianEdge p (e ≫ SSet.ι₀ ≫ H) := by
  let square := (e ▷ Δ[1]) ≫ H
  let lower := triangle10 ≫ square
  let upper := triangle01 ≫ square
  have hDiagonal : stdSimplex.δ 1 ≫ lower = stdSimplex.δ 1 ≫ upper := by
    simp only [lower, upper, ← Category.assoc, δ₁_triangle10, δ₁_triangle01]
  have hSquare := glue_unique lower upper hDiagonal square rfl rfl
  have hVerticalEdge (i : Fin 2) :
      IsCartesianEdge p (leftCylinderEndpoint i Δ[1] ≫ square) := by
    rw [show square = (e ▷ Δ[1]) ≫ H from rfl, ← Category.assoc, vertical_whisker]
    exact hVertical _
  have hUpperLast : IsCartesianEdge p (stdSimplex.δ 0 ≫ upper) := by
    rw [← horizontal1_glue lower upper hDiagonal, ← hSquare]
    simpa only [square, SSet.ι₁_comp_assoc] using hOne
  have hUpperFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ upper) := by
    rw [← vertical0_glue lower upper hDiagonal, ← hSquare]
    exact hVerticalEdge 0
  have hLowerDiagonal : IsCartesianEdge p (stdSimplex.δ 1 ≫ lower) := by
    rw [hDiagonal]
    exact (hp.isCartesianEdge_first_iff_long upper hUpperLast).1 hUpperFirst
  have hLowerLast : IsCartesianEdge p (stdSimplex.δ 0 ≫ lower) := by
    rw [← vertical1_glue lower upper hDiagonal, ← hSquare]
    exact hVerticalEdge 1
  have hLowerFirst := (hp.isCartesianEdge_first_iff_long lower hLowerLast).2 hLowerDiagonal
  rw [← horizontal0_glue lower upper hDiagonal, ← hSquare] at hLowerFirst
  simpa only [square, SSet.ι₀_comp_assoc] using hLowerFirst

/-- The initial map of a cylinder ending at the identity preserves Cartesian
edges if each vertical edge of the cylinder is Cartesian. -/
theorem isCartesianEdge_comp_of_cartesianCylinder_to_id {p : X ⟶ S}
    (hp : IsCartesianFibration p) {f : X ⟶ X}
    (H : X ⊗ Δ[1] ⟶ X)
    (hVertical : ∀ x : X _⦋0⦌,
      IsCartesianEdge p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H))
    (hZero : SSet.ι₀ ≫ H = f) (hOne : SSet.ι₁ ≫ H = 𝟙 X)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCartesianEdge p e) :
    IsCartesianEdge p (e ≫ f) := by
  have hEnd : IsCartesianEdge p (e ≫ SSet.ι₁ ≫ H) := by
    rwa [hOne, Category.comp_id]
  simpa only [hZero] using isCartesianEdge_timeZero_of_timeOne hp H hVertical e hEnd

end HigherToposTheory.SimplicialSliceCylinder
