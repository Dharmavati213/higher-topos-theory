module

public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Finite marked horn generators in a slice

The replacement in the proof of
[HTT Proposition 3.1.3.7(1), printed p. 158](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=176)
uses the first three families of Definition 3.1.1.1 in the slice over the sharply marked base. Each chosen map from a
generator's target to the base determines the corresponding slice cell.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- Index for the three horn families of Definition 3.1.1.1 over a fixed base. The target map
is part of the index. The source map is determined by composition with the generator. -/
inductive MarkedHornSliceGenerator (S : SSet.{u}) : Type u where
  | inner (n : ℕ) (i : Fin (n + 1)) (h₀ : 0 < i) (hn : i < Fin.last n)
      (b : (Δ[n] : SSet.{u}) ⟶ S)
  | last (n : ℕ) (b : (Δ[n + 1] : SSet.{u}) ⟶ S)
  | composition (b : (Δ[2] : SSet.{u}) ⟶ S)

/-- Regard a marked map as an arrow over a given map from its target to the base. -/
def sliceCell {X Y : MarkedSSet.{u}} {S : SSet.{u}} (g : X ⟶ Y) (b : Y.obj ⟶ S) :
    MarkedSSetOver.mk X (g.hom ≫ b) ⟶ MarkedSSetOver.mk Y b :=
  Over.homMk g (MarkedSSet.hom_ext rfl)

@[simp]
theorem sliceCell_left {X Y : MarkedSSet.{u}} {S : SSet.{u}}
    (g : X ⟶ Y) (b : Y.obj ⟶ S) : (sliceCell g b).left = g := rfl

/-- The actual marked horn inclusion over the specified target map. -/
def MarkedHornSliceGenerator.arrow {S : SSet.{u}} :
    MarkedHornSliceGenerator S → Arrow (MarkedSSetOver S)
  | .inner n i _ _ b => Arrow.mk (sliceCell (flat.map Λ[n, i].ι) b)
  | .last n b => Arrow.mk (sliceCell (lastHornInclusion n) b)
  | .composition b => Arrow.mk (sliceCell (markSubcomplexToSharp Λ[2, 1]) b)

namespace MarkedHornSliceGenerator

@[simp]
theorem arrow_inner {S : SSet.{u}} (n : ℕ) (i : Fin (n + 1))
    (h₀ : 0 < i) (hn : i < Fin.last n) (b : (Δ[n] : SSet.{u}) ⟶ S) :
    (inner n i h₀ hn b).arrow = Arrow.mk (sliceCell (flat.map Λ[n, i].ι) b) := rfl

@[simp]
theorem arrow_last {S : SSet.{u}} (n : ℕ) (b : (Δ[n + 1] : SSet.{u}) ⟶ S) :
    (last n b).arrow = Arrow.mk (sliceCell (lastHornInclusion n) b) := rfl

@[simp]
theorem arrow_composition {S : SSet.{u}} (b : (Δ[2] : SSet.{u}) ⟶ S) :
    (composition b).arrow = Arrow.mk (sliceCell (markSubcomplexToSharp Λ[2, 1]) b) := rfl

/-- Every source in the small family has finite underlying simplicial set. -/
theorem finite_domain {S : SSet.{u}} (g : MarkedHornSliceGenerator S) :
    g.arrow.left.left.obj.Finite := by
  cases g with
  | inner n i _ _ _ => exact inferInstanceAs (Λ[n, i] : SSet.{u}).Finite
  | last n _ => exact inferInstanceAs (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}).Finite
  | composition _ => exact inferInstanceAs (Δ[2] : SSet.{u}).Finite

end MarkedHornSliceGenerator

end HigherToposTheory.MarkedSSet
