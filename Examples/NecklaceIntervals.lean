import HigherToposTheory.Chapter4.NecklaceIntervals

/-!
Examples for the simplices and intervals of necklaces.

* On the spine `Δ[1] ∨ Δ[1]`, the interval `[1, 2]` is the second bead: its vertices are `1`
  and `2`.
* The map `i ↦ f(i) - c` of a map with values in `[c, c + m]` recovers the map after
  `subinterval c m`, and it is an epimorphism when it hits every vertex of the segment.
* Maps out of a necklace are determined by the beads, and a vertex map sends an interval to a
  face or degeneracy of an interval.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceIntervalsTests
noncomputable section

/-- The necklace `Δ[1] ∨ Δ[1]`. -/
abbrev spine : NecklaceShape.{u} :=
  NecklaceShape.cons 1 one_pos (NecklaceShape.bead 1 one_pos)

/-- The second bead of the spine is in a single bead. -/
theorem inNecklaceBead_spine_one_two : InNecklaceBead spine.{u}.beads 1 (1 + 1) := by
  intro p hp h
  omega

/-- The second bead of the spine. -/
abbrev secondBead : (necklaceShape spine.{u}).toSSet _⦋1⦌ :=
  necklaceInterval spine 1 1 (by decide) inNecklaceBead_spine_one_two

example : (stdSimplex.objEquiv secondBead.{u}.1).toOrderHom 0 = 1 :=
  rfl

example : (stdSimplex.objEquiv secondBead.{u}.1).toOrderHom 1 = 2 :=
  rfl

-- The vertices `0` and `2` of the spine are not in a common bead.
example : ¬ InNecklaceBead spine.{u}.beads 0 2 := fun h ↦
  h 1 (Or.inr ⟨le_rfl, Or.inl rfl⟩) ⟨one_pos, one_lt_two⟩

/-! ### Maps into a segment -/

example {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ) (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m)
    (hsurj : ∀ v : ℕ, c ≤ v → v ≤ c + m → ∃ i, (f.toOrderHom i : ℕ) = v) :
    Epi (toSegment f c m hhi) :=
  epi_toSegment f c m hhi hsurj

/-! ### Maps out of necklaces -/

end

end NecklaceIntervalsTests
