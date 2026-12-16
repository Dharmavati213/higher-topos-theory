import HigherToposTheory

/-!
Root-import regressions for the simplices and intervals of necklaces. Run with
`lake env lean -DwarningAsError=true tests/NecklaceIntervals.lean` after building the Book.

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

example {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ) (hlo : c ≤ (f.toOrderHom 0 : ℕ))
    (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m) (h : c + m ≤ N) :
    toSegment f c m hhi ≫ subinterval c m h = f :=
  toSegment_comp_subinterval f c m hlo hhi h

example {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ) (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m)
    (hsurj : ∀ v : ℕ, c ≤ v → v ≤ c + m → ∃ i, (f.toOrderHom i : ℕ) = v) :
    Epi (toSegment f c m hhi) :=
  epi_toSegment f c m hhi hsurj

/-! ### Maps out of necklaces -/

example {T : NecklaceShape.{u}} {K : SSet.{u}} {q₁ q₂ : (necklaceShape T).toSSet ⟶ K}
    (h : ∀ (c m : ℕ) (hm : c + m ≤ T.dim) (hb : InNecklaceBead T.beads c (c + m)),
      IsNecklaceJoint T.beads c → IsNecklaceJoint T.beads (c + m) → (0 < T.dim → 0 < m) →
        q₁.app _ (necklaceInterval T c m hm hb) = q₂.app _ (necklaceInterval T c m hm hb)) :
    q₁ = q₂ :=
  necklace_hom_ext h

example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') (a m : ℕ) (h : a + m ≤ T.dim)
    (hb : InNecklaceBead T.beads a (a + m)) (c m' : ℕ) (h' : c + m' ≤ T'.dim)
    (hb' : InNecklaceBead T'.beads c (c + m'))
    (hlo : c ≤ ((subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom 0 : ℕ))
    (hhi : ((subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom (Fin.last m) :
      ℕ) ≤ c + m') :
    (NecklaceVertexMap.toHom φ).hom.app _ (necklaceInterval T a m h hb) =
      (necklaceShape T').toSSet.map
        (toSegment (subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom) c m' hhi).op
        (necklaceInterval T' c m' h' hb') :=
  toHom_app_necklaceInterval φ a m h hb c m' h' hb' hlo hhi

end

end NecklaceIntervalsTests
