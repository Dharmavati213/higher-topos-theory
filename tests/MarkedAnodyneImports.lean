import HigherToposTheory.Chapter3.MarkedAnodyne

/-!
Import checks for HTT Definition 3.1.0.1, Notation 3.1.0.2, Definition 3.1.1.1 and
Remark 3.1.1.4.
See `Examples/MarkedAnodyne.lean` for witnesses.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedAnodyneImportTests

noncomputable section

/-! Definition 3.1.0.1 and Notation 3.1.0.2. -/

example {X Y : MarkedSSet.{u}} (f g : X ⟶ Y) (h : f.hom = g.hom) : f = g := hom_ext h

example : flat.{u} ⊣ forget.{u} := flatAdjunction

example : forget.{u} ⊣ sharp.{u} := sharpAdjunction

example (S : SSet.{u}) : MarkedSSetOver S = Over (sharp.obj S) := rfl

/-! Weak saturation. -/

example {C : Type*} [Category C] (T : MorphismProperty C) : IsWeaklySaturated.{u} T.llp :=
  inferInstance

/-! Definition 3.1.1.1. -/

example : markedAnodyne.{u} =
    weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators ⊔ compositionGenerators ⊔
      kanGenerators) :=
  rfl

-- Generator (2): the final edge is marked in the target, and the horn carries the induced
-- marking.
example (n : ℕ) : finalEdge.{u} n ∈ (stdSimplexFinalEdgeMarked n).marked := Or.inl rfl

example (n : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})) :
    e ∈ ((stdSimplexFinalEdgeMarked n).comap Λ[n + 1, Fin.last (n + 1)].ι).marked ↔
      e ≫ Λ[n + 1, Fin.last (n + 1)].ι ∈ (stdSimplexFinalEdgeMarked n).marked :=
  Iff.rfl

/-! Remark 3.1.1.4. -/

/-! Lifting against the generators. -/

example {X S : MarkedSSet.{u}} (p : X ⟶ S) : markedAnodyne.{u}.rlp p ↔
    markedAnodyneGenerators.rlp p := by
  rw [rlp_markedAnodyne]

example {X S : MarkedSSet.{u}} (p : X ⟶ S) (K : SSet.{u}) :
    HasLiftingProperty (flatToSharp.app K) p ↔
      ∀ φ : K ⟶ X.obj, (∀ k : (Δ[1] : SSet.{u}) ⟶ K, k ≫ φ ≫ p.hom ∈ S.marked) →
        ∀ k : (Δ[1] : SSet.{u}) ⟶ K, k ≫ φ ∈ X.marked :=
  hasLiftingProperty_flatToSharp_iff p K

end

end MarkedAnodyneImportTests

example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.const_mem,
  ``HigherToposTheory.MarkedSSet.isPushout_markSubcomplex,
  ``HigherToposTheory.rlp_weakSaturation,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_flat_map_horn_ι,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_lastHornInclusion,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_flatToSharp,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_flat_map,
  ``HigherToposTheory.MarkedSSet.weakSaturation_markedAnodyneGeneratorsInnerAnodyne]
