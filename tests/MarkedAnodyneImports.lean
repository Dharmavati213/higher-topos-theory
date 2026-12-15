import HigherToposTheory.Chapter3.MarkedAnodyne

/-!
Narrow-import regressions for HTT Definition 3.1.0.1, Notation 3.1.0.2, Definition 3.1.1.1 and
Remark 3.1.1.4. These need no Cartesian edge theory. Run with
`lake env lean -DwarningAsError=true tests/MarkedAnodyneImports.lean` after building the Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedAnodyneImportTests

noncomputable section

/-! Definition 3.1.0.1 and Notation 3.1.0.2. -/

example (X : MarkedSSet.{u}) (x : X.obj _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X.obj) ∈ X.marked :=
  X.const_mem x

example {X Y : MarkedSSet.{u}} (f g : X ⟶ Y) (h : f.hom = g.hom) : f = g := hom_ext h

example : flat.{u} ⊣ forget.{u} := flatAdjunction

example : forget.{u} ⊣ sharp.{u} := sharpAdjunction

example (S : SSet.{u}) : MarkedSSetOver S = Over (sharp.obj S) := rfl

example {X : SSet.{u}} (A : X.Subcomplex) :
    IsPushout (flatToSharp.app (A : SSet.{u})) (flat.map A.ι) (markSubcomplexInl A)
      (markSubcomplexInr A) :=
  isPushout_markSubcomplex A

/-! Weak saturation. -/

example {C : Type*} [Category C] (T : MorphismProperty C) : IsWeaklySaturated.{u} T.llp :=
  inferInstance

example {C : Type*} [Category C] (G : MorphismProperty C) :
    (weakSaturation.{u} G).rlp = G.rlp :=
  rlp_weakSaturation G

/-! Definition 3.1.1.1. -/

example : markedAnodyne.{u} =
    weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators ⊔ compositionGenerators ⊔
      kanGenerators) :=
  rfl

example (n : ℕ) (i : Fin (n + 1)) (h₀ : 0 < i) (hn : i < Fin.last n) :
    markedAnodyne.{u} (flat.map Λ[n, i].ι) :=
  markedAnodyne_flat_map_horn_ι h₀ hn

-- Generator (2): the final edge is marked in the target, and the horn carries the induced
-- marking.
example (n : ℕ) : finalEdge.{u} n ∈ (stdSimplexFinalEdgeMarked n).marked := Or.inl rfl

example (n : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})) :
    e ∈ ((stdSimplexFinalEdgeMarked n).comap Λ[n + 1, Fin.last (n + 1)].ι).marked ↔
      e ≫ Λ[n + 1, Fin.last (n + 1)].ι ∈ (stdSimplexFinalEdgeMarked n).marked :=
  Iff.rfl

example (n : ℕ) : markedAnodyne.{u} (lastHornInclusion n) := markedAnodyne_lastHornInclusion n

example : markedAnodyne.{u} (markSubcomplexToSharp Λ[2, 1]) :=
  markedAnodyne_markSubcomplexToSharp_horn_two_one

example (K : SSet.{u}) [K.KanComplex] : markedAnodyne.{u} (flatToSharp.app K) :=
  markedAnodyne_flatToSharp K

/-! Remark 3.1.1.4. -/

example {A B : SSet.{u}} {f : A ⟶ B} (hf : innerAnodyneExtensions f) :
    markedAnodyne.{u} (flat.map f) :=
  markedAnodyne_flat_map hf

example : weakSaturation.{u} markedAnodyneGeneratorsInnerAnodyne.{u} = markedAnodyne :=
  weakSaturation_markedAnodyneGeneratorsInnerAnodyne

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
