module

public import HigherToposTheory.Chapter3.FiniteOrdinalStraighteningQuotient

/-!
# Examples and negative controls for the finite-ordinal straightening quotient

[HTT Remark 3.2.5.10 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
(April 9, 2017, printed pp. 197–198), addressing
[Hub #3639](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639).

This file exercises the exported theorems of
`HigherToposTheory.Chapter3.FiniteOrdinalStraighteningQuotient` from a plain downstream `module`
(no `import all`, narrow import only):

1. **Moving positive witness across `Fin 3`** (`p = 0, 1, 2`):
   - `card_vertices_fin3`: exact vertex counts `1`, `2`, `3` for `St_φ(N([2])ᵒᵖ)(op p)` via
     `card_vertices_finiteOrdinalStraightening` (`3` at `p = 2`, contrasting with the refuted
     4-element chain poset).
   - `isCategoricalEquivalence_fin3`, `splitSurjective_fin3`, and `terminalVertexFiber_fin3`:
     categorical equivalence, strict all-degrees section, and terminal (`≅ Δ[0]`) strict vertex
     fibers for the actual Book comparison `α_{[2]}(N([2]))(op p)`.
2. **Non-fibrant base-change witness**:
   - `isCategoricalEquivalence_pullback_along_horn20`: pulls back the actual Book comparison
     `α_{[2]}(N([2]))(op 2)` along a map from the non-fibrant horn `Λ[2, 0]` (`horn20ToBaseFin3`)
     and applies `isCategoricalEquivalence_pullback_finiteOrdinalComparison`.
3. **Symbolic-universe witness**:
   - `uliftFin_witness`: exercises `card_vertices_finiteOrdinalStraightening`,
     `isCategoricalEquivalence_finiteOrdinalComparison`, and
     `isCategoricalEquivalence_pullback_finiteOrdinalComparison` on `ULift.{u} (Fin (n + 1))` at an
     arbitrary universe `u` and arbitrary `n : ℕ`.
4. **Explicit deformation homotopy and weakening naturality**:
   - `homotopy_equations_fin3`: verifies `normalizedQuotientSection_comp_projection`,
     `normalizedQuotientHomotopy_zero`, `normalizedQuotientHomotopy_one`,
     `normalizedQuotientHomotopy_over`, `normalizedQuotientHomotopy_fixes_section`, and
     `normalizedQuotientHomotopy_natural` along `(0 : Fin 3) ≤ 1`.
5. **Negative controls at `P = Fin 3, p = 2`**:
   - `not_iso_nerve_fin3`: `St_φ(N([2])ᵒᵖ)(op 2)` is not isomorphic to `nerve D` for any small
     category `D` (in particular not `nerve (Fin 3)`), via
     `isEmpty_finiteOrdinalStraightening_iso_nerve`.
   - `not_left_or_kan_fibration_fin3`: the actual Book comparison `α_{[2]}(N([2]))(op 2)` is
     neither a left fibration nor a Kan fibration (`not_leftFibrations_finiteOrdinalComparison`,
     `not_kanFibrations_finiteOrdinalComparison`), and `reverseHorn20Map` admits no filler
     (`not_exists_filler_reverseHorn20`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.Examples.FiniteOrdinalStraighteningQuotient

noncomputable section

/-- Moving vertex-cardinality witness on `P = Fin 3` across `p = 0, 1, 2`. -/
theorem card_vertices_fin3 :
    Nat.card ((finiteOrdinalStraightening (P := Fin 3)).value (op (0 : Fin 3)) _⦋0⦌) = 1 ∧
      Nat.card ((finiteOrdinalStraightening (P := Fin 3)).value (op (1 : Fin 3)) _⦋0⦌) = 2 ∧
      Nat.card ((finiteOrdinalStraightening (P := Fin 3)).value (op (2 : Fin 3)) _⦋0⦌) = 3 :=
  ⟨card_vertices_finiteOrdinalStraightening (OrderIso.refl (Fin 3)) 0,
    card_vertices_finiteOrdinalStraightening (OrderIso.refl (Fin 3)) 1,
    card_vertices_finiteOrdinalStraightening (OrderIso.refl (Fin 3)) 2⟩

/-- Every value `p : Fin 3` of the actual Book comparison `α_{[2]}(N([2]))(op p)` is a categorical
equivalence. -/
theorem isCategoricalEquivalence_fin3 (p : Fin 3) :
    SimplicialMap.IsCategoricalEquivalence (SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison (Fin 3)).app (finiteOrdinalOver (P := Fin 3)))
      (op p)) :=
  isCategoricalEquivalence_finiteOrdinalComparison (OrderIso.refl (Fin 3)) p

/-- Every value `p : Fin 3` of the actual Book comparison admits a strict all-degrees section. -/
theorem splitSurjective_fin3 (p : Fin 3) :
    ∃ s : ((leftAdjointObj (finiteOrdinalOver (P := Fin 3))).obj p).op ⟶
        (finiteOrdinalStraightening (P := Fin 3)).value (op p),
      s ≫ SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison (Fin 3)).app (finiteOrdinalOver (P := Fin 3)))
        (op p) = 𝟙 _ :=
  finiteOrdinalComparison_splitSurjective (OrderIso.refl (Fin 3)) p

/-- Every strict vertex fiber of `α_{[2]}(N([2]))(op p)` is terminal (`≅ Δ[0]`). -/
def terminalVertexFiber_fin3 (p : Fin 3)
    (k : (((leftAdjointObj (finiteOrdinalOver (P := Fin 3))).obj p).op) _⦋0⦌) :
    IsTerminal (Limits.pullback
      (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison (Fin 3)).app (finiteOrdinalOver (P := Fin 3)))
        (op p))
      (SSet.const k : (Δ[0] : SSet.{0}) ⟶ _)) :=
  isTerminal_vertexFiber_finiteOrdinalComparison (OrderIso.refl (Fin 3)) p k

/-- A base-change map from the non-fibrant horn `Λ[2, 0]` into `𝔉_{N([2])}([2])(2)ᵒᵖ`. -/
def horn20ToBaseFin3 :
    ((SSet.horn.{0} 2 0 : SSet.{0}) : SSet.{0}) ⟶
      ((leftAdjointObj (finiteOrdinalOver (P := Fin 3))).obj (2 : Fin 3)).op :=
  (SSet.horn.{0} 2 0).ι ≫ baseTriangle022.{0} ≫
    (leftAdjointValueOpIsoReversedInterval (OrderIso.refl (Fin 3)) (2 : Fin 3)).inv

/-- **Non-fibrant base-change witness**: pulling back the actual Book comparison
`α_{[2]}(N([2]))(op 2)` along `horn20ToBaseFin3` from the non-fibrant horn `Λ[2, 0]` still yields a
categorical equivalence. -/
theorem isCategoricalEquivalence_pullback_along_horn20 :
    SimplicialMap.IsCategoricalEquivalence (Limits.pullback.snd
      (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison (Fin 3)).app (finiteOrdinalOver (P := Fin 3)))
        (op (2 : Fin 3)))
      horn20ToBaseFin3) :=
  isCategoricalEquivalence_pullback_finiteOrdinalComparison (OrderIso.refl (Fin 3)) (2 : Fin 3)
    horn20ToBaseFin3

/-- Order isomorphism `ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1)`. -/
def uliftFinOrderIso (n : ℕ) : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1) where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- **Symbolic-universe witness**: all positive theorems instantiate cleanly on
`ULift.{u} (Fin (n + 1))` at an arbitrary universe `u` and arbitrary `n : ℕ`. -/
theorem uliftFin_witness (n : ℕ) (k : Fin (n + 1)) {Z : SSet.{u}}
    (g : Z ⟶ ((leftAdjointObj (finiteOrdinalOver (P := ULift.{u} (Fin (n + 1))))).obj
      (ULift.up k)).op) :
    Nat.card ((finiteOrdinalStraightening (P := ULift.{u} (Fin (n + 1)))).value
        (op (ULift.up k)) _⦋0⦌) = k.val + 1 ∧
      SimplicialMap.IsCategoricalEquivalence (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison (ULift.{u} (Fin (n + 1)))).app
          (finiteOrdinalOver (P := ULift.{u} (Fin (n + 1)))))
        (op (ULift.up k))) ∧
      SimplicialMap.IsCategoricalEquivalence (Limits.pullback.snd
        (SimplicialPresheafDiagram.component
          ((relativeNerveStraighteningComparison (ULift.{u} (Fin (n + 1)))).app
            (finiteOrdinalOver (P := ULift.{u} (Fin (n + 1)))))
          (op (ULift.up k))) g) :=
  ⟨card_vertices_finiteOrdinalStraightening (uliftFinOrderIso.{u} n) (ULift.up k),
    isCategoricalEquivalence_finiteOrdinalComparison (uliftFinOrderIso.{u} n)
      (ULift.up k),
    isCategoricalEquivalence_pullback_finiteOrdinalComparison (uliftFinOrderIso.{u} n)
      (ULift.up k) g⟩

/-- Explicit verification of the section, homotopy endpoints, fiberwise projection, section
fixpoint, and weakening naturality for `normalizedQuotient.{u} 2 0`. -/
theorem homotopy_equations_fin3 :
    normalizedQuotientSection.{u} 2 0 ≫ normalizedQuotientProjection.{u} 2 0 = 𝟙 _ ∧
      SSet.ι₀ ≫ normalizedQuotientHomotopy.{u} 2 0 = 𝟙 _ ∧
      SSet.ι₁ ≫ normalizedQuotientHomotopy.{u} 2 0 =
        normalizedQuotientProjection.{u} 2 0 ≫ normalizedQuotientSection.{u} 2 0 ∧
      normalizedQuotientHomotopy.{u} 2 0 ≫ normalizedQuotientProjection.{u} 2 0 =
        CartesianMonoidalCategory.fst _ _ ≫ normalizedQuotientProjection.{u} 2 0 ∧
      (normalizedQuotientSection.{u} 2 0 ▷ (Δ[1] : SSet.{u})) ≫
          normalizedQuotientHomotopy.{u} 2 0 =
        CartesianMonoidalCategory.fst _ _ ≫ normalizedQuotientSection.{u} 2 0 ∧
      (normalizedQuotientWeaken.{u} (by decide : (0 : Fin 3) ≤ 1) ▷ (Δ[1] : SSet.{u})) ≫
          normalizedQuotientHomotopy.{u} 2 0 =
        normalizedQuotientHomotopy.{u} 2 1 ≫
          normalizedQuotientWeaken.{u} (by decide : (0 : Fin 3) ≤ 1) :=
  ⟨normalizedQuotientSection_comp_projection.{u} 2 0,
    normalizedQuotientHomotopy_zero.{u} 2 0,
    normalizedQuotientHomotopy_one.{u} 2 0,
    normalizedQuotientHomotopy_over.{u} 2 0,
    normalizedQuotientHomotopy_fixes_section.{u} 2 0,
    normalizedQuotientHomotopy_natural.{u} (by decide : (0 : Fin 3) ≤ 1)⟩

/-- **Negative control (non-nerve)**: `St_φ(N([2])ᵒᵖ)(op 2)` is not isomorphic to `nerve D` for any
small category `D` (and in particular not to `nerve (Fin 3)`). -/
theorem not_iso_nerve_fin3 (D : Type) [SmallCategory D] :
    IsEmpty ((finiteOrdinalStraightening (P := Fin 3)).value (op (2 : Fin 3)) ≅ nerve D) ∧
      IsEmpty ((finiteOrdinalStraightening (P := Fin 3)).value (op (2 : Fin 3)) ≅ nerve (Fin 3)) :=
  ⟨isEmpty_finiteOrdinalStraightening_iso_nerve (OrderIso.refl (Fin 3)) D,
    isEmpty_finiteOrdinalStraightening_iso_nerve (OrderIso.refl (Fin 3)) (Fin 3)⟩

/-- **Negative control (non-fibration)**: at `P = Fin 3, p = 2`, the actual Book comparison is
neither a left fibration nor a Kan fibration, and `reverseHorn20Map` has no filler in
`normalizedQuotient 2 0`. -/
theorem not_left_or_kan_fibration_fin3 :
    ¬ leftFibrations (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison (Fin 3)).app (finiteOrdinalOver (P := Fin 3)))
        (op (2 : Fin 3))) ∧
      ¬ HomotopicalAlgebra.fibrations SSet.{0} (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison (Fin 3)).app (finiteOrdinalOver (P := Fin 3)))
        (op (2 : Fin 3))) ∧
      ¬ ∃ σ : (Δ[2] : SSet.{0}) ⟶ normalizedQuotient.{0} 2 0,
          (SSet.horn.{0} 2 0).ι ≫ σ = reverseHorn20Map.{0} :=
  ⟨not_leftFibrations_finiteOrdinalComparison (OrderIso.refl (Fin 3)),
    not_kanFibrations_finiteOrdinalComparison (OrderIso.refl (Fin 3)),
    not_exists_filler_reverseHorn20.{0}⟩

end

end HigherToposTheory.Examples.FiniteOrdinalStraighteningQuotient
