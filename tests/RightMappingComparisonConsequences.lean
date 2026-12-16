import HigherToposTheory

/-!
Root-import regressions for the consequences of HTT Proposition 2.2.4.1 without its hypothesis
(`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`). Run with
`lake env lean -DwarningAsError=true tests/RightMappingComparisonConsequences.lean` after
building the Book.

* **Signatures.** Each consequence is stated at its scope: `f′` for the slice projection of a
  quasicategory only, both assertions of Corollary 1.2.12.5 with the first for an arbitrary
  simplicial set, and one direction of Proposition 2.2.5.8.
* **Example 1.2.12.7 beyond partial orders.** Adjoin a terminal or an initial object to the
  walking parallel pair. The new object is final, respectively initial, in the nerve in the sense
  of Definition 1.2.12.1. These categories are not thin, so the earlier statements for partial
  orders do not apply.
* **Negative controls.** In the walking parallel pair the target is not terminal and the source is
  not initial, since there are two parallel arrows. So neither is final or initial in the sense
  of Definition 1.2.12.1.
* **Corollary 1.2.12.5 on a simplex.** The last vertex of `Δ[2]` is strongly final, hence final.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace RightMappingComparisonConsequencesTests
noncomputable section

/-! ### Signatures -/

example : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
    simplicialGeometricWeakEquivalences (rightMappingComparison a b) :=
  forall_simplicialGeometricWeakEquivalences_rightMappingComparison

example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.Straightening.fiberToStraightening
        coherentRealization coherentRealizationObjectsIso
        (LeanFormalizations.Quasicategories.Straightening.sliceProjection t) s) :=
  simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection s t

example {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  SimplicialMap.isHFinal_iff_isFinal y

-- The first assertion of Corollary 1.2.12.5 needs no quasicategory hypothesis.
example {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y) : SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_isFinal hy

example {S : SSet.{u}} [S.Quasicategory] {x : S _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial S x) : SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_of_isInitial hx

example {C : Type u} [Category.{u} C] (X : C) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_category X

example {C : Type u} [Category.{u} C] (X : C) :
    SimplicialMap.IsHInitial (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsInitial X) :=
  SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial_of_category X

example {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    SimplicialMap.IsCategoricalEquivalence p :=
  SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp

/-! ### Example 1.2.12.7 for categories that are not partial orders -/

-- A terminal object adjoined to the walking parallel pair is final in the nerve.
example : SimplicialMap.IsHFinal (X := nerve (WithTerminal WalkingParallelPair))
    (nerveEquiv.symm WithTerminal.star) :=
  (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_category _).2
    ⟨WithTerminal.starTerminal⟩

-- An initial object adjoined to the walking parallel pair is initial in the nerve.
example : SimplicialMap.IsHInitial (X := nerve (WithInitial WalkingParallelPair))
    (nerveEquiv.symm WithInitial.star) :=
  (SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial_of_category _).2
    ⟨WithInitial.starInitial⟩

-- The target of the two parallel arrows is not final in the nerve.
example : ¬ SimplicialMap.IsHFinal (X := nerve WalkingParallelPair)
    (nerveEquiv.symm WalkingParallelPair.one) := by
  rw [SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_category]
  rintro ⟨h⟩
  have := h.hom_ext (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ _)
    WalkingParallelPairHom.right
  cases this

-- The source of the two parallel arrows is not initial in the nerve.
example : ¬ SimplicialMap.IsHInitial (X := nerve WalkingParallelPair)
    (nerveEquiv.symm WalkingParallelPair.zero) := by
  rw [SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial_of_category]
  rintro ⟨h⟩
  have := h.hom_ext (WalkingParallelPairHom.left : _ ⟶ WalkingParallelPair.one)
    WalkingParallelPairHom.right
  cases this

/-! ### Corollary 1.2.12.5 on a simplex -/

-- The last vertex of `Δ[2]` is strongly final, hence final in the sense of Definition 1.2.12.1.
example : SimplicialMap.IsHFinal (stdSimplex.obj₀Equiv.symm 2 : (Δ[2] : SSet.{u}) _⦋0⦌) :=
  SimplicialMap.isHFinal_of_isFinal isFinal_stdSimplex_two_two

end

end RightMappingComparisonConsequencesTests
