import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
Regressions for HTT Remark 1.2.12.6, Example 1.2.12.7 and Remark 1.2.12.8.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace InitialFinalObjectsTests

/-! ### The poset `Fin 3`, a non-groupoid with final object `2` and initial object `0` -/

private def isTerminalTwo : IsTerminal (2 : Fin 3) := isTerminalTop

private def isInitialZero : IsInitial (0 : Fin 3) := isInitialBot

example : IsFinal (nerve (Fin 3)) (nerveEquiv.symm 2) :=
  (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨isTerminalTwo⟩

example : LeanFormalizations.Quasicategories.IsInitial (nerve (Fin 3)) (nerveEquiv.symm 0) :=
  (isInitial_nerve_iff_nonempty_isInitial _).2 ⟨isInitialZero⟩

-- The middle vertex is neither final nor initial, in either sense.
example : ¬ IsFinal (nerve (Fin 3)) (nerveEquiv.symm 1) := fun h ↦ by
  obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1 h
  exact absurd (leOfHom (t.from 2)) (by decide)

example : ¬ LeanFormalizations.Quasicategories.IsInitial (nerve (Fin 3)) (nerveEquiv.symm 1) :=
  fun h ↦ by
    obtain ⟨t⟩ := (isInitial_nerve_iff_nonempty_isInitial _).1 h
    exact absurd (leOfHom (t.to 0)) (by decide)

-- Definition 1.2.12.1 and its dual on the nerve of `Fin 3`.
example : SimplicialMap.IsHFinal (X := nerve (Fin 3)) (nerveEquiv.symm 2) :=
  (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal _).2 ⟨isTerminalTwo⟩

example : SimplicialMap.IsHInitial (X := nerve (Fin 3)) (nerveEquiv.symm 0) :=
  (SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial _).2 ⟨isInitialZero⟩

example : ¬ SimplicialMap.IsHFinal (X := nerve (Fin 3)) (nerveEquiv.symm 1) := fun h ↦ by
  obtain ⟨t⟩ := (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal _).1 h
  exact absurd (leOfHom (t.from 2)) (by decide)

example : ¬ SimplicialMap.IsHInitial (X := nerve (Fin 3)) (nerveEquiv.symm 2) := fun h ↦ by
  obtain ⟨t⟩ := (SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial _).1 h
  exact absurd (leOfHom (t.to 0)) (by decide)

-- The Book projections of Definition 1.2.12.3 and of its dual.
example : trivialKanFibrations (simplicialOvercategoryProjection
    (SSet.const (nerveEquiv.symm 2) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 3))) :=
  (trivialKanFibrations_simplicialOvercategoryProjection_nerve_iff _).2 ⟨isTerminalTwo⟩

example : trivialKanFibrations (simplicialUndercategoryProjection
    (SSet.const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 3))) :=
  (trivialKanFibrations_simplicialUndercategoryProjection_nerve_iff _).2 ⟨isInitialZero⟩

-- The dual of Proposition 1.2.12.4: every left mapping space out of `0` is contractible.
example (y : (nerve (Fin 3)) _⦋0⦌) : trivialKanFibrations (terminal.from
    (LeanFormalizations.Quasicategories.leftMappingSpace (nerveEquiv.symm 0) y)) :=
  (isInitial_iff_trivialKanFibrations_leftMappingSpace _).1
    ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨isInitialZero⟩) y

/-! ### Categories without a final object -/

-- `ℕ` has no greatest element, so no vertex of its nerve is final in either sense.
example (n : ℕ) : ¬ IsFinal (nerve ℕ) (nerveEquiv.symm n) := fun h ↦ by
  obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1 h
  exact absurd (leOfHom (t.from (n + 1))) (by omega)

example (n : ℕ) : ¬ SimplicialMap.IsHFinal (X := nerve ℕ) (nerveEquiv.symm n) := fun h ↦ by
  obtain ⟨t⟩ := (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal _).1 h
  exact absurd (leOfHom (t.from (n + 1))) (by omega)

-- In the walking parallel pair the target receives two maps from the source. The
-- uniqueness half of the boundary test fails, so the target is not final.
private theorem left_ne_right : WalkingParallelPairHom.left ≠ WalkingParallelPairHom.right :=
  nofun

example : ¬ IsFinal (nerve WalkingParallelPair) (nerveEquiv.symm WalkingParallelPair.one) :=
  fun h ↦ by
    obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1 h
    exact left_ne_right (t.hom_ext _ _)

example : ¬ LeanFormalizations.Quasicategories.IsInitial (nerve WalkingParallelPair)
    (nerveEquiv.symm WalkingParallelPair.zero) := fun h ↦ by
  obtain ⟨t⟩ := (isInitial_nerve_iff_nonempty_isInitial _).1 h
  exact left_ne_right (t.hom_ext _ _)

example : ¬ SimplicialMap.IsHFinal (X := nerve WalkingParallelPair)
    (nerveEquiv.symm WalkingParallelPair.one) := fun h ↦ by
  obtain ⟨t⟩ := h.nonempty_isTerminal_nerve
  exact left_ne_right (t.hom_ext _ _)

-- Adding a final object to the walking parallel pair gives a strongly final vertex of a
-- nerve that is not the nerve of a poset. It is H-final once Proposition 2.2.4.1 holds at
-- the pairs (Y, X), or only its first factor `f′` does. Both premises are proved in
-- `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`, which also states the
-- unconditional `SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal'`.
example : IsFinal (nerve (WithTerminal WalkingParallelPair)) (nerveEquiv.symm .star) :=
  (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨WithTerminal.starTerminal⟩

example (h : ∀ Y : (nerve (WithTerminal WalkingParallelPair)) _⦋0⦌,
    simplicialGeometricWeakEquivalences (rightMappingComparison Y (nerveEquiv.symm .star))) :
    SimplicialMap.IsHFinal (X := nerve (WithTerminal WalkingParallelPair))
      (nerveEquiv.symm .star) :=
  (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_rightMappingComparison _ h).2
    ⟨WithTerminal.starTerminal⟩

example (h : ∀ Y : (nerve (WithTerminal WalkingParallelPair)) _⦋0⦌,
    simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso
        (LeanFormalizations.Quasicategories.Straightening.sliceProjection
          (nerveEquiv.symm WithTerminal.star)) Y)) :
    SimplicialMap.IsHFinal (X := nerve (WithTerminal WalkingParallelPair))
      (nerveEquiv.symm .star) :=
  (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_fiberToStraightening _ h).2
    ⟨WithTerminal.starTerminal⟩

/-! ### Consistency with Δ[1] = N([1]) -/

example : SimplicialMap.IsHFinal (X := nerve (ULift.{u} (Fin 2))) (nerveEquiv.symm (ULift.up 1)) :=
  (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal _).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.le_last a.down)))
      fun _ _ ↦ Subsingleton.elim _ _⟩

example :
    SimplicialMap.IsHInitial (SSet.stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :=
  isHInitial_stdSimplex_zero

example : ¬ SimplicialMap.IsHInitial
    (SSet.stdSimplex.obj₀Equiv.{u}.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :=
  not_isHInitial_stdSimplex_one

-- The H-final and strongly final vertices of N([1]) agree with the existing witnesses.
example : IsFinal (nerve (ULift.{u} (Fin 2))) (nerveEquiv.symm (ULift.up 1)) ↔
    SimplicialMap.IsHFinal (X := nerve (ULift.{u} (Fin 2))) (nerveEquiv.symm (ULift.up 1)) :=
  (isFinal_nerve_iff_nonempty_isTerminal _).trans
    (SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal _).symm

example : ¬ IsFinal (nerve (ULift.{u} (Fin 2))) (nerveEquiv.symm (ULift.up 0)) := fun h ↦
  not_isHFinal_nerve_zero ((SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal _).2
    ((isFinal_nerve_iff_nonempty_isTerminal _).1 h))

/-! ### Remark 1.2.12.6 -/

example {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔
      IsFinal C.op (SSet.opObjEquiv.symm x) :=
  isInitial_iff_isFinal_op x

example {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔ ∀ n : ℕ,
      HasLiftingProperty (SSet.boundary n).ι
        (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :=
  (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).trans
    (trivialKanFibrations_iff _)

-- For a simplicial category, H-initial is H-final in the opposite simplicial category.
example {C : Type u} [EnrichedCategory SSet.{u} C] (x : C) : IsHInitial x ↔ IsHFinal (op x) :=
  isHInitial_iff_isHFinal_op x

example {C : Type u} [EnrichedCategory SSet.{u} C] (x : C) :
    IsHInitial x ↔ ∀ d : C, Nonempty (IsTerminal
      (toSimplicialGeometricHomotopyCategory.obj (x ⟶[SSet.{u}] d))) :=
  isHInitial_iff toSimplicialGeometricHomotopyCategory x

/-! ### Remark 1.2.12.8 -/

-- Every inner anodyne map is a categorical equivalence, for example `Λ[3, 2] ⟶ Δ[3]`.
example : SimplicialMap.IsCategoricalEquivalence (Λ[3, 2].ι : (Λ[3, 2] : SSet.{u}) ⟶ Δ[3]) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))

example : SimplicialMap.IsCategoricalEquivalence (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
  SimplicialMap.isCategoricalEquivalence_horn_two_one

example : ¬ IsFinal (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 2) ∧
    IsFinal (Δ[2] : SSet.{u}) ((Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]).app _
      (innerHornTwoOneVertex 2)) ∧
    ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨not_isFinal_horn_two_one_two, isFinal_stdSimplex_two_two, not_quasicategory_horn_two_one⟩

-- Along a categorical equivalence from a simplicial set that is not an ∞-category.
example : ∃ (X Y : SSet.{u}) (f : X ⟶ Y) (x : X _⦋0⦌), ¬ X.Quasicategory ∧ Y.Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence f ∧ ¬ IsFinal X x ∧ IsFinal Y (f.app _ x) :=
  exists_isCategoricalEquivalence_not_isFinal_isFinal

-- Within one simplicial set: isomorphic vertices of the homotopy category, one strongly
-- final and one not.
example : ∃ (X : SSet.{u}) (x y : X _⦋0⦌), ¬ X.Quasicategory ∧
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) ∧
    IsFinal X x ∧ ¬ IsFinal X y :=
  exists_not_quasicategory_iso_isFinal_not_isFinal

-- In the nerve of a category strong finality is finality, so strongly final vertices are
-- closed under isomorphism.
example {C : Type u} [Category.{u} C] {X Y : C} (e : X ≅ Y)
    (h : IsFinal (nerve C) (nerveEquiv.symm X)) : IsFinal (nerve C) (nerveEquiv.symm Y) := by
  obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal X).1 h
  exact (isFinal_nerve_iff_nonempty_isTerminal Y).2 ⟨t.ofIso e⟩

end InitialFinalObjectsTests

universe v

namespace InitialFinalObjectsImportTests

example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  not_quasicategory_horn_two_one

end InitialFinalObjectsImportTests
