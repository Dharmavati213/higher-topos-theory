module

import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.CategoryTheory.Limits.Lattice

/-! The same model category admits a Quillen equivalence and a Quillen adjunction
that fails the criterion on an explicit pair of objects. -/

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.Examples

private abbrev P := Set Bool

local instance cofibrationsP : CategoryWithCofibrations P where
  cofibrations := ⊤

local instance fibrationsP : CategoryWithFibrations P where
  fibrations := ⊤

local instance weakEquivalencesP : CategoryWithWeakEquivalences P where
  weakEquivalences := isomorphisms P

local instance : ModelCategory P where
  categoryWithCofibrations := cofibrationsP
  categoryWithFibrations := fibrationsP
  categoryWithWeakEquivalences := weakEquivalencesP
  cm2 := inferInstanceAs (isomorphisms P).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms P).IsStableUnderRetracts
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := ⟨fun _ _ => trivial⟩
  cm4a {A B X Y} i p := by
    intro _ _ _
    have : IsIso i := (weakEquivalence_iff i).1 inferInstance
    infer_instance
  cm4b {A B X Y} i p := by
    intro _ _ _
    have : IsIso p := (weakEquivalence_iff p).1 inferInstance
    infer_instance
  cm5a := ⟨fun f => ⟨{
    Z := _
    i := 𝟙 _
    p := f
    hi := ⟨trivial, inferInstanceAs (IsIso (𝟙 _))⟩
    hp := trivial }⟩⟩
  cm5b := ⟨fun f => ⟨{
    Z := _
    i := f
    p := 𝟙 _
    hi := trivial
    hp := ⟨trivial, inferInstanceAs (IsIso (𝟙 _))⟩ }⟩⟩

local instance (x : P) : IsCofibrant x := (cofibration_iff _).2 trivial

local instance (x : P) : IsFibrant x := (fibration_iff _).2 trivial

private theorem identityQuillen : IsQuillenAdjunction (Adjunction.id (C := P)) where
  map_cofibration {_ _} _ hf := hf
  map_trivialCofibration {_ _} _ hf := hf

example : identityQuillen.leftDerived.IsEquivalence ∧ identityQuillen.rightDerived.IsEquivalence := by
  have h := identityQuillen.left_isEquivalence_iff_criterion.2 (by
    intro X Y _ _ f
    rfl)
  exact ⟨h, identityQuillen.left_isEquivalence_iff_right.1 h⟩

private def bottom : P ⥤ P := (Functor.const P).obj ⊥

private def top : P ⥤ P := (Functor.const P).obj ⊤

private def constantAdjunction : bottom ⊣ top where
  unit := { app := fun _ => homOfLE le_top }
  counit := { app := fun _ => homOfLE bot_le }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

private theorem constantQuillen : IsQuillenAdjunction constantAdjunction where
  map_cofibration {_ _} _ _ := trivial
  map_trivialCofibration {_ _} _ _ := ⟨trivial, inferInstanceAs (IsIso (𝟙 (⊥ : P)))⟩

example : ¬ constantQuillen.leftDerived.IsEquivalence ∧
    ¬ constantQuillen.rightDerived.IsEquivalence := by
  have h : ¬ constantQuillen.WeakEquivalenceCriterion := by
    intro hc
    let f := (constantAdjunction.homEquiv (⊤ : P) ⊤).symm (𝟙 (⊤ : P))
    have hId : WeakEquivalence (𝟙 (⊤ : P)) :=
      (weakEquivalence_iff _).2 (inferInstanceAs (IsIso (𝟙 (⊤ : P))))
    have hw := (hc (⊤ : P) ⊤ (𝟙 (⊤ : P))).1 hId
    have hf : IsIso f := (weakEquivalence_iff _).1 hw
    let inverse := @CategoryTheory.inv _ _ _ _ f hf
    have hle : (⊤ : P) ≤ ⊥ := leOfHom inverse
    exact Set.notMem_empty true (hle (Set.mem_univ true))
  exact ⟨fun e => h (constantQuillen.left_isEquivalence_iff_criterion.1 e),
    fun e => h (constantQuillen.right_isEquivalence_iff_criterion.1 e)⟩

end HigherToposTheory.Examples
