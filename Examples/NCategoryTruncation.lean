module

import HigherToposTheory.Chapter2.NCategoryTruncation
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-! Two instances of the truncation characterization. The walking isomorphism
is not itself a `(-1)`-category, but its functor simplicial sets have contractible
right mapping spaces. The nerve of the two-element chain has a minimal
`0`-category model. -/

open CategoryTheory Limits HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

local instance : coherentIso.{0}.Quasicategory :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

private theorem walkingIso_rightMappingSpace_contractible
    (x y : coherentIso.{0} _⦋0⦌) : IsHomotopyTruncated (-2) (rightMappingSpace x y) := by
  have h := (tfae_categoricalEquivalence_isNCategory (C := coherentIso.{0}) (n := -1) le_rfl).out 2 3
  have he : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} :=
    .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion
  exact h.1 ⟨Δ[0], coherentIso.sourceInclusion, isNCategory_stdSimplex_zero (-1), he⟩ x y

example : ¬ IsNCategory (-1) coherentIso.{0} ∧
    ∀ a b : functorSimplicialSet (Δ[1] : SSet.{0}) coherentIso.{0} _⦋0⦌,
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (rightMappingSpace a b)) := by
  refine ⟨fun h ↦ not_isNCategory_zero_coherentIso (h.of_le (by decide)), fun a b ↦ ?_⟩
  let : (functorSimplicialSet (Δ[1] : SSet.{0}) coherentIso.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  exact isHomotopyTruncated_neg_two_iff.1
    (functorSimplicialSet_rightMappingSpace_isHomotopyTruncated Δ[1] coherentIso
      le_rfl walkingIso_rightMappingSpace_contractible a b)

example : ∃ (A : (nerve (Fin 2) : SSet.{0}).Subcomplex) (r : nerve (Fin 2) ⟶ A),
    A.ι ≫ r = 𝟙 _ ∧ IsMinimalQuasicategory A ∧ IsNCategory 0 A := by
  let C := (nerve (Fin 2) : SSet.{0})
  have h := tfae_categoricalEquivalence_isNCategory (C := C) (n := 0) (by decide)
  have hModel : ∃ (D : SSet.{0}) (f : D ⟶ C), IsNCategory 0 D ∧
      SimplicialMap.IsCategoricalEquivalence f :=
    ⟨C, 𝟙 C, isNCategory_zero_nerve (Fin 2), .of_isIso _⟩
  have hMaps := (h.out 2 3).1 hModel
  obtain ⟨A, r, hr, hMin, _, hA⟩ := (h.out 3 1).1 hMaps
  exact ⟨A, r, hr, hMin, hA⟩
