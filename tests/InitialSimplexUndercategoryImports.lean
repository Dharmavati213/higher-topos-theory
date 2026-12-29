module

import HigherToposTheory.Chapter4.InitialSimplexUndercategory

/-!
Narrow-import witnesses for HTT Lemma 4.2.3.3. Run with
`lake env lean -DwarningAsError=true tests/InitialSimplexUndercategoryImports.lean` after
building the Book.

The module alone supplies the Book undercategories and their restriction, the trivial Kan
fibration predicate, strong initiality, the initiality of Remark 1.2.12.6 and, through
`HigherToposTheory.Chapter2.StandardHornBoundaryJoin`, the identification of joined boundaries
with a boundary. This file is itself a module, so it sees only what the module exports.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace InitialSimplexUndercategoryImportTests

-- The printed statement, for a quasicategory and an H-initial vertex, at the 2-simplices.
example {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hσ : SimplicialMap.IsHInitial (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    HasLiftingProperty (boundary 3).ι (simplicialUndercategoryChange
      (r := (boundary 2).ι ≫ σ) σ (boundary 2).ι (𝟙 C) (by simp)) :=
  (trivialKanFibrations_iff _).1
    (trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isHInitial σ hσ) 3

-- The strong form needs no quasicategory hypothesis.
example {C : SSet.{u}} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hσ : IsInitial C (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    HasLiftingProperty (boundary 0).ι (simplicialUndercategoryChange
      (r := (boundary n).ι ≫ σ) σ (boundary n).ι (𝟙 C) (by simp)) :=
  (trivialKanFibrations_iff _).1
    (trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isInitial σ hσ) 0

-- The boundary identification, read at its first face.
example (a m : ℕ) :
    Subcomplex.range
        (simplicialJoinBifunctor.map ((boundary (a + 1)).ι ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫
          (standardHornBoundaryJoinIso a m).hom) ≤ boundary (a + m + 2) :=
  standardBoundaryJoin_range_sup.{u} a m ▸ le_sup_left

end InitialSimplexUndercategoryImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isInitial,
  ``trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isHInitial,
  ``trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_zero_iff,
  ``standardBoundaryJoin_range_sup,
  ``standardBoundaryJoinArrowIso,
  ``standardHornBoundaryJoinIso_inl_zero]
