module
import HigherToposTheory.Chapter5.FilteredContractible

/-!
Narrow-import witnesses for HTT Lemma 5.3.1.20.
Run with `lake env lean -DwarningAsError=true tests/FilteredContractibleImports.lean`
after building the Book.

The module alone supplies the lemma, its form for every regular cardinal, the
general criterion through weakly contractible factors of finite simplicial subsets
and its form for right cone extensions.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace FilteredContractibleImportTests

example {C : SSet.{u}} (hC : IsFiltered C) : IsWeaklyContractible C :=
  hC.isWeaklyContractible

example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) :
    IsWeaklyContractible C :=
  hC.isWeaklyContractible

-- The nerve of a nonempty directed poset.
example (A : Type u) [PartialOrder A] [IsDirectedOrder A] [Nonempty A] :
    IsWeaklyContractible (nerve A) :=
  IsFiltered.isWeaklyContractible <|
    (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
      have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
      S.toFinite.bddAbove

-- The cone criterion applied to the point: every diagram in `Δ[0]` extends over its
-- right cone by the map to the terminal object.
example : IsWeaklyContractible (Δ[0] : SSet.{u}) :=
  isWeaklyContractible_of_extend_simplicialRightCone fun _ _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end FilteredContractibleImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_of_finite_factorization,
  ``HigherToposTheory.isWeaklyContractible_of_extend_simplicialRightCone,
  ``HigherToposTheory.IsFiltered.isWeaklyContractible,
  ``HigherToposTheory.IsKappaFiltered.isWeaklyContractible]
