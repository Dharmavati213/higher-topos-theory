module
import HigherToposTheory.Chapter5.FilteredContractible

/-!
Narrow-import witnesses for HTT Lemma 5.3.1.20.
Run with `lake env lean -DwarningAsError=true tests/FilteredContractibleImports.lean`
after building the Book.

The module alone supplies the lemma, its form for every regular cardinal and the
general criterion through weakly contractible factors of finite simplicial subsets.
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

-- A right cone is its own witness: its finite simplicial subsets factor through it.
example (K : SSet.{u}) : IsWeaklyContractible (simplicialRightCone K) :=
  isWeaklyContractible_of_finite_factorization fun A _ ↦
    ⟨_, A.ι, 𝟙 _, isWeaklyContractible_simplicialRightCone K, Category.comp_id _⟩

end FilteredContractibleImportTests

#print axioms HigherToposTheory.isWeaklyContractible_of_finite_factorization
#print axioms HigherToposTheory.isWeaklyContractible_of_extend_simplicialRightCone
#print axioms HigherToposTheory.IsFiltered.isWeaklyContractible
#print axioms HigherToposTheory.IsKappaFiltered.isWeaklyContractible
