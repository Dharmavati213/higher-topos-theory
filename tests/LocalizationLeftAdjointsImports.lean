module

import HigherToposTheory

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.LocalizationLeftAdjoints
open scoped Simplicial

universe u v

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {J : Type v}
    {S : J → ((Δ[1] : SSet.{u}) ⟶ C)} {L : C ⟶ (localObjects S : SSet.{u})}
    (adj : IsQuasicategoryLeftAdjoint L (inclusion S)) (x : (FunLeft C D : SSet.{u}) _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (precomposition adj (D := D)) ∧
      precomposition adj ≫ (FunLeft C D).ι = (FunLeft (localObjects S : SSet.{u}) D).ι ≫ (pre L).app D ∧
      ((mapHomotopyCategory (precomposition adj)).essImage (HomotopyCategory.mk x) ↔
        Inverts S (leftFunctor x)) :=
  ⟨precomposition_isFullyFaithful adj, precomposition_ι adj, mem_essImage_precomposition_iff adj x⟩
