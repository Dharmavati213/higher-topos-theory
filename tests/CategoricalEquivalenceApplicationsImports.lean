module

import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

/-!
Import checks for `HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`. Run
with `lake env lean -DwarningAsError=true tests/CategoricalEquivalenceApplicationsImports.lean`
after building the Book.
See `Examples/NCategoryCounterexamples.lean` for witnesses.
-/

open CategoryTheory Limits SSet HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u v

namespace CategoricalEquivalenceApplicationsImportTests
noncomputable section

example {X S T : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (g : T ⟶ S) :
    SimplicialMap.IsCategoricalEquivalence (pullback.map ((minimalModel p).ι ≫ p) g p g
      (minimalModel p).ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  isCategoricalEquivalence_minimalModel_pullback p g

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    ∃ (X' : X.Subcomplex) (r : X ⟶ X'), X'.ι ≫ r = 𝟙 _ ∧
      IsMinimalInnerFibration (X'.ι ≫ p) ∧ r ≫ X'.ι ≫ p = p ∧
      IsHomotopicRelOver p X'.ι X'.ι p (𝟙 X) (r ≫ X'.ι) ∧
      ∀ {T : SSet.{u}} (g : T ⟶ S), SimplicialMap.IsCategoricalEquivalence
        (pullback.map (X'.ι ≫ p) g p g X'.ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  exists_minimalModel_isCategoricalEquivalence p

example {E : Type u} [Category.{v} E] [∀ a b : E, Unique (a ⟶ b)] (x : E) :
    SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (nerve E)) ∧
      SimplicialMap.IsCategoricalEquivalence (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E) :=
  isCategoricalEquivalence_nerve_of_unique x

example {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
      SimplicialMap.IsCategoricalEquivalence
        (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  Iff.rfl

example {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : markedAnodyne f.left) :
    IsCartesianEquivalence f :=
  isCartesianEquivalence_of_markedAnodyne f hf

end

end CategoricalEquivalenceApplicationsImportTests
