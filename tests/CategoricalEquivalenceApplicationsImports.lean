module

import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

/-!
Narrow-import witnesses for `HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`. Run
with `lake env lean -DwarningAsError=true tests/CategoricalEquivalenceApplicationsImports.lean`
after building the Book.

The module alone supplies part (4) of HTT Proposition 2.3.3.8 and the whole proposition for one
witness, the example of HTT Remark 2.3.4.6 and the failure of invariance for `n ≤ 0`, the
definition of Cartesian equivalences after HTT Proposition 3.1.3.3, the conclusion of HTT
Remark 3.1.3.4, and an example for HTT Remark 1.1.5.16, all for the categorical equivalences of
HTT Definition 1.1.5.14. This file is itself a module, so it sees only what the module exports;
in particular the definition of `MarkedSSet.IsCartesianEquivalence` unfolds here. The axiom audit
lists each theorem credited in the ledger by this unit.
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

example {n : ℤ} (hn : n ≤ 0) :
    ∃ (C D : SSet.{u}) (f : C ⟶ D), C.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence f ∧
      IsNCategory n D ∧ ¬ IsNCategory n C :=
  exists_isCategoricalEquivalence_not_isNCategory hn

example {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
      SimplicialMap.IsCategoricalEquivalence
        (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  Iff.rfl

example {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : markedAnodyne f.left) :
    IsCartesianEquivalence f :=
  isCartesianEquivalence_of_markedAnodyne f hf

example : ¬ SimplicialMap.IsCategoricalEquivalence
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint

example : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  simplicialGeometricWeakEquivalences_stdSimplex _

end

end CategoricalEquivalenceApplicationsImportTests

/-! ### Axiom audit -/

-- HTT Proposition 2.3.3.8.
#print axioms isCategoricalEquivalence_minimalModel_pullback
#print axioms exists_minimalModel_isCategoricalEquivalence
-- HTT Remark 2.3.4.6.
#print axioms isCategoricalEquivalence_nerve_of_unique
#print axioms exists_isCategoricalEquivalence_not_isNCategory
-- HTT §3.1.3, the definition after Proposition 3.1.3.3, and Remark 3.1.3.4.
#print axioms isCartesianEquivalence_of_markedAnodyne
-- HTT Remark 1.1.5.16.
#print axioms SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
#print axioms simplicialGeometricWeakEquivalences_stdSimplex
