import HigherToposTheory.Chapter2.HFinalContractibility

/-!
Narrow-import API checks for the weak contractibility form of HTT Definition 1.2.12.1, the
reduction of Proposition 2.2.4.1 to its first factor and the conditional forms of
Corollary 1.2.12.5. Run with
`lake env lean -DwarningAsError=true tests/HFinalContractibilityImports.lean` after building
the Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u v

namespace HFinalContractibilityImportTests

noncomputable section

/-! (a) Final objects of H, and finality as weak contractibility of hom objects. -/

example (A : SSet.{u}) :
    Nonempty (IsTerminal (toSimplicialGeometricHomotopyCategory.obj A)) ↔
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from A) :=
  nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff A

example {C : Type v} [EnrichedCategory SSet.{u} C] (x : C) :
    IsHFinal x ↔ ∀ d : C,
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (d ⟶[SSet.{u}] x)) :=
  isHFinal_iff_weakEquivalence x

example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ x : X _⦋0⦌, simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        (realizedHom coherentRealization coherentRealizationObjectsIso x y)) :=
  SimplicialMap.isHFinal_iff_weakEquivalence y

example (K : SSet.{u}) [K.KanComplex] :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from K) ↔
      trivialKanFibrations (terminal.from K) :=
  simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations K

/-! (b) The hypothesis below is the Book's map of Proposition 2.2.4.1, from the
Q-realization of the Book right mapping space to the actual coherent Hom. -/

example {S : SSet.{u}} (x y : S _⦋0⦌) :
    HigherToposTheory.rightMappingRealization.obj (HigherToposTheory.rightMappingSpace x y) ⟶
      realizedHom coherentRealization coherentRealizationObjectsIso x y :=
  rightMappingComparison x y

example {S : SSet.{u}} [S.Quasicategory] (x y : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison x y) ↔
      simplicialGeometricWeakEquivalences (Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso (Straightening.sliceProjection y) x) :=
  simplicialGeometricWeakEquivalences_rightMappingComparison_iff x y

-- The first factor `f′` has the shared strict fiber of `S_{/y} → S` at `x` as its source.
example {S : SSet.{u}} (x y : S _⦋0⦌) :
    HigherToposTheory.rightMappingRealization.obj (pullback (Straightening.sliceProjection y)
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)) ⟶
      realizedHom coherentRealization coherentRealizationObjectsIso
        (Straightening.atBase (Straightening.sliceProjection y) x)
        (Straightening.apex (Straightening.sliceProjection y)) :=
  Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso
    (Straightening.sliceProjection y) x

/-! (c) Both directions of Corollary 1.2.12.5 at a vertex where Proposition 2.2.4.1 holds. -/

example {S : SSet.{u}} {x y : S _⦋0⦌}
    (h : simplicialGeometricWeakEquivalences (rightMappingComparison x y)) :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from
        (realizedHom coherentRealization coherentRealizationObjectsIso x y)) ↔
      simplicialGeometricWeakEquivalences
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) :=
  simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff h

example {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌)
    (h : ∀ x : S _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison x y)) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison y h

example {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌)
    (h : ∀ x : S _⦋0⦌, simplicialGeometricWeakEquivalences
      (Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso
        (Straightening.sliceProjection y) x)) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening y h

/-! (d) Strongly final vertices of arbitrary simplicial sets, given Proposition 2.2.4.1. -/

example {S : SSet.{u}} [S.Quasicategory] {y : S _⦋0⦌}
    (h : rightAnodyneExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)) : IsFinal S y :=
  isFinal_of_rightAnodyneExtensions_point h

example {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y)
    (h : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison hy h

example {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y)
    (h : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso (Straightening.sliceProjection b) a)) :
    SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_isFinal_of_fiberToStraightening hy h

end

end HFinalContractibilityImportTests
