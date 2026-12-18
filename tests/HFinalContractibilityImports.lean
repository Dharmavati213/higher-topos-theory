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

/-! (b) The hypothesis below is the Book's map of Proposition 2.2.4.1, from the
Q-realization of the Book right mapping space to the actual coherent Hom. -/

example {S : SSet.{u}} (x y : S _⦋0⦌) :
    HigherToposTheory.rightMappingRealization.obj (HigherToposTheory.rightMappingSpace x y) ⟶
      realizedHom coherentRealization coherentRealizationObjectsIso x y :=
  rightMappingComparison x y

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

/-! (d) Strongly final vertices of arbitrary simplicial sets, given Proposition 2.2.4.1. -/

end

end HFinalContractibilityImportTests

example : List Lean.Name := [
  ``HigherToposTheory.nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff,
  ``HigherToposTheory.isHFinal_iff_weakEquivalence,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_weakEquivalence,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison_iff,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening,
  ``HigherToposTheory.isFinal_of_rightAnodyneExtensions_point,
  ``HigherToposTheory.SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison,
  ``HigherToposTheory.SimplicialMap.isHFinal_of_isFinal_of_fiberToStraightening]
