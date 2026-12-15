import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.LeftFibrationContractibleFibers

/-!
Narrow-import regressions for both sentences of HTT Remark 2.1.3.5. Run with
`lake env lean -DwarningAsError=true tests/LeftFibrationContractibleFibersImports.lean`
after building the Book.
-/

open CategoryTheory HomotopicalAlgebra Limits HigherToposTheory
open LeanFormalizations.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeftFibrationContractibleFibersImportTests

/-! ### First sentence: Lemma 2.1.3.4 from Proposition 2.1.3.1 -/

-- Over contractible fibers every transport is an isomorphism in `H`.
example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ S, HasSimplicialHomotopyInverse (terminal.from (pullback p t)))
    {x y : S _⦋0⦌} (e : Edge x y) :
    IsIso ((leftFibrationTransport p hp).map (homMk e)) :=
  isIso_leftFibrationTransport_map_homMk_of_contractibleFibers p hp h e

-- The deduction, with the implication (2) ⇒ (1) of Proposition 2.1.3.1 as a hypothesis.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (criterion : (∀ {x y : T _⦋0⦌} (e : Edge x y),
      IsIso ((leftFibrationTransport p hp).map (homMk e))) → Fibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion p hp
    criterion h

-- Lemma 2.1.3.4 by this deduction.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport p hp h

/-! ### Second sentence: Lemma 2.1.3.3 from Proposition 2.1.3.1 -/

example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) (hp : IsLeftFibration p) : Fibration p :=
  have : IsGroupoid S.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  fibration_of_isLeftFibration_of_isGroupoid p hp

end LeftFibrationContractibleFibersImportTests
