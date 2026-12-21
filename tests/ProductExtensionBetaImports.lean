module

import HigherToposTheory

open CategoryTheory CategoryTheory.Limits
open HigherToposTheory HigherToposTheory.EnrichedProductReflection
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``Diagram.support_app, ``Diagram.exists_enlarged_support, ``Diagram.beta_surjective,
    ``Diagram.isWeaklyContractible_fiberSupportFamily, ``Diagram.isWeaklyContractible_pullback_of_mono,
    ``Diagram.beta_eq_iff_common_enlargement, ``Diagram.appendAction, ``Diagram.isWeaklyContractible_beta_pullback,
    ``Diagram.beta_weakEquivalence, ``Ordinary.beta_weakEquivalence, ``simplicialGeometricWeakEquivalences_of_simplexPullbacks]

example {C : SmallSimplicialCategory.{u}} (P : Products C) (F : SimplicialPresheafDiagram C)
    [hKan : (Diagram.terminalValue P F).KanComplex]
    (hK : IsWeaklyContractible (Diagram.terminalValue P F)) {d : C} {m : ℕ}
    (σ : (Δ[m] : SSet.{u}) ⟶ (Diagram.LPlus P F).presheaf.value d) :
    IsWeaklyContractible (Diagram.fiberSupportFamily P F σ).toSSet :=
  Diagram.isWeaklyContractible_fiberSupportFamily P F σ hK
