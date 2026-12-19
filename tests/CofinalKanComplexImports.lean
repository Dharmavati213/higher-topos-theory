import HigherToposTheory.Chapter4.CofinalKanComplex

/-!
Narrow-import signature checks for `HigherToposTheory.Chapter4.CofinalKanComplex`
(HTT Corollary 4.1.2.6 and its duals / consequences).
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

section CofinalKanComplexImports

#check @isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex
#check @isLeftCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex
#check @isCofinal_op_iff_simplicialGeometricWeakEquivalences_of_kanComplex
#check @isCofinal_terminal_iff_isWeaklyContractible
#check @isLeftCofinal_terminal_iff_isWeaklyContractible
#check @isRightAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex
#check @isLeftAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex
#check @anodyneExtensions_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex
#check @isRightAnodyne_iff_anodyneExtensions_of_kanComplex
#check @isLeftAnodyne_iff_anodyneExtensions_of_kanComplex
#check @isColimitDiagram_const_of_isWeaklyContractible
#check @isLimitCone_const_of_isWeaklyContractible
#check @isInfinityLimit_const_of_isWeaklyContractible

example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) :
    IsCofinal p ↔ simplicialGeometricWeakEquivalences p :=
  isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex p

example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) :
    IsCofinal (SSet.opFunctor.map p) ↔ simplicialGeometricWeakEquivalences p :=
  isCofinal_op_iff_simplicialGeometricWeakEquivalences_of_kanComplex p

example (X : SSet.{u}) :
    IsCofinal (SSet.stdSimplex.isTerminalObj₀.from X) ↔ IsWeaklyContractible X :=
  isCofinal_terminal_iff_isWeaklyContractible X

example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) [Mono p] :
    IsRightAnodyne p ↔ simplicialGeometricWeakEquivalences p :=
  isRightAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex p

example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) [Mono p] :
    SSet.anodyneExtensions p ↔ simplicialGeometricWeakEquivalences p :=
  anodyneExtensions_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex p

end CofinalKanComplexImports
