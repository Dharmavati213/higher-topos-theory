module

import HigherToposTheory.Chapter4.InitialObjectDuality

/-!
Narrow-import witnesses for the dual of HTT Corollary 1.2.12.5 (Remark 1.2.12.6). Run with
`lake env lean -DwarningAsError=true tests/InitialObjectDualityImports.lean` after building the
Book.

The module alone supplies both assertions of the dual of Corollary 1.2.12.5, the comparison of
H-initiality with H-finality in the simplicial opposite, the printed reformulation of the dual of
Definition 1.2.12.1 and the invariance of both notions under inner anodyne maps. This file is
itself a module, so it sees only what the module exports. The axiom audit lists each theorem
credited in the ledger by this unit.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open scoped Simplicial

universe u

namespace InitialObjectDualityImportTests
noncomputable section

example {S : SSet.{u}} [S.Quasicategory] (x : S _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ IsInitial S x :=
  SimplicialMap.isHInitial_iff_isInitial x

example {C : SSet.{u}} {x : C _⦋0⦌} (hx : IsInitial C x) : SimplicialMap.IsHInitial x :=
  SimplicialMap.IsHInitial.of_isInitial hx

example {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ SimplicialMap.IsHFinal (X := X.op) (opObjEquiv.symm x) :=
  SimplicialMap.isHInitial_iff_isHFinal_op x

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : innerAnodyneExtensions f) (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) ↔ SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions hf x

end

end InitialObjectDualityImportTests

/-! ### Axiom audit -/

-- The dual of HTT Corollary 1.2.12.5 (Remark 1.2.12.6).
#print axioms SimplicialMap.isHInitial_iff_isInitial
#print axioms SimplicialMap.isInitial_of_isHInitial
#print axioms SimplicialMap.IsHInitial.of_isInitial
-- HTT Remark 1.2.12.6 for Definition 1.2.12.1: comparison with the simplicial opposite.
#print axioms SimplicialMap.isHInitial_iff_isHFinal_op
-- The dual of the printed reformulation of Definition 1.2.12.1.
#print axioms isHInitial_iff_weakEquivalence
#print axioms SimplicialMap.isHInitial_iff_weakEquivalence
-- Invariance under inner anodyne maps.
#print axioms SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions
#print axioms SimplicialMap.isHFinal_iff_of_innerAnodyneExtensions
