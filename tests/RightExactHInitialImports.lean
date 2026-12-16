module

import HigherToposTheory.Chapter5.RightExactHInitial

/-!
Narrow-import witnesses for HTT Lemma 5.3.2.7 in its printed form. Run with
`lake env lean -DwarningAsError=true tests/RightExactHInitialImports.lean` after building the
Book.

The module alone supplies the Book predicate of Definition 5.3.2.1, the predicate of the dual of
Definition 1.2.12.1 and the lemma for initial objects in that sense. This file is itself a
module, so it sees only what the module exports.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u v

namespace RightExactHInitialImportTests

example {A B : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B} (hF : IsKappaRightExact F κ)
    {x : A _⦋0⦌} (hx : SimplicialMap.IsHInitial x) :
    SimplicialMap.IsHInitial (F.app (op ⦋0⦌) x) :=
  hF.isHInitial_image hx

example {A B : SSet.{u}} {F : A ⟶ B} (hF : IsRightExact F) {x : A _⦋0⦌}
    (hx : SimplicialMap.IsHInitial x) : SimplicialMap.IsHInitial (F.app (op ⦋0⦌) x) :=
  hF.isHInitial_image hx

end RightExactHInitialImportTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``IsKappaRightExact.isHInitial_image]
