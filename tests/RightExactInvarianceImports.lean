module

import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.RightExactInvariance

/-!
Narrow-import witnesses for HTT Proposition 5.3.2.4 (2) and (3). Run with
`lake env lean -DwarningAsError=true tests/RightExactInvarianceImports.lean` after building the
Book.

The invariance module supplies the Book predicate of Definition 5.3.2.1, the shared
categorical-equivalence test, the isomorphism classes of function ∞-categories and the
statements below. It imports the comparison of pullbacks along isofibrations privately; that
module is imported here for its own witness and axiom audit. This file is itself a module, so it
sees only what the two modules export.
-/

open CategoryTheory HigherToposTheory

universe u v

namespace RightExactInvarianceImportTests

example {A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    {F : A ⟶ B} (hF : SSet.categoricalEquivalences F) (G : B ⟶ C) :
    IsKappaRightExact (F ≫ G) κ ↔ IsKappaRightExact G κ :=
  isKappaRightExact_comp_iff_of_categoricalEquivalence hF G

example {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {F : A ⟶ B} (hF : SSet.categoricalEquivalences F) :
    IsKappaRightExact F κ :=
  isKappaRightExact_of_categoricalEquivalence hκ hF

example {A B : SSet.{u}} {κ : Cardinal.{v}} {F F' : A ⟶ B} (hF : IsKappaRightExact F κ)
    (h : SSet.functionSpaceIsoClass F = SSet.functionSpaceIsoClass F') :
    IsKappaRightExact F' κ :=
  hF.of_functionSpaceIsoClass_eq h

example {A B : SSet.{u}} {κ : Cardinal.{v}} {F F' : A ⟶ B}
    (h : SSet.functionSpaceIsoClass F = SSet.functionSpaceIsoClass F') :
    IsKappaRightExact F κ ↔ IsKappaRightExact F' κ :=
  isKappaRightExact_iff_of_functionSpaceIsoClass_eq h

example {X Y : SSet.{u}} [Y.Quasicategory] {p : X ⟶ Y} (hp : IsRightFibration p) :
    SSet.quasicategoryIsofibrations p :=
  quasicategoryIsofibrations_of_isRightFibration hp

-- The provenance copy of the comparison of pullbacks along isofibrations.
example {C A B P C' A' B' P' : SSet.{u}}
    [C.Quasicategory] [A.Quasicategory] [C'.Quasicategory] [A'.Quasicategory]
    {g : C ⟶ A} {f : B ⟶ A} {g' : C' ⟶ A'} {f' : B' ⟶ A'}
    {πC : P ⟶ C} {πB : P ⟶ B} {πC' : P' ⟶ C'} {πB' : P' ⟶ B'}
    {r : C ⟶ C'} {p : A ⟶ A'} {q : B ⟶ B'} {m : P ⟶ P'}
    (sq : IsPullback πC πB g f) (sq' : IsPullback πC' πB' g' f')
    (hf : SSet.quasicategoryIsofibrations f) (hf' : SSet.quasicategoryIsofibrations f')
    (hleft : g ≫ p = r ≫ g') (hright : f ≫ p = q ≫ f')
    (hr : SSet.categoricalEquivalences r) (hp : SSet.categoricalEquivalences p)
    (hq : SSet.categoricalEquivalences q)
    (hπC : m ≫ πC' = πC ≫ r) (hπB : m ≫ πB' = πB ≫ q) :
    SSet.categoricalEquivalences m :=
  categoricalEquivalences_of_pullbackMap sq sq' hf hf' hleft hright hr hp hq hπC hπB

end RightExactInvarianceImportTests

/-! ### Axiom audit -/

-- The provenance copy.
#print axioms categoricalEquivalences_of_pullbackMap
-- The right fibration lemma and the general step.
#print axioms quasicategoryIsofibrations_of_isRightFibration
#print axioms isKappaRightExact_comp_iff_of_categoricalEquivalence
-- HTT Proposition 5.3.2.4 (2) for the shared test, and (3).
#print axioms isKappaRightExact_of_categoricalEquivalence
#print axioms IsKappaRightExact.of_functionSpaceIsoClass_eq
#print axioms isKappaRightExact_iff_of_functionSpaceIsoClass_eq
