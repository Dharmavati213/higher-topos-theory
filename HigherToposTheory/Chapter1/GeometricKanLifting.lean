module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Geometric weak equivalences and the Kan lifting classes

The Kan replacement comparison identifies anodyne extensions with the
geometric weak-equivalence monomorphisms, and trivial Kan fibrations with
the geometric weak-equivalence Kan fibrations. The first comparison supplies
the cofibration input in
[HTT Corollary 3.1.4.4, printed p. 162](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- The anodyne extensions are precisely the monomorphisms that realize to
weak homotopy equivalences. -/
theorem anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences
    {A B : SSet.{u}} (f : A ⟶ B) :
    anodyneExtensions f ↔ Mono f ∧ simplicialGeometricWeakEquivalences f :=
  (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map f).trans
    (and_congr_right fun _ ↦
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).symm)

/-- A Kan fibration over any simplicial base is a geometric weak equivalence
exactly when it lifts against every monomorphism. -/
theorem rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p] :
    (monomorphisms SSet.{u}).rlp p ↔ simplicialGeometricWeakEquivalences p :=
  (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration p).trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p).symm

end HigherToposTheory
