module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.OrdinalFirstFiberMate

/-!
# HTT Lemma 2.2.3.7 under the geometric hypothesis

This is [HTT Lemma 2.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101)
(April 9 2017 edition, printed p. 83): for the original labeling `φ` of the
ordinal `[n]`, a right fibration `X → Δⁿ`, a projectively fibrant diagram `F`
and a weak equivalence `α : St_φ X → F`, the adjoint `X → Un_φ F` is a pointwise
equivalence of right fibrations.

Encodings: projectively fibrant over `[n]` means every value `F b` is a Kan
complex; weak equivalence of diagrams means every component of `α` is a
geometric weak homotopy equivalence (`simplicialGeometricWeakEquivalences`);
pointwise equivalence of right fibrations is `RightFibrationPointwiseEquivalence`.
The Kan-class version is
`ordinalAdjoint_pointwiseEquivalence_of_components_isIso_kanClass`; the passage
from geometric weak equivalences between Kan complexes to Kan-class isomorphisms
is `isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences`.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section

/-- HTT Lemma 2.2.3.7: the adjoint of a weak equivalence `St_φ X → F` from the
straightening of a right fibration to an objectwise Kan diagram is a pointwise
equivalence of right fibrations over `Δⁿ`. -/
theorem ordinalAdjoint_pointwiseEquivalence_of_components_weakEquivalence {n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) (hp : rightFibrations p)
    (F : SimplicialPresheafDiagram
      (discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))))
    [∀ b, (F.presheaf.value b).KanComplex]
    (α : (coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).obj
      (Over.mk p) ⟶ F)
    (hα : ∀ b, simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component α b)) :
    RightFibrationPointwiseEquivalence
      ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation n)).homEquiv
        (Over.mk p) F α) :=
  ordinalAdjoint_pointwiseEquivalence_of_components_isIso_kanClass p hp F α
    (fun b => isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (hα b))

end

end HigherToposTheory
