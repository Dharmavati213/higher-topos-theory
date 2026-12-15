import HigherToposTheory

/-!
Probes for HTT Lemma 2.2.3.7 under the geometric hypothesis. Run with
`lake env lean -DwarningAsError=true tests/OrdinalStraighteningEquivalence.lean`
after building the Book.
-/

open CategoryTheory SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace OrdinalStraighteningEquivalenceTests
noncomputable section

-- The theorem at the nonterminal ordinal [1] and at a general ordinal.
example {X : SSet.{u}} (p : X ⟶ Δ[1]) (hp : rightFibrations p)
    (F : SimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 2)))))
    [∀ b, (F.presheaf.value b).KanComplex]
    (α : (coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation 1)).obj
      (Over.mk p) ⟶ F)
    (hα : ∀ b, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α b)) :
    RightFibrationPointwiseEquivalence
      ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation 1)).homEquiv
        (Over.mk p) F α) :=
  ordinalAdjoint_pointwiseEquivalence_of_components_weakEquivalence p hp F α hα

-- The geometric hypothesis follows from Kan-class invertibility of the components,
-- recovering the Kan-class version for every vertex label.
example {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (hp : rightFibrations p)
    (F : SimplicialPresheafDiagram (discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))))
    [∀ b, (F.presheaf.value b).KanComplex]
    (α : (coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).obj
      (Over.mk p) ⟶ F)
    (hα : ∀ b, IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component α b))) :
    RightFibrationPointwiseEquivalence
      ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation n)).homEquiv
        (Over.mk p) F α) :=
  ordinalAdjoint_pointwiseEquivalence_of_components_weakEquivalence p hp F α
    (fun b => simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ (hα b))

end
end OrdinalStraighteningEquivalenceTests
