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

-- Non-vacuity: for every right fibration over Δ[n] the actual pointwise Kan replacement
-- of the straightening and its unit satisfy all hypotheses, so the adjoint of the unit
-- is a pointwise equivalence.
example {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (hp : rightFibrations p) :
    let G := (coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).obj
      (Over.mk p)
    RightFibrationPointwiseEquivalence
      ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation n)).homEquiv
        (Over.mk p) G.kanReplacement G.kanReplacementUnit) := by
  intro G
  have : ∀ b, (G.kanReplacement.presheaf.value b).KanComplex :=
    G.kanReplacement_value_kanComplex
  exact ordinalAdjoint_pointwiseEquivalence_of_components_weakEquivalence p hp
    G.kanReplacement G.kanReplacementUnit G.kanReplacementUnit_component_weakEquivalence

-- Concrete instance: the identity right fibration over Δ[1] (a nonterminal ordinal).
example : RightFibrationPointwiseEquivalence
    ((coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation 1)).homEquiv
      (Over.mk (𝟙 Δ[1])) ((coherentStraighteningFunctor
        (coherentRealizationOrdinalAugmentation 1)).obj (Over.mk (𝟙 Δ[1]))).kanReplacement
      ((coherentStraighteningFunctor
        (coherentRealizationOrdinalAugmentation 1)).obj (Over.mk (𝟙 Δ[1]))).kanReplacementUnit) :=
  have : ∀ b, (((coherentStraighteningFunctor
        (coherentRealizationOrdinalAugmentation 1)).obj (Over.mk (𝟙 Δ[1]))).kanReplacement.presheaf.value b).KanComplex :=
    fun b => SimplicialPresheafDiagram.kanReplacement_value_kanComplex _ b
  ordinalAdjoint_pointwiseEquivalence_of_components_weakEquivalence _
    (MorphismProperty.of_isIso _ _) _ _ (fun b => SimplicialPresheafDiagram.kanReplacementUnit_component_weakEquivalence _ b)

end
end OrdinalStraighteningEquivalenceTests
