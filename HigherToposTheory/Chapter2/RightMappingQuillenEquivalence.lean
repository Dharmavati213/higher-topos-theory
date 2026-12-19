module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# The Q-realization Quillen equivalence

[HTT Proposition 2.2.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=95)
(April 9, 2017, printed p. 77). The actual Q-realization preserves
cofibrations and weak equivalences. The maximum projection identifies its
derived endofunctor of the Kan homotopy category with the identity. The
right adjoint preserves Kan fibrations by transporting the horn tests.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual Q-realization preserves the cofibrations of the Kan model structure. -/
theorem cofibration_rightMappingRealization_map {A B : SSet.{u}} (f : A ⟶ B)
    [Cofibration f] : Cofibration (rightMappingRealization.map f) := by
  let := preservesMonomorphisms_rightMappingRealization coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves
  exact SSet.modelCategoryQuillen.cofibration_of_mono _

/-- The maximum projection detects geometric weak equivalences after Q-realization. -/
theorem geometricWeakEquivalence_rightMappingRealization_map_iff {A B : SSet.{u}}
    (f : A ⟶ B) :
    simplicialGeometricWeakEquivalences (rightMappingRealization.map f) ↔
      simplicialGeometricWeakEquivalences f := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact isIso_map_rightMappingRealization_iff coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves f

/-- Q-realization carries trivial Kan cofibrations to trivial Kan cofibrations. -/
theorem anodyneExtensions_rightMappingRealization_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SSet.anodyneExtensions f) : SSet.anodyneExtensions (rightMappingRealization.map f) := by
  obtain ⟨hMono, hInv⟩ := (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map f).1 hf
  let : Cofibration f := (SSet.modelCategoryQuillen.cofibration_iff f).2 hMono
  exact (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).2
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).1 (cofibration_rightMappingRealization_map f),
      (isIso_map_rightMappingRealization_iff coherentRealizationObjectsIso
        coherentRealizationStdSimplexIso coherentRightMapping_preserves f).2 hInv⟩

/-- The actual Q-singular functor preserves Kan fibrations. -/
theorem fibration_rightMappingSingular_map {A B : SSet.{u}} (p : A ⟶ B) [Fibration p] :
    Fibration ((rightMappingSingular coherentRealizationObjectsIso).map p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro X Y i hi
  have ha : SSet.anodyneExtensions i := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact le_llp_rlp _ _ hi
  exact (coherentRightMappingAdjunction.hasLiftingProperty_iff i p).1
    (anodyneExtensions_rightMappingRealization_map ha p
      ((HomotopicalAlgebra.fibration_iff p).1 inferInstance))

/-- The Q-singular complex of a Kan complex is Kan. -/
theorem kanComplex_rightMappingSingular_obj (X : SSet.{u}) [X.KanComplex] :
    ((rightMappingSingular coherentRealizationObjectsIso).obj X).KanComplex := by
  let := coherentRightMappingAdjunction.isRightAdjoint
  exact (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj
    (rightMappingSingular coherentRealizationObjectsIso))).2
    (fibration_rightMappingSingular_map (terminal.from X))

/-- The composite of Q-realization with Kan localization inverts geometric weak equivalences. -/
theorem rightMappingRealization_invertsGeometricWeakEquivalences :
    simplicialGeometricWeakEquivalences.{u}.IsInvertedBy
      (rightMappingRealization ⋙ toKanHomotopyCategory) := by
  intro A B f hf
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    ((geometricWeakEquivalence_rightMappingRealization_map_iff f).2 hf)

/-- The derived endofunctor induced by the actual Q-realization on Kan localization. -/
def rightMappingRealizationDerived : KanHomotopyCategory.{u} ⥤ KanHomotopyCategory.{u} :=
  Localization.lift _ rightMappingRealization_invertsGeometricWeakEquivalences toKanHomotopyCategory

/-- The canonical comparison with Q-realization followed by localization. -/
def rightMappingRealizationDerivedComparison :
    toKanHomotopyCategory.{u} ⋙ rightMappingRealizationDerived ≅
      rightMappingRealization ⋙ toKanHomotopyCategory :=
  Localization.fac _ rightMappingRealization_invertsGeometricWeakEquivalences toKanHomotopyCategory

/-- The localization comparison has the left derived universal property. -/
theorem rightMappingRealizationDerived_isLeftDerivedFunctor :
    rightMappingRealizationDerived.{u}.IsLeftDerivedFunctor
      rightMappingRealizationDerivedComparison.hom simplicialGeometricWeakEquivalences :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ rightMappingRealizationDerivedComparison

/-- The natural maximum projection identifies the derived Q-realization with the identity. -/
def rightMappingRealizationDerivedIso :
    rightMappingRealizationDerived.{u} ≅ 𝟭 KanHomotopyCategory.{u} := by
  letI : Localization.Lifting toKanHomotopyCategory simplicialGeometricWeakEquivalences
      (rightMappingRealization ⋙ toKanHomotopyCategory) rightMappingRealizationDerived :=
    ⟨rightMappingRealizationDerivedComparison⟩
  exact Localization.liftNatIso toKanHomotopyCategory simplicialGeometricWeakEquivalences
    _ _ _ _ (rightMappingRealizationKanIso coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves)

/-- The actual left derived Q-realization is an equivalence. -/
theorem rightMappingRealizationDerived_isEquivalence :
    rightMappingRealizationDerived.{u}.IsEquivalence :=
  Functor.isEquivalence_of_iso rightMappingRealizationDerivedIso.symm

end

end HigherToposTheory
