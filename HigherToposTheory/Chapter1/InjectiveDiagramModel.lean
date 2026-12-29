module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.WeakSaturationMinimality

import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# The injective model structure from diagram generators

In the injective case of [HTT Proposition A.2.8.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=848),
the two classes on the left of the weak factorization systems are objectwise.
This construction takes small weakly saturated generators for those classes
and identifies the right classes on the original functor category.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u v w

namespace HigherToposTheory

noncomputable section

variable (J : Type u) [SmallCategory J] (A : Type v) [Category.{w} A] [ModelCategory A]

/-- A trivial injective cofibration is a trivial cofibration at every object. -/
theorem injectiveTrivialCofibrations_eq :
    injectiveCofibrations J A ⊓ diagramWeakEquivalences J A =
      (trivialCofibrations A).functorCategory J := by
  ext X Y f
  exact forall_and.symm

omit [ModelCategory A] in
private theorem objectwise_rlp_le [HasCoproducts.{u} A]
    (P : MorphismProperty A) (hP : P.rlp.llp ≤ P) :
    (P.functorCategory J).rlp ≤ P.rlp.functorCategory J := by
  intro X Y p hp j B C i hi
  apply ((evaluationAdjunctionRight A j).hasLiftingProperty_iff i p).1
  apply hp
  intro k
  apply hP
  intro E F q hq
  change HasLiftingProperty (Limits.Sigma.map (fun _ : j ⟶ k ↦ i)) q
  let : ∀ _ : j ⟶ k, HasLiftingProperty i q := fun _ ↦ hq _ hi
  infer_instance

/-- Lifting against every injective cofibration forces an objectwise
trivial fibration. -/
theorem injectiveCofibrations_rlp_le_objectwiseTrivialFibrations [HasCoproducts.{u} A] :
    (injectiveCofibrations J A).rlp ≤ (trivialFibrations A).functorCategory J := by
  rw [injectiveCofibrations, ← cofibrations_rlp]
  exact objectwise_rlp_le J A _ (by rw [cofibrations_rlp, trivialFibrations_llp])

/-- An injective fibration is a fibration at every object. -/
theorem injectiveFibrations_le_projectiveFibrations [HasCoproducts.{u} A] :
    injectiveFibrations J A ≤ projectiveFibrations J A := by
  rw [injectiveFibrations, injectiveTrivialCofibrations_eq, projectiveFibrations,
    ← trivialCofibrations_rlp]
  exact objectwise_rlp_le J A _ (by rw [trivialCofibrations_rlp, fibrations_llp])

private theorem objectwiseWeakEquivalences_twoOutOfThree :
    (diagramWeakEquivalences J A).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg j := (weakEquivalences A).comp_mem (f.app j) (g.app j) (hf j) (hg j)
  of_precomp f g hf h j := (weakEquivalences A).of_precomp (f.app j) (g.app j) (hf j) (h j)
  of_postcomp f g hg h j := (weakEquivalences A).of_postcomp (f.app j) (g.app j) (hg j) (h j)

/-- The right lifting class of the injective cofibrations is the intersection
of the injective fibrations with the diagram weak equivalences. The reverse
inclusion uses the cofibration factorization and the right retract argument. -/
theorem injectiveCofibrations_rlp_eq [HasCoproducts.{u} A]
    [HasFactorization (injectiveCofibrations J A) (injectiveCofibrations J A).rlp] :
    (injectiveCofibrations J A).rlp =
      injectiveFibrations J A ⊓ diagramWeakEquivalences J A := by
  apply le_antisymm
  · exact le_inf (antitone_rlp inf_le_left)
      (fun _ _ p hp j ↦ (injectiveCofibrations_rlp_le_objectwiseTrivialFibrations J A p hp j).2)
  · intro X Y p hp
    let d := factorizationData (injectiveCofibrations J A) (injectiveCofibrations J A).rlp p
    have hw : diagramWeakEquivalences J A d.p :=
      fun j ↦ (injectiveCofibrations_rlp_le_objectwiseTrivialFibrations J A d.p d.hp j).2
    let := objectwiseWeakEquivalences_twoOutOfThree J A
    have hi : diagramWeakEquivalences J A d.i :=
      (diagramWeakEquivalences J A).of_postcomp d.i d.p hw (by rw [d.fac]; exact hp.2)
    have : HasLiftingProperty d.i p := hp.1 d.i ⟨d.hi, hi⟩
    exact (injectiveCofibrations J A).rlp.of_retract
      (RetractArrow.ofRightLiftingProperty d.fac) d.hp

variable [IsLocallyPresentable.{u} A]

private theorem weakSaturation_isWeakFactorizationSystem
    (K : MorphismProperty (J ⥤ A)) [IsSmall.{u} K] :
    IsWeakFactorizationSystem (weakSaturation.{u} K) (weakSaturation.{u} K).rlp := by
  have hR : (weakSaturation.{u} K).rlp = K.rlp := rlp_weakSaturation K
  have hL := weakSaturation_eq_llp_rlp_of_isLocallyPresentable K
  let := hasFunctorialFactorization_smallObject K
  exact ⟨rfl, hR ▸ hL.symm, hR.symm ▸ inferInstanceAs
    (HasFactorization (weakSaturation.{u} K) K.rlp)⟩

/-- The injective cofibrations and the trivial injective fibrations form a weak
factorization system when the objectwise cofibrations have small generators. -/
theorem injectiveCofibrations_isWeakFactorizationSystem
    (K : MorphismProperty (J ⥤ A)) [IsSmall.{u} K]
    (hK : weakSaturation.{u} K = (cofibrations A).functorCategory J) :
    IsWeakFactorizationSystem (injectiveCofibrations J A)
      (injectiveFibrations J A ⊓ diagramWeakEquivalences J A) := by
  have h : IsWeakFactorizationSystem (injectiveCofibrations J A)
      (injectiveCofibrations J A).rlp := by
    rw [injectiveCofibrations, ← hK]
    exact weakSaturation_isWeakFactorizationSystem J A K
  rw [← injectiveCofibrations_rlp_eq]
  exact h

/-- The trivial injective cofibrations and the injective fibrations form a weak
factorization system when the objectwise trivial cofibrations have small generators. -/
theorem injectiveTrivialCofibrations_isWeakFactorizationSystem
    (L : MorphismProperty (J ⥤ A)) [IsSmall.{u} L]
    (hL : weakSaturation.{u} L = (trivialCofibrations A).functorCategory J) :
    IsWeakFactorizationSystem (injectiveCofibrations J A ⊓ diagramWeakEquivalences J A)
      (injectiveFibrations J A) := by
  unfold injectiveFibrations
  rw [injectiveTrivialCofibrations_eq, ← hL]
  exact weakSaturation_isWeakFactorizationSystem J A L

/-- The injective model structure on the original diagram category when the
objectwise cofibrations and trivial cofibrations are generated by the two small
families. -/
@[instance_reducible]
def injectiveDiagramModelCategoryOfGenerators (K L : MorphismProperty (J ⥤ A))
    [IsSmall.{u} K] [IsSmall.{u} L]
    (hK : weakSaturation.{u} K = (cofibrations A).functorCategory J)
    (hL : weakSaturation.{u} L = (trivialCofibrations A).functorCategory J) :
    ModelCategory (J ⥤ A) := by
  letI : CategoryWithFibrations (J ⥤ A) := ⟨injectiveFibrations J A⟩
  letI : CategoryWithCofibrations (J ⥤ A) := ⟨injectiveCofibrations J A⟩
  letI : CategoryWithWeakEquivalences (J ⥤ A) := ⟨diagramWeakEquivalences J A⟩
  letI : (weakEquivalences (J ⥤ A)).HasTwoOutOfThreeProperty :=
    objectwiseWeakEquivalences_twoOutOfThree J A
  letI : IsWeakFactorizationSystem (cofibrations (J ⥤ A)) (trivialFibrations (J ⥤ A)) :=
    injectiveCofibrations_isWeakFactorizationSystem J A K hK
  letI : IsWeakFactorizationSystem (trivialCofibrations (J ⥤ A)) (fibrations (J ⥤ A)) :=
    injectiveTrivialCofibrations_isWeakFactorizationSystem J A L hL
  exact ModelCategory.mk' _

variable {J A}

/-- The named structure uses exactly the three classes of HTT A.2.8.1. -/
theorem injectiveDiagramModelCategoryOfGenerators_classes (K L : MorphismProperty (J ⥤ A))
    [IsSmall.{u} K] [IsSmall.{u} L]
    (hK : weakSaturation.{u} K = (cofibrations A).functorCategory J)
    (hL : weakSaturation.{u} L = (trivialCofibrations A).functorCategory J) :
    letI := injectiveDiagramModelCategoryOfGenerators J A K L hK hL
    cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
      fibrations (J ⥤ A) = injectiveFibrations J A :=
  ⟨rfl, rfl, rfl⟩

/-- The displayed families exhibit combinatoriality of the installed model structure,
since the diagram category is locally presentable in the same universe. -/
theorem injectiveDiagramModelCategoryOfGenerators_generators (K L : MorphismProperty (J ⥤ A))
    [IsSmall.{u} K] [IsSmall.{u} L]
    (hK : weakSaturation.{u} K = (cofibrations A).functorCategory J)
    (hL : weakSaturation.{u} L = (trivialCofibrations A).functorCategory J) :
    letI := injectiveDiagramModelCategoryOfGenerators J A K L hK hL
    IsLocallyPresentable.{u} (J ⥤ A) ∧
      cofibrations (J ⥤ A) = weakSaturation.{u} K ∧
      trivialCofibrations (J ⥤ A) = weakSaturation.{u} L :=
  ⟨inferInstance, hK.symm, (injectiveTrivialCofibrations_eq J A).trans hL.symm⟩

/-- The two right classes are tested against the corresponding small family
of actual natural transformations. -/
theorem injectiveDiagramModelCategoryOfGenerators_liftingTests (K L : MorphismProperty (J ⥤ A))
    [IsSmall.{u} K] [IsSmall.{u} L]
    (hK : weakSaturation.{u} K = (cofibrations A).functorCategory J)
    (hL : weakSaturation.{u} L = (trivialCofibrations A).functorCategory J) :
    letI := injectiveDiagramModelCategoryOfGenerators J A K L hK hL
    trivialFibrations (J ⥤ A) = K.rlp ∧ fibrations (J ⥤ A) = L.rlp := by
  let := injectiveDiagramModelCategoryOfGenerators J A K L hK hL
  obtain ⟨_, hcof, htcof⟩ := injectiveDiagramModelCategoryOfGenerators_generators K L hK hL
  constructor
  · rw [← cofibrations_rlp, hcof, rlp_weakSaturation]
  · rw [← trivialCofibrations_rlp, htcof, rlp_weakSaturation]

end

end HigherToposTheory
