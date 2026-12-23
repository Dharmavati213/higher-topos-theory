module

public import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
public import HigherToposTheory.Chapter6.UnstraighteningCorrespondences
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter3.MarkedLabelDiagrams

/-!
# Uniqueness of the functor classifying a Cartesian fibration

TODO
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section Pullbacks

variable {S : SSet.{u}} {D : SmallSimplicialCategory.{u}}

/-- The projection over the coherent nerve of `D` given by a marked diagram on `D`. -/
abbrev nerveProjection (E : MarkedSimplicialPresheafDiagram D) :
    ((coherentMarkedUnstraighteningFunctor (coherentRealizationAdjunction.counit.app D)).obj
      E).left.obj ⟶ simplicialNerveFunctor.obj D :=
  unstraighteningProjection (coherentRealizationAdjunction.counit.app D) E

/-- The pullback of the projection given by a diagram along a map to the coherent nerve is the
unstraightening of the restricted diagram. -/
theorem nerveProjection_pullback_equivalent (E : MarkedSimplicialPresheafDiagram D)
    (Φ : coherentRealization.obj S ⟶ D) :
    ∃ e : pullback (nerveProjection E) (coherentRealizationAdjunction.homEquiv S D Φ) ≅
        ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj
          ((MarkedSimplicialPresheafDiagram.restrict Φ).obj E)).left.obj,
      e.hom ≫ unstraighteningProjection (𝟙 _)
        ((MarkedSimplicialPresheafDiagram.restrict Φ).obj E) = pullback.snd _ _ := by
  let χ := coherentRealizationAdjunction.homEquiv S D Φ
  let ψ := coherentRealizationAdjunction.counit.app D
  have h : coherentRealization.map χ ≫ ψ = 𝟙 _ ≫ Φ := by
    rw [Category.id_comp]
    exact (coherentRealizationAdjunction.homEquiv_counit _ _ χ).symm.trans
      (Equiv.symm_apply_apply _ _)
  let e := (forgetMarkedPullbackIso χ ((coherentMarkedUnstraighteningFunctor ψ).obj E)).symm ≪≫
    (MarkedSSet.forgetOver S).mapIso
      ((coherentMarkedUnstraighteningPullbackIso χ Φ (𝟙 _) ψ h).app E)
  exact ⟨(Over.forget _).mapIso e, Over.w e.hom⟩

/-- A map to a coherent nerve is the unit followed by the nerve of its transpose. -/
private theorem unit_comp_nerve (Φ : coherentRealization.obj S ⟶ D) :
    coherentRealizationAdjunction.homEquiv S D Φ =
      coherentRealizationAdjunction.unit.app S ≫ simplicialNerveFunctor.map Φ :=
  coherentRealizationAdjunction.homEquiv_unit S D Φ

end Pullbacks

instance quasicategory_ambientOppositeCatInfinity :
    ambientOppositeCatInfinity.{v}.Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{v + 1} ambientOppositeQuasicategories.{v}) _ _
    ambientOppositeQuasicategories_kanComplex

/-- The pullback of the universal Cartesian fibration along a map is a Cartesian fibration. -/
theorem isCartesianFibration_ambientPullback {S : SSet.{v + 1}}
    (χ : S ⟶ ambientOppositeCatInfinity.{v}) :
    IsCartesianFibration (pullback.snd ambientUniversalProjection.{v}.hom χ) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ χ)
    isCartesianFibration_ambientUniversalProjection

/-- Two functors to `Cat_∞ᵒᵖ` are homotopic if the Cartesian fibrations that they classify are
equivalent over the source. -/
theorem areHomotopic_of_pullbacks_equivalent {S : SSet.{v + 1}}
    {χ₀ χ₁ : S ⟶ ambientOppositeCatInfinity.{v}}
    (h : CartesianFibrationsEquivalent (pullback.snd ambientUniversalProjection.{v}.hom χ₀)
      (pullback.snd ambientUniversalProjection.{v}.hom χ₁)) : AreHomotopic χ₀ χ₁ := by
  obtain ⟨Φ₀, rfl⟩ := (coherentRealizationAdjunction.homEquiv S
    ambientOppositeQuasicategories.{v}).surjective χ₀
  obtain ⟨Φ₁, rfl⟩ := (coherentRealizationAdjunction.homEquiv S
    ambientOppositeQuasicategories.{v}).surjective χ₁
  obtain ⟨e₀, h₀⟩ := nerveProjection_pullback_equivalent ambientMarkedEvaluation.{v} Φ₀
  obtain ⟨e₁, h₁⟩ := nerveProjection_pullback_equivalent ambientMarkedEvaluation.{v} Φ₁
  let P : Bool → MarkedSimplicialPresheafDiagram (coherentRealization.obj S) := fun i ↦
    (MarkedSimplicialPresheafDiagram.restrict (cond i Φ₁ Φ₀)).obj ambientMarkedEvaluation.{v}
  obtain ⟨R, hR, -, a⟩ := exists_common_diagram (isCartesianFibration_ambientPullback _) P
    (fun i b ↦ ⟨_, (quasicategory_ulift_iff _).2
      ((cond i Φ₁ Φ₀).obj b).unop.2, rfl⟩) (by
    rintro (_ | _)
    · exact .of_iso e₀ h₀
    · exact h.trans (.of_iso e₁ h₁))
  obtain ⟨a₀, ha₀⟩ := a false
  obtain ⟨a₁, ha₁⟩ := a true
  rw [unit_comp_nerve, unit_comp_nerve]
  exact (areHomotopic_nerve_of_common_diagram Φ₀ Φ₁ R hR a₀ a₁ ha₀ ha₁).comp_left _

/-- Two functors to `Cat_∞ᵒᵖ` are homotopic if and only if they classify equivalent Cartesian
fibrations. -/
theorem areHomotopic_iff_pullbacks_equivalent {S : SSet.{v + 1}}
    (χ₀ χ₁ : S ⟶ ambientOppositeCatInfinity.{v}) :
    AreHomotopic χ₀ χ₁ ↔
      CartesianFibrationsEquivalent (pullback.snd ambientUniversalProjection.{v}.hom χ₀)
        (pullback.snd ambientUniversalProjection.{v}.hom χ₁) :=
  ⟨.pullback_of_areHomotopic isCartesianFibration_ambientUniversalProjection,
    areHomotopic_of_pullbacks_equivalent⟩

end

end HigherToposTheory
