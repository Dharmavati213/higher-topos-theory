module

public import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
public import HigherToposTheory.Chapter6.UnstraighteningCorrespondences
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter3.MarkedLabelDiagrams
import HigherToposTheory.Chapter3.FullyFaithfulNerve
import HigherToposTheory.Chapter3.PrescribedVertexHomotopies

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

/-! ### Existence of classifying functors with prescribed values -/

private theorem exists_equivalence_inverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ g : B ⟶ A, SimplicialMap.IsCategoricalEquivalence g := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact ⟨g, .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩)⟩

private theorem quasicategory_fiber {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : (pullback p s).Quasicategory := by
  let : InnerFibration p := hp.innerFibration
  exact quasicategory_of_innerFibration (pullback.snd p s)

/-- Equivalent Cartesian fibrations have equivalent fibers. -/
theorem CartesianFibrationsEquivalent.exists_fiber_equivalence {X Y S : SSet.{u}} {p : X ⟶ S}
    {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ f : pullback p s ⟶ pullback q s, SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨f, hf, hfe, hfc⟩ := h
  have key := (cartesianFibrationEquivalence_tfae hp hq f hf hfe).out 1 2
  exact ⟨_, key.1 hfc s⟩

private theorem isCategoricalEquivalence_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (f ≫ g) :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    hf.categoricalEquivalences hg.categoricalEquivalences)

private theorem exists_marked_map {X Y : MarkedSSet.{u}} (hX : X.IsNaturallyMarked)
    (hY : Y.IsNaturallyMarked) (f : X.obj ⟶ Y.obj) : ∃ m : X ⟶ Y, m.hom = f := by
  obtain ⟨A, hA, rfl⟩ := hX
  obtain ⟨B, hB, rfl⟩ := hY
  exact ⟨naturalOverPointMap f, rfl⟩

/-- The vertex of `Cat_∞ᵒᵖ` given by a functor at a vertex, in terms of simplices. -/
private theorem realizationVertex_eq {S : SSet.{u}} (x : S _⦋0⦌) :
    realizationVertex (SSet.yonedaEquiv.symm x) =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x := by
  refine (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
    (SSet.yonedaEquiv.symm x) _).trans (congrArg _ ?_)
  have h := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm x)
  rw [Category.id_comp, Equiv.apply_symm_apply] at h
  exact h.symm

private theorem nerveVertex_homEquiv {S : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (Φ : coherentRealization.obj S ⟶ D) (x : S _⦋0⦌) :
    coherentNerveVertexEquiv D
      ((coherentRealizationAdjunction.homEquiv S D Φ).app (op ⦋0⦌) x) =
      Φ.obj (realizationVertex (SSet.yonedaEquiv.symm x)) := by
  rw [unit_comp_nerve, realizationVertex_eq, ← coherentNerveVertexEquiv_unit,
    ← coherentNerveVertexEquiv_naturality]
  rfl

private theorem of_diagramIso {S : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (e : F ≅ G) :
    CartesianFibrationsEquivalent (unstraighteningProjection (𝟙 _) F)
      (unstraighteningProjection (𝟙 _) G) :=
  let e' := (MarkedSSet.forgetOver S).mapIso
    ((coherentMarkedUnstraighteningFunctor (𝟙 _)).mapIso e)
  .of_iso ((Over.forget _).mapIso e') (Over.w e'.hom)

/-- A Cartesian fibration whose fibers are equivalent to small quasicategories with a property `P`
is classified by a functor to `Cat_∞ᵒᵖ` whose values have the property `P`. -/
theorem exists_ambient_classifier {X S : SSet.{v + 1}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (P : SmallQuasicategory.{v} → Prop)
    (hP : ∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, ∃ C : SmallQuasicategory.{v}, P C ∧
      ∃ f : (SSet.uliftFunctor.{v + 1, v}).obj C.1 ⟶ pullback p s,
        SimplicialMap.IsCategoricalEquivalence f) :
    ∃ χ : S ⟶ ambientOppositeCatInfinity.{v},
      (∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, P (ambientOppositeVertex (s ≫ χ))) ∧
      CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{v}.hom χ) := by
  obtain ⟨R, hR, hpR, -⟩ := exists_common_diagram hp (ι := Empty) Empty.elim (fun i ↦ i.elim)
    (fun i ↦ i.elim)
  let D := labelCategory (ambientSum.{v} R.value)
  have hval := isNaturallyMarked_ambientSum R.value hR
  let E : MarkedSimplicialPresheafDiagram D := labelEvaluation (ambientSum.{v} R.value)
  have hE : ∀ d, (E.value d).IsNaturallyMarked := fun d ↦ hval _
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v + 1} D) _ _
      (labelCategory_kanComplex hval)
  let ΦR : coherentRealization.obj S ⟶ D := diagramLabel smallQuasicategoryMarkedValue.{v} R
  let χR := coherentRealizationAdjunction.homEquiv S D ΦR
  have hRC := isCartesianFibration_unstraightening (𝟙 _) R hR
  choose C hC f hf using hP
  -- The values of `χR` are equivalent to the chosen small quasicategories.
  obtain ⟨χ', hχ', hv⟩ := exists_areHomotopic_of_vertices χR
    (fun x ↦ (coherentNerveVertexEquiv D).symm ((ambientInclusion.{v} R.value).obj
      (op (C (SSet.yonedaEquiv.symm x))))) (by
    intro x
    let s := SSet.yonedaEquiv.symm x
    have hx : χR.app (op ⦋0⦌) x =
        (coherentNerveVertexEquiv D).symm (ΦR.obj (realizationVertex s)) :=
      (Equiv.eq_symm_apply _).2 (nerveVertex_homEquiv ΦR x)
    rw [hx]
    obtain ⟨g, hg⟩ := hpR.exists_fiber_equivalence hp hRC s
    obtain ⟨k, hk⟩ := exists_unstraightening_fiber_equivalence R hR s
    let := quasicategory_fiber hRC s
    obtain ⟨Q, hQ, hQe⟩ := hR (realizationVertex s)
    let : (R.value (realizationVertex s)).obj.Quasicategory := by rw [hQe]; exact hQ
    obtain ⟨l, hl⟩ := exists_equivalence_inverse k hk
    obtain ⟨m, hm⟩ := exists_marked_map (hval (Sum.inl (C s))) (hR (realizationVertex s))
      (f s ≫ g ≫ l)
    refine nonempty_iso_of_labelMap (val := ambientSum.{v} R.value) (hval _) (hval _) m ?_
    rw [hm]
    exact isCategoricalEquivalence_comp (hf s) (isCategoricalEquivalence_comp hg hl))
  obtain ⟨χ, rfl⟩ := exists_nerve_lift (ambientInclusion.{v} R.value)
    (isIso_ambientInclusion_map R.value) χ' fun x ↦ ⟨op (C (SSet.yonedaEquiv.symm x)), by
      rw [hv, Equiv.apply_symm_apply]⟩
  refine ⟨χ, fun s ↦ ?_, ?_⟩
  · have h : (ambientInclusion.{v} R.value).obj
        (coherentNerveVertexEquiv _ (SSet.yonedaEquiv (s ≫ χ))) =
        (ambientInclusion.{v} R.value).obj (op (C s)) := by
      refine (coherentNerveVertexEquiv_naturality _ _).symm.trans ?_
      rw [SSet.yonedaEquiv_comp]
      have h₁ := hv (SSet.yonedaEquiv s)
      rw [Equiv.symm_apply_apply] at h₁
      exact (congrArg (coherentNerveVertexEquiv D) h₁).trans (Equiv.apply_symm_apply _ _)
    have h' := congrArg Opposite.unop (ambientInclusion_obj_injective R.value h)
    change P (Opposite.unop _)
    rw [h']
    exact hC s
  · obtain ⟨Φ, rfl⟩ := (coherentRealizationAdjunction.homEquiv S
      ambientOppositeQuasicategories.{v}).surjective χ
    have hΦ : coherentRealizationAdjunction.homEquiv S _ Φ ≫
        simplicialNerveFunctor.map (ambientInclusion.{v} R.value) =
        coherentRealizationAdjunction.homEquiv S D (Φ ≫ ambientInclusion.{v} R.value) :=
      (coherentRealizationAdjunction.homEquiv_naturality_right _ _).symm
    rw [hΦ] at hχ'
    have hEC : IsCartesianFibration (nerveProjection E) :=
      isCartesianFibration_unstraightening _ E hE
    obtain ⟨e₀, h₀⟩ := nerveProjection_pullback_equivalent E ΦR
    obtain ⟨e₁, h₁⟩ := nerveProjection_pullback_equivalent E (Φ ≫ ambientInclusion.{v} R.value)
    obtain ⟨e₂, h₂⟩ := nerveProjection_pullback_equivalent ambientMarkedEvaluation.{v} Φ
    refine hpR.trans ((of_diagramIso (restrictDiagramLabelIso
      smallQuasicategoryMarkedValue.{v} R).symm).trans ?_)
    refine (CartesianFibrationsEquivalent.of_iso e₀.symm
      (by rw [Iso.symm_hom, Iso.inv_comp_eq, h₀])).trans ?_
    refine (CartesianFibrationsEquivalent.pullback_of_areHomotopic hEC hχ').trans ?_
    refine (CartesianFibrationsEquivalent.of_iso e₁ h₁).trans ?_
    refine (of_diagramIso (restrictAmbientInclusionIso R.value Φ)).trans ?_
    exact .of_iso e₂.symm ((Iso.inv_comp_eq e₂).2 h₂.symm)

end

end HigherToposTheory
