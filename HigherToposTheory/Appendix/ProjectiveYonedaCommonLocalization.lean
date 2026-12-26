module

public import HigherToposTheory.Appendix.ProjectiveYonedaDerivedTransition
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
public import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization
import HigherToposTheory.Chapter1.BousfieldLocalizationDerived
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Common localization for native weighted realizations

Two weighted Quillen adjunctions on the canonical projective source induce a common left
Bousfield localization when their derived left functors agree under a target equivalence
and the first derived right functor is fully faithful.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedPresheafWeightedRealization
open scoped MonoidalCategory Simplicial SimplicialSelfEnrichment

noncomputable section

namespace HigherToposTheory.ProjectiveYoneda

universe u

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

set_option hygiene false in
local notation "Index" => realizationSingularCategory
set_option hygiene false in
local notation "Pr" => EnrichedPresheaf SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment SSet.{u}

variable (K : SSet.{u})
variable {M N : Type (u + 1)}
  [Category.{u} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [Category.{u} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (Index K)) N]
  [HasColimitsOfShape (Discrete (Index K × Index K)) N] [HasCoequalizers N]

local instance : ModelCategory (EnrichedPresheaf SSet.{u} (realizationSingularCategory K)) :=
  (strictPresheafModel (realizationSingularCategory K)).model
local instance : ModelCategory (ForgetEnrichment SSet.{u}
    (EnrichedPresheaf SSet.{u} (realizationSingularCategory K))) :=
  transportModelToForgetEnrichment (Pr (Index K))
local instance : ModelCategory (ForgetEnrichment SSet.{u} M) := transportModelToForgetEnrichment M
local instance : ModelCategory (ForgetEnrichment SSet.{u} N) := transportModelToForgetEnrichment N

/-- The ordinary adjunction of the actual weighted enriched pair in the native model categories. -/
def realizationAdjunctionOnForgetEnrichment {D : Type (u + 1)} [Category.{u} D]
    [EnrichedOrdinaryCategory SSet.{u} D]
    [HasColimitsOfShape (Discrete (Index K)) D]
    [HasColimitsOfShape (Discrete (Index K × Index K)) D] [HasCoequalizers D]
    (T : EnrichedTensors SSet.{u} D) (S : EnrichedCotensors SSet.{u} D)
    (g : EnrichedFunctor SSet.{u} (Index K) D) :
    (realizationEnriched T g S).forget ⊣ (coefficientEnriched g).forget := by
  exact realizationForgetAdjunction K T S g

/-- The Quillen structure on the ordinary adjunction of the actual weighted enriched pair. -/
theorem realizationQuillenOnForgetEnrichment {D : Type (u + 1)} [Category.{u} D]
    [EnrichedOrdinaryCategory SSet.{u} D] [ModelCategory D]
    [HasColimitsOfShape (Discrete (Index K)) D]
    [HasColimitsOfShape (Discrete (Index K × Index K)) D] [HasCoequalizers D]
    (T : EnrichedTensors SSet.{u} D) (S : EnrichedCotensors SSet.{u} D)
    (g : EnrichedFunctor SSet.{u} (Index K) D) (hD : IsSimplicialModelCategory.{u} D)
    (hg : ∀ x, IsCofibrant (g.obj x)) :
    IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K T S g) := by
  exact realizationForgetQuillen K T S g hD hg

variable (TM : EnrichedTensors SSet.{u} M) (SM : EnrichedCotensors SSet.{u} M)
  (gM : EnrichedFunctor SSet.{u} (Index K) M) (hM : IsSimplicialModelCategory.{u} M)
  (hgM : ∀ x, IsCofibrant (gM.obj x))
  (TN : EnrichedTensors SSet.{u} N) (SN : EnrichedCotensors SSet.{u} N)
  (gN : EnrichedFunctor SSet.{u} (Index K) N) (hN : IsSimplicialModelCategory.{u} N)
  (hgN : ∀ x, IsCofibrant (gN.obj x))

local notation "qM" => realizationQuillenOnForgetEnrichment K TM SM gM hM hgM
local notation "qN" => realizationQuillenOnForgetEnrichment K TN SN gN hN hgN
local notation "W[" C "]" => weakEquivalences (U C)

/-- A comparison of the actual total derived left functors identifies the maps they invert. -/
theorem realizationDerivedInverted_eq
    (E : (W[M]).Localization ≌ (W[N]).Localization)
    (comparison : (qM).leftDerived ⋙ E.functor ≅ (qN).leftDerived) :
    (qM).leftDerivedInverted = (qN).leftDerivedInverted := by
  ext X Y f
  let k := (W[Pr (Index K)]).Q.map f
  change IsIso ((qM).leftDerived.map k) ↔ IsIso ((qN).leftDerived.map k)
  have naturality := comparison.hom.naturality k
  change E.functor.map ((qM).leftDerived.map k) ≫ comparison.hom.app _ =
    comparison.hom.app _ ≫ (qN).leftDerived.map k at naturality
  calc
    IsIso ((qM).leftDerived.map k) ↔ IsIso (E.functor.map ((qM).leftDerived.map k)) :=
      ⟨fun _ ↦ E.functor.map_isIso _, fun _ ↦ isIso_of_reflects_iso _ E.functor⟩
    _ ↔ IsIso (E.functor.map ((qM).leftDerived.map k) ≫ comparison.hom.app _) :=
      (isIso_comp_right_iff _ _).symm
    _ ↔ IsIso (comparison.hom.app _ ≫ (qN).leftDerived.map k) :=
      Iff.of_eq (congrArg IsIso naturality)
    _ ↔ _ := isIso_comp_left_iff _ _

-- A second right-derived full faithfulness premise follows from the same comparison.
private theorem secondRightDerivedFullyFaithful
    (E : (W[M]).Localization ≌ (W[N]).Localization)
    (comparison : (qM).leftDerived ⋙ E.functor ≅ (qN).leftDerived)
    (hFull : (qM).rightDerived.Full) (hFaithful : (qM).rightDerived.Faithful) :
    (qN).rightDerived.Full ∧ (qN).rightDerived.Faithful := by
  let adj := ((qM).derivedAdjunction.comp E.toAdjunction).ofNatIsoLeft comparison
  let iso := adj.rightAdjointUniq (qN).derivedAdjunction
  exact ⟨Functor.Full.of_iso iso, Functor.Faithful.of_iso iso⟩

omit [ModelCategory M] in
private theorem nativeMate
    (T : EnrichedTensors SSet.{u} M) (S : EnrichedCotensors SSet.{u} M)
    (g : EnrichedFunctor SSet.{u} (Index K) M) (X : U (Pr (Index K))) (Z : U M) :
    IsIso (enrichedAdjunctionHom (realizationAdjunctionOnForgetEnrichment K T S g) X Z) := by
  let P := Pr (Index K)
  let F := realizationEnriched T g S
  let G := coefficientEnriched g
  let E := forgetEnrichmentEquiv P
  let H := forgetEnrichmentEquiv M
  let a := realizationForgetAdjunction K T S g
  let q := realizationAdjunction T g
  let p := E.functor.obj X
  let z := H.functor.obj Z
  let η := q.unit.app p
  have unitEq : E.functor.map (a.unit.app X) = η := by
    change E.functor.map (a.unit.app X) = q.unit.app p
    rw [← Adjunction.homEquiv_id, ← Adjunction.homEquiv_id]
    simp only [a, realizationForgetAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      Equiv.trans_apply]
    change E.functor.map (E.fullyFaithfulFunctor.homEquiv.symm
      (q.homEquiv p (H.functor.obj (F.forget.obj X)) (H.functor.map (𝟙 (F.forget.obj X))))) = _
    refine (E.fullyFaithfulFunctor.map_preimage _).trans ?_
    exact congrArg (q.homEquiv p _) (H.functor.map_id _)
  have unitGrade : eId SSet.{u} (realization T g p) ≫
      (enrichedHomIso T g S p (realization T g p)).hom = eHomEquiv SSet.{u} η := by
    rw [← eHomEquiv_id, eHomEquiv_homEquiv]
    rfl
  have unitInv : eHomEquiv SSet.{u} η ≫
      (enrichedHomIso T g S p (realization T g p)).inv = eId SSet.{u} (realization T g p) := by
    rw [← unitGrade, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let i := enrichedHomIso T g S p z
  have mateInv : (G.map (realization T g p) z ≫ eHomWhiskerRight SSet.{u} η (G.obj z)) ≫ i.inv =
      𝟙 _ := by
    have h := enrichedHomIso_inv_naturality_target T g S p (realization T g p) z
    let uη := eHomEquiv SSet.{u} η
    let V := (realization T g p ⟶[SSet.{u}] z)
    have eq := congrArg (fun m ↦ (λ_ V).inv ≫ (uη ▷ V) ≫ m) h
    erw [← comp_whiskerRight_assoc, show uη ≫ _ = _ from unitInv, e_id_comp,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc] at eq
    exact eq.symm
  have mate : G.map (realization T g p) z ≫ eHomWhiskerRight SSet.{u} η (G.obj z) = i.hom :=
    (cancel_mono i.inv).1 (mateInv.trans i.hom_inv_id.symm)
  have nativeUnit : eHomEquiv (C := U P) SSet.{u} (a.unit.app X) = eHomEquiv SSet.{u} η := by
    rw [← unitEq]
    exact ((eHomEquiv (C := P) SSet.{u}).apply_symm_apply _).symm
  change IsIso (G.map (realization T g p) z ≫ eHomWhiskerRight SSet.{u}
    (a.unit.app X) (ForgetEnrichment.of SSet.{u} (G.obj z)))
  have whisker : eHomWhiskerRight SSet.{u} (a.unit.app X)
      (ForgetEnrichment.of SSet.{u} (G.obj z)) = eHomWhiskerRight SSet.{u} η (G.obj z) := by
    simp only [eHomWhiskerRight]
    rw [nativeUnit]
    rfl
  rw [whisker, mate]
  infer_instance

private def leftDerivedThroughLocalization {C D : Type*} [Category C] [Category D]
    [original : ModelCategory C] [target : ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}
    {adj : F ⊣ G} (q : IsQuillenAdjunction adj) (loc : LeftBousfieldLocalization C)
    (j : @IsQuillenAdjunction C D _ _ loc.model target F G adj) :
    loc.leftDerivedIdentity ⋙ @IsQuillenAdjunction.leftDerived C D _ _ loc.model target F G adj j ≅
      q.leftDerived := by
  let J := @IsQuillenAdjunction.leftDerived C D _ _ loc.model target F G adj j
  let c := @IsQuillenAdjunction.leftComparison C D _ _ loc.model target F G adj j
  let α := (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight loc.leftDerivedIdentityIso.hom J ≫ c
  let : (loc.leftDerivedIdentity ⋙ J).IsLeftDerivedFunctor α (weakEquivalences C) :=
    q.derivesLeft.isLeftDerivedFunctor_of_isIso α fun X ↦ by
      let x : C := X.obj
      have hcof : modelCofibrations original (initial.to x) := X.property.mem
      have hcof' : modelCofibrations loc.model (initial.to x) := by
        rw [loc.cofibrations_eq]
        exact hcof
      have hX : @IsCofibrant C _ loc.model.categoryWithCofibrations _ x := by
        let : ModelCategory C := loc.model
        exact (isCofibrant_iff _).2 ⟨hcof'⟩
      have : IsIso (c.app x) :=
        @IsQuillenAdjunction.isIso_leftComparison C D _ _ loc.model target F G adj j x hX
      change IsIso (𝟙 _ ≫ J.map (loc.leftDerivedIdentityIso.hom.app x) ≫ c.app x)
      infer_instance
  exact Functor.leftDerivedUnique _ _ α q.leftComparison (weakEquivalences C)

/-- A single left Bousfield localization makes both weighted adjunctions Quillen equivalences. -/
theorem exists_commonWeightedLocalization
    (hCombM : IsCombinatorialModelCategory.{u} M)
    (E : (W[M]).Localization ≌ (W[N]).Localization)
    (comparison : (qM).leftDerived ⋙ E.functor ≅ (qN).leftDerived)
    (hFull : (qM).rightDerived.Full) (hFaithful : (qM).rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (U (Pr (Index K))),
      modelWeakEquivalences loc.model = (qM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model = (qN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (Index K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ E.functor ≅ jN.leftDerived)) := by
  let P := Pr (Index K)
  let original : ModelCategory (U P) := inferInstance
  let first := qM
  let second := qN
  have hP := strictPresheafModel_isCombinatorial_leftProper_simplicial (Index K)
  have hL : IsLeftProper (U P) := isLeftProper_forgetEnrichment P hP.2.1
  have hCombP : IsCombinatorialModelCategory.{u} (U P) :=
    isCombinatorialModelCategory_forgetEnrichment P hP.1
  have hCombMU : IsCombinatorialModelCategory.{u} (U M) :=
    isCombinatorialModelCategory_forgetEnrichment M hCombM
  have : IsLocallyPresentable.{u} (U P) := hCombP.isLocallyPresentable
  have : IsLocallyPresentable.{u} (U M) := hCombMU.isLocallyPresentable
  obtain ⟨TP, hTP⟩ := forgetIsSimplicialModel (E := P) hP.2.2
  obtain ⟨TU, hTU⟩ := forgetIsSimplicialModel hM
  obtain ⟨I, -, _, _, hI, -, -, -⟩ := hCombP.exists_generators
  obtain ⟨I', J', _, _, hI', hJ', -, -⟩ := hCombMU.exists_generators
  obtain ⟨model, hcof, hw, -, ⟨I₀, hI₀s, hI₀⟩, ⟨J₀, hJ₀s, hJ₀⟩, hT, hLM, jM, hEqM⟩ :=
    exists_quillenAdjunctionLocalization.{u} TP TU hTP hTU hL I hI I' J' hI' hJ' (qM)
      (nativeMate K TM SM gM)
  let : ModelCategory (U P) := original
  have hwM : modelWeakEquivalences model = first.leftDerivedInverted := by
    ext X Y f
    exact hw f
  have hwN : modelWeakEquivalences model = second.leftDerivedInverted :=
    hwM.trans (realizationDerivedInverted_eq K TM SM gM hM hgM TN SN gN hN hgN E comparison)
  let loc : LeftBousfieldLocalization (U P) :=
    ⟨model, by ext X Y f; exact hcof f,
      hwM ▸ first.weakEquivalences_le_leftDerivedInverted⟩
  let jN := second.of_le_leftDerivedInverted loc hL hwN.le
  obtain ⟨_, _⟩ := secondRightDerivedFullyFaithful K TM SM gM hM hgM TN SN gN hN hgN E
    comparison hFull hFaithful
  have hEqN := second.isEquivalence_leftDerived_of_eq_leftDerivedInverted loc hwN jN
  have hCombLoc : @IsCombinatorialModelCategory.{u} (U P) _ model :=
    @IsCombinatorialModelCategory.mk (U P) _ model hCombP.isLocallyPresentable
      ⟨I₀, hI₀s, hI₀⟩ ⟨J₀, hJ₀s, hJ₀⟩
  let a := leftDerivedThroughLocalization first loc jM
  let b := leftDerivedThroughLocalization second loc jN
  let JM := @IsQuillenAdjunction.leftDerived (U P) (U M) _ _ loc.model _ _ _ _ jM
  let compare := (Functor.associator loc.leftDerivedIdentity JM E.functor).symm ≪≫
    Functor.isoWhiskerRight a E.functor ≪≫ comparison ≪≫ b.symm
  let ff := Localization.fullyFaithfulWhiskeringLeft loc.leftDerivedIdentity
    ((modelWeakEquivalences loc.model).map (weakEquivalences (U P)).Q) (W[N]).Localization
  exact ⟨loc, hwM, hwN, hCombLoc, ⟨TP, hT⟩, hLM, jM, jN, hEqM ⟨hFull, hFaithful⟩, hEqN,
    ⟨ff.preimageIso compare⟩⟩

end HigherToposTheory.ProjectiveYoneda
