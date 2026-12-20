module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HFinalInvariance
public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter4.HFinalVertexSubcategory
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter4.InitialObjectDuality
public import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-!
# Localization functors and reflective subcategories

[HTT §5.2.7, April 9, 2017, printed pp. 365–368](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383):

- **Definition 5.2.7.2** (`IsLocalizationFunctor`): a functor `f : C ⟶ D` between ∞-categories is
  a localization if it admits a fully faithful right adjoint `g : D ⟶ C`.
- **Definition 5.2.7.6** (`IsLocalizationMorphism`): for a full subcategory `C₀ ⊆ C`, an edge
  `f : c → d` in `C` exhibits `d` as a `C₀`-localization of `c` when `d ∈ C₀` and precomposition
  with `f` induces an isomorphism `Map_{C₀}(d, e) → Map_C(c, e)` in `H` for every `e ∈ C₀`.
- **Remark 5.2.7.7** (`isLocalizationMorphism_iff_isHInitial`,
  `fullSubcategory_localizationMorphisms_eq_bot_or_contractibleKan`): a morphism `f : c → d`
  exhibits `d` as a `C₀`-localization of `c` if and only if it is an initial object of
  `(C₀)_{c/} = C_{c/} ×_C C₀`; in particular, `C₀`-localizations of `c` span a contractible Kan
  complex when nonempty.
- **Proposition 5.2.7.8** and **Remark 5.2.7.9** (`IsReflectiveSubcategory`,
  `isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism`): a full subcategory `C₀ ⊆ C`
  admits a left adjoint (is reflective) if and only if every object of `C` admits a
  `C₀`-localization.
- **Example 5.2.7.10** (`isReflectiveSubcategory_hFinal_of_exists_isHFinal`): if `C` admits a final
  object, the full subcategory spanned by the final objects is reflective.
- **Corollary 5.2.7.11** (`IsCocartesianFibration.isReflectiveSubcategory_preimage`,
  `IsCocartesianFibration.exists_leftAdjoint_pullback_fullSubcategory`): pulling back a reflective
  full subcategory along a coCartesian fibration of ∞-categories yields a reflective full
  subcategory.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (IsInitial IsFinal opEdgeMap stdSimplex_opIso_inv_naturality simplicialJoinAssociator
    simplicialJoinAssociator_naturality)
open LeanFormalizations.Quasicategories.RightMappingComparison
  (realizedHom realizedHomMap realizedHomMap_comp vertex vertex_map homMap)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L_H" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Section 1: Localization functors (HTT Definition 5.2.7.2) -/

/-- **HTT Definition 5.2.7.2**
([April 9, 2017, printed p. 365](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383)).
A functor `f : C ⟶ D` between ∞-categories is a localization if it admits a fully faithful
right adjoint `g : D ⟶ C`. -/
@[expose]
def IsLocalizationFunctor {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g

/-- A left adjoint to the inclusion of a full subcategory of a quasicategory is a localization
functor. -/
theorem isLocalizationFunctor_of_leftAdjoint_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) :
    IsLocalizationFunctor L :=
  ⟨(fullSubcategory C P).ι, hAdj, isFullyFaithful_fullSubcategory_ι P⟩

/-! ### Section 2: `C₀`-localizations (HTT Definition 5.2.7.6) -/

/-- Given a full subcategory `C₀ = fullSubcategory C P` and an edge `f : Δ[1] ⟶ C` whose target
`d = f(1)` lies in `C₀`, the map `Map_{C₀}(d, e) ⟶ Map_C(c, e)` in `H` induced by the inclusion
`C₀ ↪ C` followed by precomposition with `f`. -/
def localizationPrecompose {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1))))
    (e : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    (vtx (fullSubcategory C P : SSet.{u})
        ⟨f.app (op ⦋0⦌) (iv 1), (mem_fullSubcategory_obj_zero P _).2 hd⟩ ⟶[H]
      vtx (fullSubcategory C P : SSet.{u}) e) ⟶
    (vtx C (f.app (op ⦋0⦌) (iv 0)) ⟶[H] vtx C e.val) :=
  (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (fullSubcategory C P).ι
      (x := ⟨f.app (op ⦋0⦌) (iv 1), (mem_fullSubcategory_obj_zero P _).2 hd⟩)
      (y := e) rfl rfl) ≫
    eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of H (vtx C e.val))

/-- **HTT Definition 5.2.7.6**
([April 9, 2017, printed p. 367](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=385)).
Let `C` be an ∞-category and `C₀ = fullSubcategory C P` a full subcategory. An edge
`f : Δ[1] ⟶ C` (from `c = f(0)` to `d = f(1)`) exhibits `d` as a `C₀`-localization of `c` if
`d ∈ C₀` and composition with `f` induces an isomorphism `Map_{C₀}(d, e) ⟶ Map_C(c, e)` in `H`
for every `e ∈ C₀`. -/
@[expose]
def IsLocalizationMorphism {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1))),
    ∀ e : (fullSubcategory C P : SSet.{u}) _⦋0⦌,
      IsIso (localizationPrecompose P f hd e)

/-- Because `fullSubcategory C P ↪ C` is fully faithful, `IsLocalizationMorphism P f` holds if
and only if `f(1) ∈ P` and precomposition by `f` in `hC` induces an isomorphism
`Map_C(f(1), e) ⟶ Map_C(f(0), e)` in `H` for every vertex `e ∈ P`. -/
theorem isLocalizationMorphism_iff {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalizationMorphism P f ↔
      P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1))) ∧
        ∀ e : C _⦋0⦌, P (SSet.HomotopyCategory.mk e) →
          IsIso (eHomWhiskerRight H
            (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
            (ForgetEnrichment.of H (vtx C e))) := by
  have hff := (SimplicialMap.isFullyFaithful_iff (L_H) (fullSubcategory C P).ι).1
    (isFullyFaithful_fullSubcategory_ι P)
  constructor
  · rintro ⟨hd, hpre⟩
    refine ⟨hd, fun e he ↦ ?_⟩
    let e₀ : (fullSubcategory C P : SSet.{u}) _⦋0⦌ :=
      ⟨e, (mem_fullSubcategory_obj_zero P e).2 he⟩
    have h1 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fullSubcategory C P).ι
        (x := ⟨f.app (op ⦋0⦌) (iv 1), (mem_fullSubcategory_obj_zero P _).2 hd⟩)
        (y := e₀) rfl rfl) ≫
      eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of H (vtx C e))) := hpre e₀
    have h2 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fullSubcategory C P).ι
        (x := ⟨f.app (op ⦋0⦌) (iv 1), (mem_fullSubcategory_obj_zero P _).2 hd⟩)
        (y := e₀) rfl rfl)) := hff _ _
    exact IsIso.of_isIso_comp_left
      ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fullSubcategory C P).ι
        (x := ⟨f.app (op ⦋0⦌) (iv 1), (mem_fullSubcategory_obj_zero P _).2 hd⟩)
        (y := e₀) rfl rfl)) _
  · rintro ⟨hd, hpre⟩
    refine ⟨hd, fun e ↦ ?_⟩
    have h1 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fullSubcategory C P).ι
        (x := ⟨f.app (op ⦋0⦌) (iv 1), (mem_fullSubcategory_obj_zero P _).2 hd⟩)
        (y := e) rfl rfl)) := hff _ _
    have h2 : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of H (vtx C e.val))) :=
      hpre e.val ((mem_fullSubcategory_obj_zero P e.val).1 e.property)
    unfold localizationPrecompose
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-! ### Section 3: The localization correspondence `D ⊆ C × Δ[1]` -/

private abbrev deltaOneZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (iv 0)
private abbrev deltaOneOne : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (iv 1)

/-- Object property on `C × Δ[1]` selecting `(x, i)` with `x ∈ P` whenever `i = 1`. -/
@[expose]
def localizationSubcomplexProp (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory) :
    ObjectProperty (C ⊗ (Δ[1] : SSet.{u})).HomotopyCategory :=
  fun z ↦
    let v := SSet.HomotopyCategory.objEquiv z
    stdSimplex.obj₀Equiv v.2 = 1 → P (SSet.HomotopyCategory.mk v.1)

/-- The full subcategory `D ⊆ C × Δ[1]` spanned by objects `(c, i)` with `c ∈ C₀` when `i = 1`,
as in the proof of HTT Proposition 5.2.7.8. -/
abbrev localizationCorrespondenceSubcomplex (C : SSet.{u})
    (P : ObjectProperty C.HomotopyCategory) : (C ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
  fullSubcategory (C ⊗ (Δ[1] : SSet.{u})) (localizationSubcomplexProp C P)

/-- Total simplicial set of the localization correspondence `D ⊆ C × Δ[1]`. -/
abbrev localizationCorrespondenceTotal (C : SSet.{u})
    (P : ObjectProperty C.HomotopyCategory) : SSet.{u} :=
  (localizationCorrespondenceSubcomplex C P : SSet.{u})

/-- Projection `p : D ⟶ Δ[1]` of the localization correspondence. -/
def localizationCorrespondenceProj (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory) :
    localizationCorrespondenceTotal C P ⟶ Δ[1] :=
  (localizationCorrespondenceSubcomplex C P).ι ≫ snd C Δ[1]

private theorem innerFibration_snd_deltaOne (C : SSet.{u}) [C.Quasicategory] :
    InnerFibration (snd C (Δ[1] : SSet.{u})) := by
  have h0 : InnerFibration (stdSimplex.isTerminalObj₀.from C) :=
    (MarkedSSet.isCartesianFibration_toPoint C).innerFibration
  have pb : IsPullback (fst C (Δ[1] : SSet.{u})) (snd C (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from C) (stdSimplex.isTerminalObj₀.from Δ[1]) :=
    { w := stdSimplex.isTerminalObj₀.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift s.fst s.snd)
        (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
        (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
        (fun s m hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · rw [hm₁, CartesianMonoidalCategory.lift_fst]
          · rw [hm₂, CartesianMonoidalCategory.lift_snd])⟩ }
  rw [innerFibration_iff] at h0 ⊢
  exact innerFibrations.of_isPullback pb h0

private theorem innerFibration_localizationCorrespondenceProj {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) :
    InnerFibration (localizationCorrespondenceProj C P) := by
  have h1 := (innerFibration_iff _).1
    (innerFibration_fullSubcategory_ι (localizationSubcomplexProp C P))
  have h2 := (innerFibration_iff _).1 (innerFibration_snd_deltaOne C)
  exact (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ h1 h2)

/-- Lifting an edge `f : Δ[1] ⟶ C` with target in `P` to an edge `(f, 𝟙 Δ[1]) : Δ[1] ⟶ D`
over `𝟙 Δ[1]`. -/
def liftLocalizationEdge {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    (Δ[1] : SSet.{u}) ⟶ localizationCorrespondenceTotal C P :=
  Subcomplex.lift (lift f (𝟙 (Δ[1] : SSet.{u}))) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change stdSimplex.obj₀Equiv x = 1 → P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x))
    intro hx
    have hx' : x = iv 1 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact hx
    subst hx'
    exact hd)

@[reassoc (attr := simp)]
theorem liftLocalizationEdge_ι {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    liftLocalizationEdge P f hd ≫ (localizationCorrespondenceSubcomplex C P).ι =
      lift f (𝟙 (Δ[1] : SSet.{u})) :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem liftLocalizationEdge_proj {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    liftLocalizationEdge P f hd ≫ localizationCorrespondenceProj C P = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [localizationCorrespondenceProj, liftLocalizationEdge_ι_assoc,
    CartesianMonoidalCategory.lift_snd]

/-- The strict `0`-fiber of `localizationCorrespondenceProj C P` is isomorphic to `C`. -/
def localizationCorrespondenceFiberZeroIso (C : SSet.{u})
    (P : ObjectProperty C.HomotopyCategory) :
    C ≅ correspondenceFiber (localizationCorrespondenceProj C P) 0 := by
  let toD : C ⟶ localizationCorrespondenceTotal C P :=
    Subcomplex.lift (lift (𝟙 C) (SSet.const (iv 0))) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change stdSimplex.obj₀Equiv (iv 0) = 1 → _
      intro h
      rw [Equiv.apply_symm_apply] at h
      exact absurd h (by decide))
  let hom : C ⟶ correspondenceFiber (localizationCorrespondenceProj C P) 0 :=
    pullback.lift toD (stdSimplex.isTerminalObj₀.from C) (by
      rw [localizationCorrespondenceProj, Subcomplex.lift_ι_assoc,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const])
  let inv : correspondenceFiber (localizationCorrespondenceProj C P) 0 ⟶ C :=
    pullback.fst _ _ ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]
  refine ⟨hom, inv, ?_, ?_⟩
  · dsimp only [hom, inv]
    rw [pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst]
  · apply pullback.hom_ext
    · apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [hom, inv, toD]
        simp only [Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc,
          CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
      · dsimp only [hom, inv, toD]
        simp only [Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc,
          CartesianMonoidalCategory.lift_snd, SSet.comp_const, Category.id_comp]
        have hcond := pullback.condition (f := localizationCorrespondenceProj C P) (g := deltaOneZero)
        change SSet.const (iv 0) =
          pullback.fst (localizationCorrespondenceProj C P) deltaOneZero ≫
            localizationCorrespondenceProj C P
        rw [hcond, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict `1`-fiber of `localizationCorrespondenceProj C P` is isomorphic to
`fullSubcategory C P`. -/
def localizationCorrespondenceFiberOneIso (C : SSet.{u})
    (P : ObjectProperty C.HomotopyCategory) :
    (fullSubcategory C P : SSet.{u}) ≅
      correspondenceFiber (localizationCorrespondenceProj C P) 1 := by
  let toD : (fullSubcategory C P : SSet.{u}) ⟶ localizationCorrespondenceTotal C P :=
    Subcomplex.lift (lift (fullSubcategory C P).ι (SSet.const (iv 1))) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change stdSimplex.obj₀Equiv (iv 1) = 1 → P (SSet.HomotopyCategory.mk x.val)
      intro _
      exact (mem_fullSubcategory_obj_zero P x.val).1 x.property)
  let hom : (fullSubcategory C P : SSet.{u}) ⟶
      correspondenceFiber (localizationCorrespondenceProj C P) 1 :=
    pullback.lift toD (stdSimplex.isTerminalObj₀.from _) (by
      rw [localizationCorrespondenceProj, Subcomplex.lift_ι_assoc,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const])
  let inv : correspondenceFiber (localizationCorrespondenceProj C P) 1 ⟶
      (fullSubcategory C P : SSet.{u}) :=
    Subcomplex.lift (pullback.fst _ _ ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1])
      (by
        apply range_le_fullSubcategory_of_vertices
        intro x
        have hmem := (mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P) _).1
          ((pullback.fst (localizationCorrespondenceProj C P) deltaOneOne).app (op ⦋0⦌) x).property
        apply hmem
        have hcond := ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (pullback.condition (f := localizationCorrespondenceProj C P) (g := deltaOneOne))
            (op ⦋0⦌)) x
        change (((pullback.fst (localizationCorrespondenceProj C P) deltaOneOne).app (op ⦋0⦌) x).val).2 =
          iv 1 at hcond
        change stdSimplex.obj₀Equiv
            (((pullback.fst (localizationCorrespondenceProj C P) deltaOneOne).app (op ⦋0⦌) x).val).2 = 1
        rw [hcond, Equiv.apply_symm_apply])
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (cancel_mono (fullSubcategory C P).ι).1
    dsimp only [hom, inv, toD]
    simp only [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · apply pullback.hom_ext
    · apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [hom, inv, toD]
        simp only [Category.assoc, pullback.lift_fst_assoc,
          CartesianMonoidalCategory.lift_fst, Subcomplex.lift_ι, Category.id_comp]
      · dsimp only [hom, inv, toD]
        simp only [Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc,
          CartesianMonoidalCategory.lift_snd, SSet.comp_const, Category.id_comp]
        have hcond := pullback.condition (f := localizationCorrespondenceProj C P) (g := deltaOneOne)
        change SSet.const (iv 1) =
          pullback.fst (localizationCorrespondenceProj C P) deltaOneOne ≫
            localizationCorrespondenceProj C P
        rw [hcond, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The interval correspondence `D ⊆ C × Δ[1]` associated to the inclusion
`fullSubcategory C P ↪ C`. -/
def localizationCorrespondence (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory) :
    IntervalCorrespondence C (fullSubcategory C P : SSet.{u}) where
  total := localizationCorrespondenceTotal C P
  projection := localizationCorrespondenceProj C P
  source := (localizationCorrespondenceFiberZeroIso C P).hom
  target := (localizationCorrespondenceFiberOneIso C P).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-- Any edge in `D ⊆ C × Δ[1]` that is constant in the `C`-coordinate is Cartesian for
`p : D ⟶ Δ[1]`. -/
private theorem isCartesianEdge_localizationCorrespondence_of_const_fst
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ localizationCorrespondenceTotal C P)
    (y : C _⦋0⦌)
    (hy : e ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1] = SSet.const y) :
    IsCartesianEdge (localizationCorrespondenceProj C P) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d c sq hlast
  have hCartC : IsCartesianEdge (stdSimplex.isTerminalObj₀.from C)
      (SSet.const y : (Δ[1] : SSet.{u}) ⟶ C) :=
    (MarkedSSet.isCartesianFibration_toPoint C).isCartesianEdge_const y
  have sqC : CommSq (d ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1])
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (stdSimplex.isTerminalObj₀.from C)
      (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hlastC : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (d ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]) = SSet.const y := by
    rw [← Category.assoc, hlast, hy]
  obtain ⟨⟨lC⟩⟩ := (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hCartC n sqC hlastC
  let lProd : (Δ[0 + n + 2] : SSet.{u}) ⟶ C ⊗ Δ[1] := lift lC.l c
  have hRange : Subcomplex.range lProd ≤ localizationCorrespondenceSubcomplex C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let v' : (horn (0 + n + 2) (Fin.last (0 + n + 2)) : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv : lProd.app (op ⦋0⦌) v =
        (d ≫ (localizationCorrespondenceSubcomplex C P).ι).app (op ⦋0⦌) v' := by
      have hcomm : (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ lProd =
          d ≫ (localizationCorrespondenceSubcomplex C P).ι := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, lC.fac_left, Category.assoc]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← sq.w, Category.assoc,
            localizationCorrespondenceProj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) v'
    rw [← mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P), hv]
    exact (d.app (op ⦋0⦌) v').property
  let l : (Δ[0 + n + 2] : SSet.{u}) ⟶ localizationCorrespondenceTotal C P :=
    Subcomplex.lift lProd hRange
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, lC.fac_left, Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← sq.w, Category.assoc,
        localizationCorrespondenceProj]
  · rw [localizationCorrespondenceProj, ← Category.assoc, Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_snd]

/-- The localization correspondence projection `p : D ⟶ Δ[1]` is a Cartesian fibration. -/
theorem isCartesianFibration_localizationCorrespondenceProj {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) :
    IsCartesianFibration (localizationCorrespondenceProj C P) := by
  refine ⟨innerFibration_localizationCorrespondenceProj P, fun g y hy ↦ ?_⟩
  let y₀ : C _⦋0⦌ :=
    (y ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]).app (op ⦋0⦌) (iv 0)
  have hRange : Subcomplex.range (lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g) ≤
      localizationCorrespondenceSubcomplex C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hfst : ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g).app (op ⦋0⦌) v).1 = y₀ := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g)
        (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h.trans (by simp [SSet.const_app])
    have hsnd : ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g).app (op ⦋0⦌) v).2 =
        g.app (op ⦋0⦌) v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g)
        (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    change stdSimplex.obj₀Equiv
        ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g).app (op ⦋0⦌) v).2 = 1 →
      P (SSet.HomotopyCategory.mk
        ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ C) g).app (op ⦋0⦌) v).1)
    rw [hfst, hsnd]
    intro hv1
    have hg1 : stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (iv 1)) = 1 := by
      let d := stdSimplex.fullyFaithful.preimage g
      have hd : stdSimplex.map d = g := stdSimplex.fullyFaithful.map_preimage g
      have hmap : ∀ u : (Δ[1] : SSet.{u}) _⦋0⦌,
          stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) u) = d.toOrderHom (stdSimplex.obj₀Equiv u) := by
        intro u
        rw [← hd]
        rfl
      have hle : d.toOrderHom (stdSimplex.obj₀Equiv v) ≤ d.toOrderHom 1 :=
        d.toOrderHom.monotone (Fin.le_last _)
      rw [← hmap v, hv1] at hle
      have h1_eq : d.toOrderHom 1 = 1 := le_antisymm (Fin.le_last _) hle
      rw [hmap, Equiv.apply_symm_apply]
      exact h1_eq
    have hy1 : stdSimplex.obj₀Equiv
        ((y ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ snd C Δ[1]).app (op ⦋0⦌) (iv 0)) = 1 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hy (op ⦋0⦌)) (iv 0)
      change (y ≫ localizationCorrespondenceProj C P).app (op ⦋0⦌) (iv 0) =
        (stdSimplex.δ (0 : Fin 2) ≫ g).app (op ⦋0⦌) (iv 0) at h
      rw [localizationCorrespondenceProj] at h
      rw [h]
      simpa [stdSimplex.δ_zero_eq_const, SSet.const_comp] using hg1
    have hyMem := (mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P) _).1
      (y.app (op ⦋0⦌) (iv 0)).property
    exact hyMem hy1
  let e : (Δ[1] : SSet.{u}) ⟶ localizationCorrespondenceTotal C P := Subcomplex.lift _ hRange
  refine ⟨e, ?_, ?_, ?_⟩
  · apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
        CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Category.assoc]
      change (y ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]).app (op ⦋0⦌) (iv 0) =
        (y ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]).app (op ⦋0⦌) _
      congr 1
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
        CartesianMonoidalCategory.lift_snd, ← hy, localizationCorrespondenceProj, Category.assoc]
  · rw [localizationCorrespondenceProj, ← Category.assoc, Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_snd]
  · refine isCartesianEdge_localizationCorrespondence_of_const_fst P e y₀ ?_
    rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]

/-- The localization correspondence `D ⊆ C × Δ[1]` is right-associated to the full subcategory
inclusion `(fullSubcategory C P).ι`. -/
theorem isAssociatedRight_localizationCorrespondence {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) :
    (localizationCorrespondence C P).IsAssociatedRight (fullSubcategory C P).ι := by
  let C₀ : SSet.{u} := fullSubcategory C P
  have hRange : Subcomplex.range (lift (fst C₀ (Δ[1] : SSet.{u}) ≫ (fullSubcategory C P).ι)
      (snd C₀ (Δ[1] : SSet.{u}))) ≤ localizationCorrespondenceSubcomplex C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change stdSimplex.obj₀Equiv v.2 = 1 → P (SSet.HomotopyCategory.mk v.1.val)
    intro _
    exact (mem_fullSubcategory_obj_zero P v.1.val).1 v.1.property
  let Ghom : C₀ ⊗ (Δ[1] : SSet.{u}) ⟶ localizationCorrespondenceTotal C P :=
    Subcomplex.lift _ hRange
  let G : (localizationCorrespondence C P).Cylinder
      ((fullSubcategory C P).ι ≫ (localizationCorrespondence C P).sourceInclusion)
      (localizationCorrespondence C P).targetInclusion :=
    { hom := Ghom
      over := by
        dsimp only [Ghom, localizationCorrespondence, localizationCorrespondenceProj]
        rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
      atSource := by
        apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [Ghom, localizationCorrespondence, IntervalCorrespondence.sourceInclusion,
            localizationCorrespondenceFiberZeroIso]
          simp only [Category.assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst,
            pullback.lift_fst_assoc, Category.comp_id]
          change lift (𝟙 C₀) (SSet.const (iv 0)) ≫ fst C₀ Δ[1] ≫ (fullSubcategory C P).ι = _
          rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · dsimp only [Ghom, localizationCorrespondence, IntervalCorrespondence.sourceInclusion,
            localizationCorrespondenceFiberZeroIso]
          simp only [Category.assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_snd,
            pullback.lift_fst_assoc, SSet.comp_const]
          change lift (𝟙 C₀) (SSet.const (iv 0)) ≫ snd C₀ Δ[1] = _
          rw [CartesianMonoidalCategory.lift_snd]
      atTarget := by
        apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [Ghom, localizationCorrespondence, IntervalCorrespondence.targetInclusion,
            localizationCorrespondenceFiberOneIso]
          simp only [Category.assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst,
            pullback.lift_fst_assoc]
          change lift (𝟙 C₀) (SSet.const (iv 1)) ≫ fst C₀ Δ[1] ≫ (fullSubcategory C P).ι = _
          rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · dsimp only [Ghom, localizationCorrespondence, IntervalCorrespondence.targetInclusion,
            localizationCorrespondenceFiberOneIso]
          simp only [Category.assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_snd,
            pullback.lift_fst_assoc]
          change lift (𝟙 C₀) (SSet.const (iv 1)) ≫ snd C₀ Δ[1] = _
          rw [CartesianMonoidalCategory.lift_snd] }
  refine ⟨G, fun y ↦ ?_⟩
  change IsCartesianEdge (localizationCorrespondenceProj C P)
    (IntervalCorrespondence.intervalEdge y ≫ Ghom)
  refine isCartesianEdge_localizationCorrespondence_of_const_fst P _ y.val ?_
  dsimp only [Ghom, IntervalCorrespondence.intervalEdge]
  rw [Category.assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
  rfl

/-! ### Section 3b: Enriched mapping-space bridge (`IsLocalizationMorphism ↔ IsCocartesianEdge`) -/

private theorem op_deltaOneZero_comp_opIso :
    opFunctor.map deltaOneZero.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneOne.{u} := by
  have h0 : deltaOneZero.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have h1 : deltaOneOne.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  rw [h0, h1]
  have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by decide
  rw [hrev] at hnat
  rw [← Iso.eq_comp_inv, Category.assoc, hnat, Iso.hom_inv_id_assoc]

private theorem op_deltaOneOne_comp_opIso :
    opFunctor.map deltaOneOne.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneZero.{u} := by
  have h0 : deltaOneZero.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have h1 : deltaOneOne.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  rw [h0, h1]
  have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by decide
  rw [hrev] at hnat
  rw [← Iso.eq_comp_inv, Category.assoc, hnat, Iso.hom_inv_id_assoc]

private theorem isCartesianEdge_comp_iso_iff {X S T : SSet.{u}} {p : X ⟶ S} (e : S ≅ T)
    {u : (Δ[1] : SSet.{u}) ⟶ X} :
    IsCartesianEdge (p ≫ e.hom) u ↔ IsCartesianEdge p u := by
  simp only [isCartesianEdge_iff_hasLift_lastOuterHorn]
  constructor
  · intro h n d c sq hlast
    have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (p ≫ e.hom) (c ≫ e.hom) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨⟨l⟩⟩ := h n sq' hlast
    refine ⟨⟨{ l := l.l, fac_left := l.fac_left, fac_right := ?_ }⟩⟩
    exact (cancel_mono e.hom).1 (by rw [Category.assoc, l.fac_right])
  · intro h n d c sq hlast
    have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p (c ≫ e.inv) :=
      ⟨by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
    obtain ⟨⟨l⟩⟩ := h n sq' hlast
    refine ⟨⟨{ l := l.l, fac_left := l.fac_left, fac_right := ?_ }⟩⟩
    rw [← Category.assoc, l.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem intervalThickeningVertex (i : Fin 2) :
    ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj
      (vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u}))
        (iv i))).as.down = i := by
  have h := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
    (vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv i))
  have hv : coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u})
      (vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv i)) =
      iv i :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app (Δ[1] : SSet.{u}))
      (iv i)
  rw [hv] at h
  exact congrArg (fun a : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ a 0) h.symm

private def isTerminal_coherentIntervalHom (i j : Fin 2) (h : i ≤ j) :
    IsTerminal
      (vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv i) ⟶[SSet.{u}]
       vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv j)) := by
  let a := vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv i)
  let b := vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv j)
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  have : IsIso (e.hom.map a b) := EndpointChain.homMap_isIso e a b
  have hab : (e.hom.obj a).as ≤ (e.hom.obj b).as := by
    change ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj a).as.down ≤
      ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj b).as.down
    rwa [intervalThickeningVertex, intervalThickeningVertex]
  let t := asIso (e.hom.map a b)
  refine IsTerminal.ofIso ?_ t.symm
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ CartesianMonoidalCategory.toUnit Y ≫ SimplicialThickening.pathVertex hab)
    (fun Y f ↦ ?_)
  apply LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.interval_hom_ext

private theorem isIso_hMap_fst_to_one {A : SSet.{u}} (a b : A _⦋0⦌) (i : Fin 2) :
    IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (fst A (Δ[1] : SSet.{u})) (x := (a, iv i)) (y := (b, iv 1)) (s := a) (t := b) rfl rfl)) := by
  let G := coherentRealizationProductComparison A (Δ[1] : SSet.{u})
  have isoG := (SimplicialFunctor.isFullyFaithful_iff_geometric G).1
    (isFullyFaithful_coherentRealizationProductComparison A (Δ[1] : SSet.{u}))
    (vertex coherentRealization coherentRealizationObjectsIso (X := A ⊗ (Δ[1] : SSet.{u})) (a, iv i))
    (vertex coherentRealization coherentRealizationObjectsIso (X := A ⊗ (Δ[1] : SSet.{u})) (b, iv 1))
  let D := coherentRealization.obj (Δ[1] : SSet.{u})
  let C := coherentRealization.obj A
  have hπ : ∀ (x y : C) (z w : D),
      z = vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv i) →
      w = vertex coherentRealization coherentRealizationObjectsIso (X := (Δ[1] : SSet.{u})) (iv 1) →
      IsIso ((SimplicialCategoryProduct.π₁ C D).map (x, z) (y, w)) := by
    intro x y z w hz hw
    subst z w
    change IsIso (fst (x ⟶[SSet.{u}] y) _)
    let t := isTerminal_coherentIntervalHom i 1 (Fin.le_last i)
    exact ⟨⟨lift (𝟙 _) (t.from _), by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact t.hom_ext _ _, by simp⟩⟩
  have ha := vertex_map coherentRealization coherentRealizationObjectsIso
    (snd A (Δ[1] : SSet.{u})) (x := (a, iv i))
  have hb := vertex_map coherentRealization coherentRealizationObjectsIso
    (snd A (Δ[1] : SSet.{u})) (x := (b, iv 1))
  let z := vertex coherentRealization coherentRealizationObjectsIso
    (X := A ⊗ (Δ[1] : SSet.{u})) (a, iv i)
  let w := vertex coherentRealization coherentRealizationObjectsIso
    (X := A ⊗ (Δ[1] : SSet.{u})) (b, iv 1)
  have instπ : IsIso ((SimplicialCategoryProduct.π₁ C D).map (G.obj z) (G.obj w)) :=
    have h (u : coherentRealization.obj (A ⊗ (Δ[1] : SSet.{u}))) :
        (G.obj u).2 = (coherentRealization.map (snd A (Δ[1] : SSet.{u}))).obj u :=
      congrArg (fun F : coherentRealization.obj (A ⊗ (Δ[1] : SSet.{u})) ⟶ D ↦ F.obj u)
        (coherentRealizationProductComparison_π₂ A (Δ[1] : SSet.{u}))
    hπ _ _ _ _ ((h z).trans ha) ((h w).trans hb)
  change IsIso ((L_H).map (homMap (coherentRealization.map (fst A (Δ[1] : SSet.{u})))
      (vertex_map coherentRealization coherentRealizationObjectsIso
        (fst A (Δ[1] : SSet.{u})) (a, iv i))
      (vertex_map coherentRealization coherentRealizationObjectsIso
        (fst A (Δ[1] : SSet.{u})) (b, iv 1))))
  unfold homMap
  rw [Functor.map_comp]
  have isIsoC : IsIso ((L_H).map ((coherentRealization.map (fst A (Δ[1] : SSet.{u}))).map z w)) := by
    rw [← coherentRealizationProductComparison_π₁]
    change IsIso ((L_H).map (G.map z w ≫ (SimplicialCategoryProduct.π₁ C D).map (G.obj z) (G.obj w)))
    rw [Functor.map_comp]
    change IsIso ((L_H).map (G.map z w)) at isoG
    infer_instance
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem hMap_preWhisker {A B : SSet.{u}} (g : A ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (z : A _⦋0⦌) :
    eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of H (vtx A z)) ≫
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) (iv 0)) (y := z) rfl rfl) =
    (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) (iv 1)) (y := z) rfl rfl) ≫
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (f ≫ g)))
        (ForgetEnrichment.of H (vtx B (g.app (op ⦋0⦌) z))) := by
  let F := SimplicialMap.homotopyEnrichedFunctor g
  let a := f.app (op ⦋0⦌) (iv 0)
  let b := f.app (op ⦋0⦌) (iv 1)
  have h1 : SimplicialMap.homotopyEnrichmentEdge (f ≫ g) =
      SimplicialMap.homotopyEnrichmentEdge f ≫
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := a) (y := b) rfl rfl) := by
    rw [SimplicialMap.homotopyEnrichmentEdge_eq (f ≫ g)
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))]
    rw [SimplicialMap.homotopyEnrichmentEdge_eq f
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))]
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    exact (realizedHomMap_comp coherentRealization coherentRealizationObjectsIso
      (rfl : f ≫ g = f ≫ g) rfl rfl rfl rfl rfl rfl).symm
  have hEq : ∀ {x y : A _⦋0⦌},
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
        (x := x) (y := y) rfl rfl) =
      F.map (vtx A x) (vtx A y) ≫
        eqToHom (congrArg₂ (fun s t ↦ (s ⟶[H] t))
          (vertex_map coherentRealization coherentRealizationObjectsIso g x)
          (vertex_map coherentRealization coherentRealizationObjectsIso g y)) := by
    intro x y
    unfold realizedHomMap homMap F SimplicialMap.homotopyEnrichedFunctor
    rw [Functor.map_comp, eqToHom_map]
    rfl
  -- Direct enriched functor naturality on `eComp H`
  have hPre : ∀ {C₁ C₂ : Type u} [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C₁]
      [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C₂]
      (G : EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} C₁ C₂) {x y w : C₁} {x' y' w' : C₂}
      (hx : G.obj x = x') (hy : G.obj y = y') (hw : G.obj w = w')
      (u : 𝟙_ SimplicialGeometricHomotopyCategory.{u} ⟶ (x ⟶[SimplicialGeometricHomotopyCategory.{u}] y)),
      eHomWhiskerRight SimplicialGeometricHomotopyCategory.{u}
          (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} (X := x) (Y := y) u)
          (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u} w) ≫
          G.map x w ≫ eqToHom (by rw [hx, hw]; rfl) =
        (G.map y w ≫ eqToHom (by rw [hy, hw]; rfl)) ≫
          eHomWhiskerRight SimplicialGeometricHomotopyCategory.{u}
            (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} (X := x') (Y := y')
              (u ≫ G.map x y ≫ eqToHom (by rw [hx, hy])))
            (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u} w') := by
    intro C₁ C₂ _ _ G x y w x' y' w' hx hy hw u
    subst hx hy hw
    simp only [eqToHom_refl, Category.comp_id]
    change ((λ_ _).inv ≫ u ▷ _ ≫ eComp SimplicialGeometricHomotopyCategory.{u} x y w) ≫ G.map x w =
      G.map y w ≫ (λ_ _).inv ≫ (u ≫ G.map x y) ▷ _ ≫
        eComp SimplicialGeometricHomotopyCategory.{u} (G.obj x) (G.obj y) (G.obj w)
    simp only [Category.assoc]
    rw [G.map_comp, ← Category.assoc, ← Category.assoc]
    rw [comp_whiskerRight_assoc]
    have hlu : (λ_ (y ⟶[SimplicialGeometricHomotopyCategory.{u}] w)).inv ≫
          u ▷ (y ⟶[SimplicialGeometricHomotopyCategory.{u}] w) ≫ (G.map x y ⊗ₘ G.map y w) =
        G.map y w ≫ (λ_ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u}] G.obj w)).inv ≫
          u ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u}] G.obj w) ≫
          G.map x y ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u}] G.obj w) := by
      rw [tensorHom_def', ← MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    rw [← Category.assoc ((λ_ _).inv), ← Category.assoc ((λ_ _).inv ≫ _)]
    have hlu' : ((λ_ (y ⟶[SimplicialGeometricHomotopyCategory.{u}] w)).inv ≫
          u ▷ (y ⟶[SimplicialGeometricHomotopyCategory.{u}] w)) ≫ (G.map x y ⊗ₘ G.map y w) =
        G.map y w ≫ (λ_ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u}] G.obj w)).inv ≫
          u ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u}] G.obj w) ≫
          G.map x y ▷ (G.obj y ⟶[SimplicialGeometricHomotopyCategory.{u}] G.obj w) := by
      simpa only [Category.assoc] using hlu
    rw [hlu']
    simp only [Category.assoc]
  rw [hEq, hEq, h1, hEq]
  exact hPre F
    (vertex_map coherentRealization coherentRealizationObjectsIso g a)
    (vertex_map coherentRealization coherentRealizationObjectsIso g b)
    (vertex_map coherentRealization coherentRealizationObjectsIso g z)
    (SimplicialMap.homotopyEnrichmentEdge f)

set_option backward.isDefEq.respectTransparency false in
private def transportOppositeH (C : Type u) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u}
      (TransportEnrichment toSimplicialGeometricHomotopyCategory.{u} Cᵒᵖ)
      (TransportEnrichment toSimplicialGeometricHomotopyCategory.{u} C)ᵒᵖ where
  obj x := x
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    rw [eComp_op_eq]
    let F := toSimplicialGeometricHomotopyCategory.{u}
    change Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp (C := Cᵒᵖ) SSet.{u} x y z) =
      (BraidedCategory.braiding _ _).hom ≫ Functor.LaxMonoidal.μ F _ _ ≫
        F.map (eComp SSet.{u} z.unop y.unop x.unop)
    rw [eComp_op_eq, Functor.map_comp]
    let A := (y.unop ⟶[SSet.{u}] x.unop)
    let B := (z.unop ⟶[SSet.{u}] y.unop)
    change Functor.LaxMonoidal.μ F A B ≫ F.map (BraidedCategory.braiding A B).hom ≫ _ =
      (BraidedCategory.braiding (F.obj A) (F.obj B)).hom ≫ Functor.LaxMonoidal.μ F B A ≫ _
    rw [Functor.LaxBraided.braided_assoc]

set_option backward.isDefEq.respectTransparency false in
private def opHomMap {X : SSet.{u}} (x y : X _⦋0⦌) :
    realizedHom coherentRealization coherentRealizationObjectsIso
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ⟶
      realizedHom coherentRealization coherentRealizationObjectsIso x y :=
  homMap ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app X)
    (coherentRealizationOpIso_hom_vertex y) (coherentRealizationOpIso_hom_vertex x)

set_option backward.isDefEq.respectTransparency false in
private instance isIso_opHomMap {X : SSet.{u}} (x y : X _⦋0⦌) : IsIso (opHomMap x y) := by
  unfold opHomMap homMap
  have : IsIso (((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app X).map
      (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv.symm y))
      (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv.symm x))) :=
    EndpointChain.homMap_isIso ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).app X) _ _
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem opHomMap_natural {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    realizedHomMap coherentRealization coherentRealizationObjectsIso (SSet.opFunctor.map f)
      (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x) rfl rfl ≫
      opHomMap (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
    opHomMap x y ≫
      realizedHomMap coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl := by
  let G := NativeCoherentOpposite.enrichedOp
  have w : coherentRealization.map (SSet.opFunctor.map f) ≫
      (NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app Y =
    (NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app X ≫
      G.map (coherentRealization.map f) :=
    (NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.naturality f
  have hComp : ∀ {A B C : SmallSimplicialCategory.{u}} {F : A ⟶ B} {K : B ⟶ C} {P : A ⟶ C}
      (h : F ≫ K = P) {a b : A} {fa fb : B} {ca cb : C}
      (hfa : F.obj a = fa) (hfb : F.obj b = fb)
      (hca : K.obj fa = ca) (hcb : K.obj fb = cb)
      (hpa : P.obj a = ca) (hpb : P.obj b = cb),
      homMap F hfa hfb ≫ homMap K hca hcb = homMap P hpa hpb := by
    intro A B C F K P h a b fa fb ca cb hfa hfb hca hcb hpa hpb
    subst h hfa hfb hca hcb
    unfold homMap
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  let vy := vertex_map coherentRealization coherentRealizationObjectsIso (SSet.opFunctor.map f)
    (SSet.opObjEquiv.symm y)
  let vx := vertex_map coherentRealization coherentRealizationObjectsIso (SSet.opFunctor.map f)
    (SSet.opObjEquiv.symm x)
  let fy := coherentRealizationOpIso_hom_vertex (f.app (op ⦋0⦌) y)
  let fx := coherentRealizationOpIso_hom_vertex (f.app (op ⦋0⦌) x)
  let ey := coherentRealizationOpIso_hom_vertex y
  let ex := coherentRealizationOpIso_hom_vertex x
  have hdiag (s : X _⦋0⦌) :
      (G.map (coherentRealization.map f)).obj
          (Opposite.op (vertex coherentRealization coherentRealizationObjectsIso s)) =
        Opposite.op (vertex coherentRealization coherentRealizationObjectsIso (f.app (op ⦋0⦌) s)) :=
    congrArg Opposite.op (vertex_map coherentRealization coherentRealizationObjectsIso f s)
  have hc := (congrArg ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app Y).obj vy).trans fy
  have hd := (congrArg ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app Y).obj vx).trans fx
  change homMap (coherentRealization.map (SSet.opFunctor.map f)) vy vx ≫
      homMap ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app Y) fy fx =
    homMap ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app X) ey ex ≫
      realizedHomMap coherentRealization coherentRealizationObjectsIso f rfl rfl
  have hlast : realizedHomMap coherentRealization coherentRealizationObjectsIso f (x := x) (y := y)
      rfl rfl = homMap (G.map (coherentRealization.map f)) (hdiag y) (hdiag x) := rfl
  rw [hlast, hComp rfl vy vx fy fx hc hd, hComp w.symm ey ex (hdiag y) (hdiag x) hc hd]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_eHomWhiskerRight_iff_op_postWhisker {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (eHomWhiskerLeft H
      (ForgetEnrichment.of H (vtx X.op (SSet.opObjEquiv.symm z)))
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f)))) ↔
    IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of H (vtx X z))) := by
  let G : EnrichedFunctor H (simplicialGeometricHomotopyEnrichment (coherentRealization.obj X.op))
      (simplicialGeometricHomotopyEnrichment (coherentRealization.obj X))ᵒᵖ :=
    (simplicialGeometricHomotopyFunctor
      ((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app X)).comp H
      (transportOppositeH (coherentRealization.obj X))
  have hG_obj : ∀ x : X _⦋0⦌, G.obj (vtx X.op (SSet.opObjEquiv.symm x)) = Opposite.op (vtx X x) :=
    fun x ↦ coherentRealizationOpIso_hom_vertex x
  have hG_hom : ∀ x y : X _⦋0⦌,
      G.map (vtx X.op (SSet.opObjEquiv.symm y)) (vtx X.op (SSet.opObjEquiv.symm x)) ≫
        eqToHom (by rw [hG_obj y, hG_obj x]; rfl) =
      (L_H).map (opHomMap x y) := by
    intro x y
    unfold G opHomMap homMap
    change ((L_H).map (((NativeCoherentOpposite.coherentRealizationOpIso.{u}).hom.app X).map
        (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv.symm y))
        (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv.symm x))) ≫ 𝟙 _) ≫ _ =
      (L_H).map (_ ≫ _)
    rw [Functor.map_comp, eqToHom_map, Category.comp_id]
  have hopVertex : ∀ i : Fin 2,
      (opEdgeMap f).app (op ⦋0⦌) (iv i) = SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (iv i.rev)) := by
    intro i
    rw [opEdgeMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have h0 : (stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) (iv i) =
        SSet.opObjEquiv.symm (iv i.rev) := by
      apply SSet.opObjEquiv.injective
      apply SSet.stdSimplex.ext
      intro j
      rw [SSet.stdSimplex.opIso_inv_app_hom_apply, SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
      rfl
    rw [h0]
    rfl
  let x := f.app (op ⦋0⦌) (iv 0)
  let y := f.app (op ⦋0⦌) (iv 1)
  have hEdge :
      SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f) ≫
        eqToHom (by rw [hopVertex 0, hopVertex 1]; rfl) ≫
        (L_H).map (opHomMap x y) =
      SimplicialMap.homotopyEnrichmentEdge f := by
    rw [SimplicialMap.homotopyEnrichmentEdge_eq (opEdgeMap f)
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))]
    rw [SimplicialMap.homotopyEnrichmentEdge_eq f
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})) ≫
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (stdSimplex.opIso.{u} ⦋1⦌).inv
          (x := iv 0) (y := iv 1)
          (by
            apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.ext; intro j
            rw [SSet.stdSimplex.opIso_inv_app_hom_apply,
              SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]; rfl)
          (by
            apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.ext; intro j
            rw [SSet.stdSimplex.opIso_inv_app_hom_apply,
              SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]; rfl)) ≫
        (L_H).map (opHomMap (iv 0) (iv 1)))]
    simp only [Category.assoc]
    congr 1
    have hnat := congrArg (L_H).map (opHomMap_natural f (iv 0) (iv 1))
    simp only [Functor.map_comp] at hnat
    rw [← hnat]
    have hcomp := realizedHomMap_comp coherentRealization coherentRealizationObjectsIso
      (rfl : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map f = opEdgeMap f)
      (by
        apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.ext; intro j
        rw [SSet.stdSimplex.opIso_inv_app_hom_apply,
          SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]; rfl)
      (by
        apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.ext; intro j
        rw [SSet.stdSimplex.opIso_inv_app_hom_apply,
          SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]; rfl)
      rfl rfl (hopVertex 0) (hopVertex 1)
    have hcomp' := congrArg (L_H).map hcomp
    rw [Functor.map_comp] at hcomp'
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    have hL : (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (opEdgeMap f) (x := iv 0) (y := iv 1) rfl rfl) ≫
        eqToHom (by rw [hopVertex 0, hopVertex 1]) =
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        ((stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map f)
        (x := iv 0) (y := iv 1) (hopVertex 0) (hopVertex 1)) := by
      unfold realizedHomMap homMap
      simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans]
      rfl
    exact hL.trans hcomp'.symm
  -- Apply `G.map_comp` to compare post-whiskering on `X.op` with pre-whiskering on `X`
  have hPostOp : ∀ {a b : X.op _⦋0⦌} (ha : (opEdgeMap f).app (op ⦋0⦌) (iv 0) = a)
      (hb : (opEdgeMap f).app (op ⦋0⦌) (iv 1) = b),
      IsIso (eHomWhiskerLeft H
        (ForgetEnrichment.of H (vtx X.op (SSet.opObjEquiv.symm z)))
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f) ≫
          eqToHom (by rw [ha, hb])))) ↔
      IsIso (eHomWhiskerLeft H
        (ForgetEnrichment.of H (vtx X.op (SSet.opObjEquiv.symm z)))
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f)))) := by
    intro a b ha hb; subst ha hb; simp
  rw [← hPostOp (hopVertex 0) (hopVertex 1)]
  let u : 𝟙_ H ⟶ (vtx X.op (SSet.opObjEquiv.symm y) ⟶[H] vtx X.op (SSet.opObjEquiv.symm x)) :=
    SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f) ≫
      eqToHom (by rw [hopVertex 0, hopVertex 1]; rfl)
  have hu : u ≫ (L_H).map (opHomMap x y) =
      SimplicialMap.homotopyEnrichmentEdge f := by
    simpa only [u, Category.assoc] using hEdge
  have hsq : eHomWhiskerLeft H (ForgetEnrichment.of H (vtx X.op (SSet.opObjEquiv.symm z)))
        (ForgetEnrichment.homOf H u) ≫
      (L_H).map (opHomMap x z) =
      (L_H).map (opHomMap y z) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
          (ForgetEnrichment.of H (vtx X z)) := by
    have hPost : ∀ {C₁ C₂ : Type u} [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C₁]
        [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C₂]
        (K : EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} C₁ C₂) {p q r : C₁} {p' q' r' : C₂}
        (hp : K.obj p = p') (hq : K.obj q = q') (hr : K.obj r = r')
        (e : 𝟙_ SimplicialGeometricHomotopyCategory.{u} ⟶ (q ⟶[SimplicialGeometricHomotopyCategory.{u}] r)),
        eHomWhiskerLeft SimplicialGeometricHomotopyCategory.{u}
            (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u} p)
            (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} (X := q) (Y := r) e) ≫
            K.map p r ≫ eqToHom (by rw [hp, hr]; rfl) =
          (K.map p q ≫ eqToHom (by rw [hp, hq]; rfl)) ≫
            eHomWhiskerLeft SimplicialGeometricHomotopyCategory.{u}
              (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u} p')
              (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} (X := q') (Y := r')
                (e ≫ K.map q r ≫ eqToHom (by rw [hq, hr]))) := by
      intro C₁ C₂ _ _ K p q r p' q' r' hp hq hr e
      subst hp hq hr
      simp only [eqToHom_refl, Category.comp_id]
      change ((ρ_ _).inv ≫ _ ◁ e ≫ eComp SimplicialGeometricHomotopyCategory.{u} p q r) ≫ K.map p r =
        K.map p q ≫ (ρ_ _).inv ≫ _ ◁ (e ≫ K.map q r) ≫
          eComp SimplicialGeometricHomotopyCategory.{u} (K.obj p) (K.obj q) (K.obj r)
      simp only [Category.assoc]
      rw [K.map_comp, ← Category.assoc, ← Category.assoc]
      rw [whiskerLeft_comp_assoc]
      have hru : (ρ_ (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q)).inv ≫
            (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q) ◁ e ≫ (K.map p q ⊗ₘ K.map q r) =
          K.map p q ≫ (ρ_ (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q)).inv ≫
            (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ e ≫
            (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ K.map q r := by
        rw [tensorHom_def, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
      rw [← Category.assoc ((ρ_ _).inv), ← Category.assoc ((ρ_ _).inv ≫ _)]
      have hru' : ((ρ_ (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q)).inv ≫
            (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q) ◁ e) ≫ (K.map p q ⊗ₘ K.map q r) =
          K.map p q ≫ (ρ_ (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q)).inv ≫
            (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ e ≫
            (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ K.map q r := by
        simpa only [Category.assoc] using hru
      rw [hru']
      simp only [Category.assoc]
    have h1 := hPost G (hG_obj z) (hG_obj y) (hG_obj x) u
    rw [hG_hom x z, hG_hom y z, hG_hom x y, hu] at h1
    refine h1.trans ?_
    congr 1
    change (ρ_ _).inv ≫ _ ◁ SimplicialMap.homotopyEnrichmentEdge f ≫
        eComp H (Opposite.op (vtx X z) :
          (simplicialGeometricHomotopyEnrichment (coherentRealization.obj X))ᵒᵖ)
          (Opposite.op (vtx X y)) (Opposite.op (vtx X x)) =
      (λ_ _).inv ≫ SimplicialMap.homotopyEnrichmentEdge f ▷ _ ≫ eComp H (vtx X x) (vtx X y) (vtx X z)
    rw [eComp_op_eq]
    let A := (vtx X y ⟶[H] vtx X z)
    let B := (vtx X x ⟶[H] vtx X y)
    change (ρ_ A).inv ≫ A ◁ SimplicialMap.homotopyEnrichmentEdge f ≫
        (BraidedCategory.braiding A B).hom ≫ _ =
      (λ_ A).inv ≫ SimplicialMap.homotopyEnrichmentEdge f ▷ A ≫ _
    rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
      Category.assoc, Iso.inv_hom_id_assoc]
  rw [← isIso_comp_right_iff _ ((L_H).map (opHomMap x z)), hsq,
    isIso_comp_left_iff]

set_option backward.isDefEq.respectTransparency false in
/-- **Key characterization (proof of HTT Proposition 5.2.7.8 & Remark 5.2.7.7)**:
an edge `f : Δ[1] ⟶ C` with target `d = f(1) ∈ P` is a `C₀`-localization morphism if and only if
its lift `(f, 𝟙 Δ[1]) : Δ[1] ⟶ D` is `p`-coCartesian for `p : D ⟶ Δ[1]`. -/
theorem isLocalizationMorphism_iff_isCocartesianEdge {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    IsLocalizationMorphism P f ↔
      IsCocartesianEdge (localizationCorrespondenceProj C P) (liftLocalizationEdge P f hd) := by
  let D := localizationCorrespondenceTotal C P
  let p := localizationCorrespondenceProj C P
  let fLift := liftLocalizationEdge P f hd
  let pOp : D.op ⟶ Δ[1] := opFunctor.map p ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom
  have : InnerFibration p := innerFibration_localizationCorrespondenceProj P
  have : InnerFibration (opFunctor.map p) :=
    (innerFibration_iff _).2 ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      ((innerFibration_iff p).1 inferInstance))
  have : InnerFibration pOp := by
    rw [innerFibration_iff]
    exact innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 inferInstance)
      (innerFibrations.of_isIso _)
  have : (C ⊗ (Δ[1] : SSet.{u})).Quasicategory :=
    quasicategory_of_innerFibration (snd C (Δ[1] : SSet.{u}))
  have hfLift_op_pOp : opEdgeMap fLift ≫ pOp = 𝟙 (Δ[1] : SSet.{u}) := by
    dsimp only [opEdgeMap, pOp]
    rw [Category.assoc, ← opFunctor.map_comp_assoc, liftLocalizationEdge_proj,
      opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]
  -- Step 1: `IsCocartesianEdge p fLift ↔ IsPCartesianEdge pOp (opEdgeMap fLift)`
  have h1 : IsCocartesianEdge p fLift ↔ IsPCartesianEdge pOp (opEdgeMap fLift) := by
    change IsCartesianEdge (opFunctor.map p) (opEdgeMap fLift) ↔ IsCartesianEdge pOp (opEdgeMap fLift)
    exact (isCartesianEdge_comp_iso_iff (stdSimplex.opIso.{u} ⦋1⦌)).symm
  -- Step 2: By HTT Lemma 5.2.2.10, `IsPCartesianEdge pOp (opEdgeMap fLift)` iff
  -- postcomposition with `opEdgeMap fLift` is an iso for every vertex `u` of `pOp⁻¹{0}`
  rw [h1, isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose pOp (opEdgeMap fLift) hfLift_op_pOp]
  -- Step 3: `pOp⁻¹{0}` has vertices `(e, 1)ᵒᵖ` for `e ∈ P`
  have hFiberIso : (D.op).Quasicategory := by
    have : D.Quasicategory := fullSubcategory_quasicategory (localizationSubcomplexProp C P)
    exact quasicategory_op
  have hSrcIso : ∀ u : (correspondenceSourceFiber pOp) _⦋0⦌,
      IsIso (cartesianCorrespondencePostcompose pOp (opEdgeMap fLift) hfLift_op_pOp u) ↔
        IsIso (eHomWhiskerLeft H
          (ForgetEnrichment.of H (vtx D.op ((correspondenceSourceInclusion pOp).app (op ⦋0⦌) u)))
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap fLift)))) := by
    intro u
    rw [cartesianCorrespondencePostcompose_eq]
    have hff : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (correspondenceSourceInclusion pOp)
        (x := u) (y := correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp)
        rfl (correspondenceSourceVertex_inclusion pOp (opEdgeMap fLift) hfLift_op_pOp))) := by
      have hSub : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (correspondenceSourceInclusion pOp)
          (x := u) (y := correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp)
          rfl rfl)) := by
        let Q0 : ObjectProperty D.op.HomotopyCategory :=
          fun z ↦ stdSimplex.obj₀Equiv (pOp.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv z)) = 0
        let toQ : correspondenceSourceFiber pOp ⟶ (fullSubcategory D.op Q0 : SSet.{u}) :=
          Subcomplex.lift (correspondenceSourceInclusion pOp) (by
            apply range_le_fullSubcategory_of_vertices
            intro v
            have hcond := ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (pullback.condition (f := pOp) (g := stdSimplex.δ (1 : Fin 2)))
                (op ⦋0⦌)) v
            change pOp.app (op ⦋0⦌) ((correspondenceSourceInclusion pOp).app (op ⦋0⦌) v) =
              (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) _ at hcond
            change stdSimplex.obj₀Equiv
                (pOp.app (op ⦋0⦌) ((correspondenceSourceInclusion pOp).app (op ⦋0⦌) v)) = 0
            have hδ : ∀ a, (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) a =
                iv 0 := fun _ ↦ by rw [stdSimplex.δ_one_eq_const]; rfl
            rw [hcond, hδ]
            exact Equiv.apply_symm_apply _ _)
        let fromQ : (fullSubcategory D.op Q0 : SSet.{u}) ⟶ correspondenceSourceFiber pOp :=
          pullback.lift (fullSubcategory D.op Q0).ι (stdSimplex.isTerminalObj₀.from _) (by
            apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
            apply stdSimplex.ext; intro j
            have hj := x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)
            have hnat := congrArg (fun t ↦ t 0)
              (ConcreteCategory.congr_hom (pOp.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) x.1)
            change (pOp.app (op ⦋0⦌) (D.op.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x.1)) 0 =
              (pOp.app (op ⦋n⦌) x.1) j at hnat
            change (pOp.app (op ⦋n⦌) x.1) j = _
            rw [← hnat]
            exact hj)
        let hIsoQ0 : (correspondenceSourceFiber pOp) ≅ (fullSubcategory D.op Q0 : SSet.{u}) :=
          { hom := toQ
            inv := fromQ
            hom_inv_id := by
              apply pullback.hom_ext
              · dsimp only [toQ, fromQ]
                rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            inv_hom_id := by
              apply (cancel_mono (fullSubcategory D.op Q0).ι).1
              dsimp only [toQ, fromQ]
              rw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp] }
        have hcomp : hIsoQ0.hom ≫ (fullSubcategory D.op Q0).ι = correspondenceSourceInclusion pOp := by
          dsimp only [hIsoQ0, toQ]
          exact Subcomplex.lift_ι _ _
        have hffQ := (SimplicialMap.isFullyFaithful_iff (L_H) (fullSubcategory D.op Q0).ι).1
          (isFullyFaithful_fullSubcategory_ι Q0)
        have h1 := realizedHomMap_comp coherentRealization coherentRealizationObjectsIso hcomp
          (x := u) (y := correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp)
          rfl rfl rfl rfl
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) _).symm
        have h2 := congrArg (L_H).map h1
        rw [Functor.map_comp] at h2
        have hIsoToQ : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
            hIsoQ0.hom (x := u) (y := correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp)
            rfl rfl)) := by
          have : IsIso hIsoQ0.hom := hIsoQ0.isIso_hom
          have := (SimplicialMap.isFullyFaithful_iff (L_H) hIsoQ0.hom).1
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences hIsoQ0.hom).2
              (SSet.categoricalEquivalences.of_isIso hIsoQ0.hom) |>
              fun hc ↦ (SimplicialMap.isGeometricEquivalence_iff hIsoQ0.hom).1 hc |>.1 |>
              fun hff' ↦ (SimplicialFunctor.isFullyFaithful_iff_geometric _).2 hff')
          exact this _ _
        have hIsoInc := hffQ (hIsoQ0.hom.app (op ⦋0⦌) u)
          (hIsoQ0.hom.app (op ⦋0⦌) (correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp))
        have hBoth : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
              hIsoQ0.hom (x := u) (y := correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp)
              rfl rfl) ≫
            (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
              (fullSubcategory D.op Q0).ι
              (x := hIsoQ0.hom.app (op ⦋0⦌) u)
              (y := hIsoQ0.hom.app (op ⦋0⦌) (correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp))
              rfl rfl)) :=
          @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoToQ hIsoInc
        exact h2 ▸ hBoth
      have hCongr : ∀ {z : D.op _⦋0⦌}
          (hz : (correspondenceSourceInclusion pOp).app (op ⦋0⦌)
            (correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp) = z),
          IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
            (correspondenceSourceInclusion pOp)
            (x := u) (y := correspondenceSourceVertex pOp (opEdgeMap fLift) hfLift_op_pOp) rfl hz)) := by
        intro z hz; subst hz; exact hSub
      exact hCongr (correspondenceSourceVertex_inclusion pOp (opEdgeMap fLift) hfLift_op_pOp)
    exact isIso_comp_left_iff _ _
  simp_rw [hSrcIso]
  -- Step 4: For any vertex `z = (e, 1)` of `D` (corresponding to `u ∈ pOp⁻¹{0}`),
  -- `eHomWhiskerLeft` on `D.op` ↔ `eHomWhiskerRight` on `D` ↔ `eHomWhiskerRight` on `C`!
  have hProjC : ∀ (z : D _⦋0⦌),
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) z) = 1 →
      (IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge fLift))
        (ForgetEnrichment.of H (vtx D z))) ↔
       IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of H (vtx C z.val.1)))) := by
    intro z hz1
    let g : D ⟶ C := (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]
    have hfg : fLift ≫ g = f := by
      dsimp only [g, fLift]
      rw [liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_fst]
    have hnat := hMap_preWhisker g fLift z
    have hIso_g : ∀ (w : D _⦋0⦌),
        IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := w) (y := z) rfl rfl)) := by
      intro w
      have hcomp := realizedHomMap_comp coherentRealization coherentRealizationObjectsIso
        (rfl : (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1] = g)
        (x := w) (y := z) rfl rfl rfl rfl rfl rfl
      have hmap := congrArg (L_H).map hcomp
      rw [Functor.map_comp] at hmap
      rw [← hmap]
      have hffD : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (localizationCorrespondenceSubcomplex C P).ι (x := w) (y := z) rfl rfl)) :=
        (SimplicialMap.isFullyFaithful_iff (L_H) (localizationCorrespondenceSubcomplex C P).ι).1
          (isFullyFaithful_fullSubcategory_ι (localizationSubcomplexProp C P)) w z
      have hz2 : z.val.2 = iv 1 := by
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        exact hz1
      have hw2 : w.val.2 = iv (stdSimplex.obj₀Equiv w.val.2) :=
        (Equiv.symm_apply_apply _ _).symm
      have hfst : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (fst C (Δ[1] : SSet.{u})) (x := w.val) (y := z.val) rfl rfl)) := by
        have hAux : ∀ {a b : C _⦋0⦌} {ia ib : (Δ[1] : SSet.{u}) _⦋0⦌}
            (ha : ia = iv (stdSimplex.obj₀Equiv w.val.2)) (hb : ib = iv 1),
            IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
              (fst C (Δ[1] : SSet.{u})) (x := (a, ia)) (y := (b, ib)) rfl rfl)) := by
          intro a b ia ib ha hb; subst ha hb
          exact isIso_hMap_fst_to_one a b (stdSimplex.obj₀Equiv w.val.2)
        exact hAux hw2 hz2
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hffD hfst
    have hIso0 := hIso_g (fLift.app (op ⦋0⦌) (iv 0))
    have hIso1 := hIso_g (fLift.app (op ⦋0⦌) (iv 1))
    have hfg' : ∀ {f' : (Δ[1] : SSet.{u}) ⟶ C} (hf' : fLift ≫ g = f'),
        IsIso (eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (fLift ≫ g)))
          (ForgetEnrichment.of H (vtx C (g.app (op ⦋0⦌) z)))) ↔
        IsIso (eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f'))
          (ForgetEnrichment.of H (vtx C z.val.1))) := by
      intro f' hf'; subst hf'; rfl
    rw [← hfg' hfg]
    constructor
    · intro hL
      have hComp : IsIso (eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge fLift))
          (ForgetEnrichment.of H (vtx D z)) ≫
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := fLift.app (op ⦋0⦌) (iv 0)) (y := z) rfl rfl)) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ hL hIso0
      rw [hnat] at hComp
      have := hIso1
      have := hComp
      exact IsIso.of_isIso_comp_left
        ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := fLift.app (op ⦋0⦌) (iv 1)) (y := z) rfl rfl)) _
    · intro hR
      have hComp : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := fLift.app (op ⦋0⦌) (iv 1)) (y := z) rfl rfl) ≫
        eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (fLift ≫ g)))
          (ForgetEnrichment.of H (vtx C (g.app (op ⦋0⦌) z)))) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hR
      rw [← hnat] at hComp
      have := hIso0
      have := hComp
      exact IsIso.of_isIso_comp_right _
        ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := fLift.app (op ⦋0⦌) (iv 0)) (y := z) rfl rfl))
  rw [isLocalizationMorphism_iff]
  constructor
  · rintro ⟨_, hpre⟩ u
    let z : D _⦋0⦌ := SSet.opObjEquiv ((correspondenceSourceInclusion pOp).app (op ⦋0⦌) u)
    have hz_eq : (correspondenceSourceInclusion pOp).app (op ⦋0⦌) u = SSet.opObjEquiv.symm z :=
      (Equiv.symm_apply_apply _ _).symm
    rw [hz_eq, isIso_eHomWhiskerRight_iff_op_postWhisker fLift z]
    have hz1 : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) z) = 1 := by
      have hcond : pOp.app (op ⦋0⦌) (SSet.opObjEquiv.symm z) = iv 0 := by
        have hc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := pOp) (g := stdSimplex.δ (1 : Fin 2)))
            (op ⦋0⦌)) u
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
        change pOp.app (op ⦋0⦌) ((correspondenceSourceInclusion pOp).app (op ⦋0⦌) u) = _ at hc
        rw [hz_eq] at hc
        have hδ : ∀ a, (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) a =
            iv 0 := fun _ ↦ by rw [stdSimplex.δ_one_eq_const]; rfl
        rw [hc, NatTrans.comp_app, ConcreteCategory.comp_apply, hδ]
      have hrev : p.app (op ⦋0⦌) z = iv 1 := by
        have h2 := congrArg (fun t ↦ (stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) t) hcond
        have h3 : (stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) (pOp.app (op ⦋0⦌) (SSet.opObjEquiv.symm z)) =
            SSet.opObjEquiv.symm (p.app (op ⦋0⦌) z) := by
          dsimp only [pOp]
          have hc := ConcreteCategory.congr_hom
            (NatTrans.congr_app
              (show opFunctor.map p ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
                  opFunctor.map p by rw [Iso.hom_inv_id, Category.comp_id])
              (op ⦋0⦌)) (SSet.opObjEquiv.symm z)
          exact hc
        rw [h3] at h2
        have h4 : (stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) (iv 0) =
            SSet.opObjEquiv.symm (iv 1) := by
          apply SSet.opObjEquiv.injective; apply stdSimplex.ext; intro j
          rw [SSet.stdSimplex.opIso_inv_app_hom_apply,
            SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]; rfl
        rw [h4] at h2
        exact SSet.opObjEquiv.symm.injective h2
      rw [hrev, Equiv.apply_symm_apply]
    rw [hProjC z hz1]
    have hzMem : P (SSet.HomotopyCategory.mk z.val.1) :=
      ((mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P) z.val).1 z.property) hz1
    exact hpre z.val.1 hzMem
  · intro h
    refine ⟨hd, fun e he ↦ ?_⟩
    let z : D _⦋0⦌ := ⟨(e, iv 1), (mem_fullSubcategory_obj_zero _ _).2 (fun _ ↦ he)⟩
    have hz1 : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) z) = 1 := Equiv.apply_symm_apply _ _
    have hzp : (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{u}) ⟶ D.op) ≫ pOp =
        stdSimplex.δ (1 : Fin 2) := by
      have hbase : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D) ≫ p = deltaOneOne := by
        apply SSet.yonedaEquiv.injective
        rfl
      have h1 : opFunctor.map ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ D) ≫ p) ≫
          (stdSimplex.opIso.{u} ⦋1⦌).hom = (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneZero.{u} := by
        rw [hbase, op_deltaOneOne_comp_opIso]
      rw [opFunctor.map_comp, Category.assoc] at h1
      have h2 := congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h1
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h2
      dsimp only [deltaOneZero] at h2
      rw [← stdSimplex.δ_one_eq_const] at h2
      refine Eq.trans ?_ h2
      congr 1
    let uMap : (Δ[0] : SSet.{u}) ⟶ correspondenceSourceFiber pOp :=
      pullback.lift (SSet.const (SSet.opObjEquiv.symm z)) (𝟙 Δ[0]) (by rw [Category.id_comp]; exact hzp)
    let u : (correspondenceSourceFiber pOp) _⦋0⦌ := SSet.yonedaEquiv uMap
    have hu : (correspondenceSourceInclusion pOp).app (op ⦋0⦌) u = SSet.opObjEquiv.symm z := by
      have h := congrArg SSet.yonedaEquiv (pullback.lift_fst (f := pOp) (g := stdSimplex.δ (1 : Fin 2))
        (SSet.const (SSet.opObjEquiv.symm z)) (𝟙 Δ[0]) (by rw [Category.id_comp]; exact hzp))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    have hIso := h u
    rw [hu, isIso_eHomWhiskerRight_iff_op_postWhisker fLift z, hProjC z hz1] at hIso
    exact hIso

/-! ### Section 4: Initiality in `(C₀)_{c/} = C_{c/} ×_C C₀` (HTT Remark 5.2.7.7) -/

/-- The undercategory `(C₀)_{c/} := C_{c/} ×_C C₀` of objects of `C₀ = fullSubcategory C P`
under a vertex `c` of `C`, as in HTT Remark 5.2.7.7. -/
abbrev localizationUndercategory (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory)
    (c : C _⦋0⦌) : SSet.{u} :=
  pullback
    (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (fullSubcategory C P).ι

instance localizationUndercategory_quasicategory {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (c : C _⦋0⦌) :
    (localizationUndercategory C P c).Quasicategory := by
  have : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialUndercategory (SSet.const c)
  have hInnerFst : InnerFibration (pullback.fst
      (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
      (fullSubcategory C P).ι) := by
    rw [innerFibration_iff]
    exact innerFibrations.of_isPullback
      (IsPullback.of_hasPullback
        (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
        (fullSubcategory C P).ι).flip
      ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι P))
  exact quasicategory_of_innerFibration
    (pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι)

private theorem simplicialJoinStdIso_zero_zero_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  ext i; fin_cases i; rfl

private theorem simplicialJoinStdIso_zero_zero_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  ext i; fin_cases i; rfl

/-- The vertex of `(C₀)_{f(0)/}` represented by an edge `f : Δ[1] ⟶ C` with `f(1) ∈ P`. -/
def localizationUndercategoryVertex {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    (localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))) _⦋0⦌ := by
  let c := f.app (op ⦋0⦌) (iv 0)
  let d := f.app (op ⦋0⦌) (iv 1)
  have hf0 : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const]
  have hf1 : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const]
  let uC : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ f, by
        rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inl, hf0]⟩
  let uP : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) :=
    SSet.const ⟨d, (mem_fullSubcategory_obj_zero P d).2 hd⟩
  have hcomm : uC ≫ simplicialUndercategoryProjection (SSet.const c) =
      uP ≫ (fullSubcategory C P).ι := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [uC, uP]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_zero_zero_inr, hf1,
      SSet.const_comp]
    rfl
  exact SSet.yonedaEquiv (pullback.lift uC uP hcomm)

private theorem deltaOne_hom_ext_obj_zero {X : SSet.{u}} {α β : X ⟶ (Δ[1] : SSet.{u})}
    (h : α.app (op ⦋0⦌) = β.app (op ⦋0⦌)) : α = β := by
  apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro j
  have hnat (γ : X ⟶ (Δ[1] : SSet.{u})) :
      (γ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x)) 0 =
        (γ.app (op ⦋n⦌) x) j :=
    congrArg (fun t ↦ t 0)
      (ConcreteCategory.congr_hom (γ.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) x)
  rw [← hnat α, ← hnat β, h]

/-- The unique map `Δ[1] ⋆ T ⟶ Δ[1]` restricting to `𝟙 Δ[1]` on the left factor. -/
private def deltaOneJoinConstOne (T : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) T ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from T) ≫
    (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private theorem inl_deltaOneJoinConstOne (T : SSet.{u}) :
    simplicialJoinInl (Δ[1] : SSet.{u}) T ≫ deltaOneJoinConstOne T = 𝟙 (Δ[1] : SSet.{u}) := by
  unfold deltaOneJoinConstOne
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
    simplicialJoinStdIso_inl]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1]
  rw [← stdSimplex.map_comp]
  have h : (AugmentedSimplexCategory.inl' (⦋1⦌ : SimplexCategory) ⦋0⦌ ≫
      SimplexCategory.σ (1 : Fin 2)) = 𝟙 ⦋1⦌ := by decide
  rw [h, CategoryTheory.Functor.map_id]

private theorem inr_deltaOneJoinConstOne (T : SSet.{u}) :
    simplicialJoinInr (Δ[1] : SSet.{u}) T ≫ deltaOneJoinConstOne T = SSet.const (iv 1) := by
  unfold deltaOneJoinConstOne
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr]
  have h1 : stdSimplex.map (AugmentedSimplexCategory.inr' (⦋1⦌ : SimplexCategory) ⦋0⦌) ≫
      stdSimplex.σ (1 : Fin 2) = SSet.const (iv 1) := by
    change stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = SSet.const (iv 1)
    rw [← stdSimplex.map_comp]
    have h : (AugmentedSimplexCategory.inr' (⦋1⦌ : SimplexCategory) ⦋0⦌ ≫
        SimplexCategory.σ (1 : Fin 2)) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
    rw [h]
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro j; rfl
  rw [h1, SSet.comp_const]

private theorem eq_deltaOneJoinConstOne_of_inl {T : SSet.{u}}
    (β : simplicialJoin (Δ[1] : SSet.{u}) T ⟶ Δ[1])
    (hβ : simplicialJoinInl (Δ[1] : SSet.{u}) T ≫ β = 𝟙 (Δ[1] : SSet.{u})) :
    β = deltaOneJoinConstOne T := by
  apply deltaOne_hom_ext_obj_zero
  apply ConcreteCategory.hom_ext; intro v
  rcases simplicialJoin_vertex_mem_range (Δ[1] : SSet.{u}) T v with ⟨x, rfl⟩ | ⟨t, rfl⟩
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op ⦋0⦌)) x
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (inl_deltaOneJoinConstOne T) (op ⦋0⦌)) x
    exact h1.trans h2.symm
  · have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (inr_deltaOneJoinConstOne T) (op ⦋0⦌)) t
    change (deltaOneJoinConstOne T).app (op ⦋0⦌) ((simplicialJoinInr Δ[1] T).app (op ⦋0⦌) t) =
      iv 1 at h2
    rw [h2]
    let e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[1] : SSet.{u}) T :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const (iv 1) ×ₘ SSet.const t)
    have he0 : stdSimplex.δ (1 : Fin 2) ≫ e =
        SSet.const (iv 1) ≫ simplicialJoinInl (Δ[1] : SSet.{u}) T := by
      dsimp only [e]
      rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc,
        simplicialJoinInl_naturality]
    have he1 : stdSimplex.δ (0 : Fin 2) ≫ e =
        SSet.const t ≫ simplicialJoinInr (Δ[1] : SSet.{u}) T := by
      dsimp only [e]
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc,
        simplicialJoinInr_naturality]
    let d := stdSimplex.fullyFaithful.preimage (e ≫ β)
    have hd : stdSimplex.map d = e ≫ β := stdSimplex.fullyFaithful.map_preimage (e ≫ β)
    have h0 : d.toOrderHom 0 = 1 := by
      have h' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ β = SSet.const (iv 1) := by
        rw [← Category.assoc, he0, Category.assoc, hβ, Category.comp_id]
      have h'' := ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) (iv 0)
      rw [← hd] at h''
      exact congrArg stdSimplex.obj₀Equiv h'' |>.trans (Equiv.apply_symm_apply _ _)
    have h1 : d.toOrderHom 1 =
        stdSimplex.obj₀Equiv (β.app (op ⦋0⦌) ((simplicialJoinInr Δ[1] T).app (op ⦋0⦌) t)) := by
      have h' : stdSimplex.δ (0 : Fin 2) ≫ e ≫ β =
          SSet.const t ≫ simplicialJoinInr (Δ[1] : SSet.{u}) T ≫ β := by
        rw [← Category.assoc, he1, Category.assoc]
      have h'' := ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) (iv 0)
      rw [← hd] at h''
      have hL : stdSimplex.obj₀Equiv ((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map d).app (op ⦋0⦌) (iv 0)) =
          d.toOrderHom 1 := rfl
      have hR : (((SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) ≫
            simplicialJoinInr (Δ[1] : SSet.{u}) T ≫ β).app (op ⦋0⦌) (iv 0)) =
          β.app (op ⦋0⦌) ((simplicialJoinInr (Δ[1] : SSet.{u}) T).app (op ⦋0⦌) t) := by
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
          ConcreteCategory.comp_apply]
        have hc : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T).app (op ⦋0⦌) (iv 0) = t := by
          simp [SSet.const_app]
        rw [hc]
      rw [← hL, h'', hR]
    have hle : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
    rw [h0, h1] at hle
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    exact le_antisymm (Fin.le_last _) hle

private def joinDeltaOneIso (T : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) T ≅
      simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) T) :=
  (simplicialJoinBifunctor.mapIso
    ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl T))).trans
    (simplicialJoinAssociator Δ[0] Δ[0] T)

private theorem joinDeltaOneIso_hom (T : SSet.{u}) :
    (joinDeltaOneIso T).hom =
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 T) ≫
        (simplicialJoinAssociator Δ[0] Δ[0] T).hom := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joinDeltaOneIso_inl (T : SSet.{u}) :
    simplicialJoinInl (Δ[1] : SSet.{u}) T ≫ (joinDeltaOneIso T).hom =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl Δ[0] T) := by
  rw [joinDeltaOneIso_hom, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  exact congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
    (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Δ[0] Δ[0] T)

set_option backward.isDefEq.respectTransparency false in
private theorem joinDeltaOneIso_restrict (T : SSet.{u}) :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T) ≫ (joinDeltaOneIso T).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr Δ[0] T) := by
  rw [joinDeltaOneIso_hom, ← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_comp,
    Category.id_comp]
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl Δ[0] Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_zero_zero_inl]
  rw [hδ]
  exact LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator Δ[0] Δ[0] T

private theorem joinDeltaOneIso_inr (T : SSet.{u}) :
    simplicialJoinInr (Δ[1] : SSet.{u}) T ≫ (joinDeltaOneIso T).hom =
      simplicialJoinInr Δ[0] T ≫ simplicialJoinInr Δ[0] (simplicialJoin Δ[0] T) := by
  have h1 := congrArg (simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ ·) (joinDeltaOneIso_restrict T)
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinInr_naturality] at h1
  exact h1

set_option backward.isDefEq.respectTransparency false in
private theorem joinDeltaOneIso_nat {T T' : SSet.{u}} (k : T ⟶ T') :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ k) ≫ (joinDeltaOneIso T').hom =
      (joinDeltaOneIso T).hom ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)) := by
  rw [joinDeltaOneIso_hom, joinDeltaOneIso_hom, ← Category.assoc, ← simplicialJoinBifunctor.map_comp,
    prod_comp, Category.id_comp, Category.comp_id]
  have h1 : (simplicialJoinStdIso 0 0).inv ×ₘ k =
      ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 T) ≫ (𝟙 (simplicialJoin Δ[0] Δ[0]) ×ₘ k) := by
    rw [prod_comp, Category.comp_id, Category.id_comp]
  rw [h1, simplicialJoinBifunctor.map_comp, Category.assoc]
  have hId : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      𝟙 (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
  have h2 := simplicialJoinAssociator_naturality (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) k
  rw [hId] at h2
  have h3 := congrArg (simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 T) ≫ ·) h2
  rw [Category.assoc]
  exact h3

private theorem deltaOneJoinConstOne_nat {T T' : SSet.{u}} (k : T ⟶ T') :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ k) ≫ deltaOneJoinConstOne T' =
      deltaOneJoinConstOne T := by
  apply eq_deltaOneJoinConstOne_of_inl
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, inl_deltaOneJoinConstOne]

private theorem localizationUndercategoryVertex_fst {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    (SSet.const (localizationUndercategoryVertex P f hd) :
        (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))) ≫
      pullback.fst (simplicialUndercategoryProjection
        (SSet.const (f.app (op ⦋0⦌) (iv 0)) : (Δ[0] : SSet.{u}) ⟶ C)) (fullSubcategory C P).ι =
      (simplicialUndercategoryHomEquiv (SSet.const (f.app (op ⦋0⦌) (iv 0))) Δ[0]).symm
        ⟨(simplicialJoinStdIso 0 0).hom ≫ f, by
          rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inl]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const,
            SSet.yonedaEquiv_const]⟩ := by
  have hconst : (SSet.const (localizationUndercategoryVertex P f hd) :
      (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))) =
      SSet.yonedaEquiv.symm (localizationUndercategoryVertex P f hd) :=
    (SSet.yonedaEquiv_symm_zero _).symm
  rw [hconst]
  dsimp only [localizationUndercategoryVertex]
  rw [Equiv.symm_apply_apply, pullback.lift_fst]

private theorem relativeUndercategory_proj_eq {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) {T : SSet.{u}}
    (x : T ⟶ relativeSimplicialUndercategory (stdSimplex.δ (1 : Fin 2))
      (liftLocalizationEdge P f hd) (localizationCorrespondenceProj C P)) :
    (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ liftLocalizationEdge P f hd) T
        (x ≫ pullback.fst _ _)).val ≫ localizationCorrespondenceProj C P =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T) ≫ deltaOneJoinConstOne T := by
  let fLift := liftLocalizationEdge P f hd
  let p := localizationCorrespondenceProj C P
  have hpb := congrArg (fun m ↦ (simplicialUndercategoryHomEquiv _ T (x ≫ m)).val)
    (pullback.condition
      (f := simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p)
        (stdSimplex.δ (1 : Fin 2) ≫ fLift) (𝟙 Δ[0]) p (by simp))
      (g := simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p)
        (fLift ≫ p) (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[1]) (by simp)))
  simp only [← Category.assoc] at hpb
  rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at hpb
  have hIdT : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 T) =
      𝟙 (simplicialJoin (Δ[0] : SSet.{u}) T) := simplicialJoinBifunctor.map_id _
  rw [hIdT, Category.id_comp] at hpb
  have hpb' : (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ fLift) T
        (x ≫ pullback.fst _ _)).val ≫ p =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T) ≫
        (simplicialUndercategoryHomEquiv (fLift ≫ p) T (x ≫ pullback.snd _ _)).val := by
    simpa only [Category.comp_id] using hpb
  rw [hpb']
  congr 1
  apply eq_deltaOneJoinConstOne_of_inl
  have hp := (simplicialUndercategoryHomEquiv (fLift ≫ p) T (x ≫ pullback.snd _ _)).property
  exact hp.trans (liftLocalizationEdge_proj P f hd)

private def localizationCodomainToU {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    relativeSimplicialUndercategory (stdSimplex.δ (1 : Fin 2))
        (liftLocalizationEdge P f hd) (localizationCorrespondenceProj C P) ⟶
      localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0)) := by
  let c := f.app (op ⦋0⦌) (iv 0)
  let fLift := liftLocalizationEdge P f hd
  let p := localizationCorrespondenceProj C P
  let R := relativeSimplicialUndercategory (stdSimplex.δ (1 : Fin 2)) fLift p
  let rFst := pullback.fst
    (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p)
      (stdSimplex.δ (1 : Fin 2) ≫ fLift) (𝟙 Δ[0]) p (by simp))
    (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p)
      (fLift ≫ p) (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[1]) (by simp))
  let α := (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ fLift) R rFst).val
  have hα_inl : simplicialJoinInl (Δ[0] : SSet.{u}) R ≫ α = stdSimplex.δ (1 : Fin 2) ≫ fLift :=
    (simplicialUndercategoryHomEquiv _ R rFst).property
  have hf0 : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const]
  let toUndC : R ⟶ simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialUndercategoryHomEquiv (SSet.const c) R).symm
      ⟨α ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1], by
        rw [← Category.assoc, hα_inl, Category.assoc, liftLocalizationEdge_ι_assoc,
          CartesianMonoidalCategory.lift_fst, hf0]⟩
  have hRangeP : Subcomplex.range (toUndC ≫ simplicialUndercategoryProjection (SSet.const c)) ≤
      fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro r
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [toUndC]
    rw [Equiv.apply_symm_apply]
    have hαp : α ≫ p = simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 R) ≫
        deltaOneJoinConstOne R := by
      simpa only [Category.id_comp] using relativeUndercategory_proj_eq P f hd (𝟙 R)
    have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) R ≫ α ≫ p = SSet.const (iv 1) := by
      rw [hαp, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        inr_deltaOneJoinConstOne]
    have hmem := (mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P) _).1
      ((simplicialJoinInr (Δ[0] : SSet.{u}) R ≫ α).app (op ⦋0⦌) r).property
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) r
    change (((simplicialJoinInr (Δ[0] : SSet.{u}) R ≫ α).app (op ⦋0⦌) r).val).2 = iv 1 at h2
    have hp' := hmem (by
      change stdSimplex.obj₀Equiv
          (((simplicialJoinInr (Δ[0] : SSet.{u}) R ≫ α).app (op ⦋0⦌) r).val).2 = 1
      rw [h2, Equiv.apply_symm_apply])
    exact hp'
  exact pullback.lift toUndC (Subcomplex.lift _ hRangeP) (by rw [Subcomplex.lift_ι])

private theorem localizationCodomainToU_fst_homEquiv {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    (simplicialUndercategoryHomEquiv
        (SSet.const (f.app (op ⦋0⦌) (iv 0)) : (Δ[0] : SSet.{u}) ⟶ C) _
        (localizationCodomainToU P f hd ≫
          pullback.fst (simplicialUndercategoryProjection _) (fullSubcategory C P).ι)).val =
      (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ liftLocalizationEdge P f hd) _
          (pullback.fst _ _)).val ≫
        (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1] := by
  unfold localizationCodomainToU
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

private def localizationUToCodomain {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0)) ⟶
      relativeSimplicialUndercategory (stdSimplex.δ (1 : Fin 2))
        (liftLocalizationEdge P f hd) (localizationCorrespondenceProj C P) := by
  let c := f.app (op ⦋0⦌) (iv 0)
  let fLift := liftLocalizationEdge P f hd
  let p := localizationCorrespondenceProj C P
  let U := localizationUndercategory C P c
  let uFst := pullback.fst
    (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (fullSubcategory C P).ι
  let uSnd := pullback.snd
    (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (fullSubcategory C P).ι
  let βC := (simplicialUndercategoryHomEquiv (SSet.const c) U uFst).val
  let βI := simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 U) ≫
    deltaOneJoinConstOne U
  have hf0 : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const]
  have hRangeD : Subcomplex.range (lift βC βI) ≤ localizationCorrespondenceSubcomplex C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hfst : ((lift βC βI).app (op ⦋0⦌) v).1 = βC.app (op ⦋0⦌) v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst βC βI) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
    have hsnd : ((lift βC βI).app (op ⦋0⦌) v).2 = βI.app (op ⦋0⦌) v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd βC βI) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
    change stdSimplex.obj₀Equiv ((lift βC βI).app (op ⦋0⦌) v).2 = 1 →
      P (SSet.HomotopyCategory.mk ((lift βC βI).app (op ⦋0⦌) v).1)
    rw [hfst, hsnd]
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) U v with ⟨x, rfl⟩ | ⟨u, rfl⟩
    · have h0 : simplicialJoinInl (Δ[0] : SSet.{u}) U ≫ βI = stdSimplex.δ (1 : Fin 2) := by
        dsimp only [βI]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          inl_deltaOneJoinConstOne, Category.comp_id]
      have h0' := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) x
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.δ_one_eq_const] at h0'
      intro h1
      rw [h0'] at h1
      change stdSimplex.obj₀Equiv (iv 0) = 1 at h1
      rw [Equiv.apply_symm_apply] at h1
      exact absurd h1 (by decide)
    · intro _
      have hpr : simplicialJoinInr (Δ[0] : SSet.{u}) U ≫ βC = uSnd ≫ (fullSubcategory C P).ι := by
        rw [← simplicialUndercategoryProjection_homEquiv]
        exact pullback.condition
      have hpr' := ConcreteCategory.congr_hom (NatTrans.congr_app hpr (op ⦋0⦌)) u
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hpr'
      rw [hpr']
      exact (mem_fullSubcategory_obj_zero P _).1 (uSnd.app (op ⦋0⦌) u).property
  let toD : U ⟶ simplicialUndercategory (stdSimplex.δ (1 : Fin 2) ≫ fLift) :=
    (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ fLift) U).symm
      ⟨Subcomplex.lift (lift βC βI) hRangeD, by
        apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
        rw [Category.assoc, Subcomplex.lift_ι]
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [fLift]
          rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
            (simplicialUndercategoryHomEquiv _ U uFst).property,
            Category.assoc (stdSimplex.δ (1 : Fin 2)), Category.assoc,
            liftLocalizationEdge_ι, CartesianMonoidalCategory.lift_fst, hf0]
        · dsimp only [fLift]
          rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
          dsimp only [βI]
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
            inl_deltaOneJoinConstOne, Category.comp_id,
            Category.assoc (stdSimplex.δ (1 : Fin 2)), Category.assoc,
            liftLocalizationEdge_ι, CartesianMonoidalCategory.lift_snd, Category.comp_id]⟩
  let toI : U ⟶ simplicialUndercategory (fLift ≫ p) :=
    (simplicialUndercategoryHomEquiv (fLift ≫ p) U).symm
      ⟨deltaOneJoinConstOne U, by rw [inl_deltaOneJoinConstOne, liftLocalizationEdge_proj]⟩
  refine pullback.lift toD toI ?_
  apply (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p) U).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
  dsimp only [toD, toI]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hIdU : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 U) =
      𝟙 (simplicialJoin (Δ[0] : SSet.{u}) U) := simplicialJoinBifunctor.map_id _
  dsimp only [p]
  rw [hIdU, Category.id_comp, Category.comp_id, localizationCorrespondenceProj, ← Category.assoc,
    Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]

private def localizationCodomainIso {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    relativeSimplicialUndercategory (stdSimplex.δ (1 : Fin 2))
        (liftLocalizationEdge P f hd) (localizationCorrespondenceProj C P) ≅
      localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0)) where
  hom := localizationCodomainToU P f hd
  inv := localizationUToCodomain P f hd
  hom_inv_id := by
    let fLift := liftLocalizationEdge P f hd
    let p := localizationCorrespondenceProj C P
    let R := relativeSimplicialUndercategory (stdSimplex.δ (1 : Fin 2)) fLift p
    let U := localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ fLift) R).injective
      apply Subtype.ext
      rw [Category.id_comp, Category.assoc]
      unfold localizationUToCodomain
      rw [pullback.lift_fst, simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
      rw [Category.assoc, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          ← simplicialUndercategoryHomEquiv_naturality, localizationCodomainToU_fst_homEquiv,
          Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          ← simplicialJoinBifunctor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
        have h1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ localizationCodomainToU P f hd) ≫
            deltaOneJoinConstOne U =
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 R) ≫
            deltaOneJoinConstOne R := by
          rw [← deltaOneJoinConstOne_nat (localizationCodomainToU P f hd), ← Category.assoc,
            ← simplicialJoinBifunctor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
        rw [h1]
        have hr := relativeUndercategory_proj_eq P f hd (𝟙 R)
        rw [Category.id_comp] at hr
        change _ = (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ fLift) R
          (pullback.fst _ _)).val ≫ localizationCorrespondenceProj C P
        exact hr.symm
    · apply (simplicialUndercategoryHomEquiv (fLift ≫ p) R).injective
      apply Subtype.ext
      rw [Category.id_comp, Category.assoc]
      unfold localizationUToCodomain
      rw [pullback.lift_snd, simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        deltaOneJoinConstOne_nat]
      symm
      apply eq_deltaOneJoinConstOne_of_inl
      have hp := (simplicialUndercategoryHomEquiv (fLift ≫ p) R
        (pullback.snd
          (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p)
            (stdSimplex.δ (1 : Fin 2) ≫ fLift) (𝟙 Δ[0]) p (by simp))
          (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ fLift ≫ p)
            (fLift ≫ p) (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[1]) (by simp)))).property
      exact hp.trans (liftLocalizationEdge_proj P f hd)
  inv_hom_id := by
    let c := f.app (op ⦋0⦌) (iv 0)
    let U := localizationUndercategory C P c
    have hfst : localizationUToCodomain P f hd ≫ localizationCodomainToU P f hd ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι =
        pullback.fst _ _ := by
      apply (simplicialUndercategoryHomEquiv (SSet.const c) U).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, localizationCodomainToU_fst_homEquiv,
        ← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
      unfold localizationUToCodomain
      rw [pullback.lift_fst, Equiv.apply_symm_apply, Subcomplex.lift_ι_assoc,
        CartesianMonoidalCategory.lift_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, hfst, Category.id_comp]
    · apply (cancel_mono (fullSubcategory C P).ι).1
      rw [Category.assoc, Category.id_comp, ← pullback.condition, ← Category.assoc,
        Category.assoc (localizationUToCodomain P f hd), hfst, pullback.condition]

private def localizationDomainToLU {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    simplicialUndercategory (liftLocalizationEdge P f hd) ⟶
      simplicialUndercategory (SSet.const (localizationUndercategoryVertex P f hd) :
        (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))) := by
  let c := f.app (op ⦋0⦌) (iv 0)
  let d := f.app (op ⦋0⦌) (iv 1)
  let fLift := liftLocalizationEdge P f hd
  let p := localizationCorrespondenceProj C P
  let U := localizationUndercategory C P c
  let fU := localizationUndercategoryVertex P f hd
  let L := simplicialUndercategory fLift
  have hf0 : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const]
  have hf1 : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const]
  let γ := (simplicialUndercategoryHomEquiv fLift L (𝟙 L)).val
  have hγ_inl : simplicialJoinInl (Δ[1] : SSet.{u}) L ≫ γ = fLift :=
    (simplicialUndercategoryHomEquiv fLift L (𝟙 L)).property
  have hγ_p : γ ≫ p = deltaOneJoinConstOne L := by
    apply eq_deltaOneJoinConstOne_of_inl
    rw [← Category.assoc, hγ_inl, liftLocalizationEdge_proj]
  let toUndC : simplicialJoin (Δ[0] : SSet.{u}) L ⟶
      simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialUndercategoryHomEquiv (SSet.const c) (simplicialJoin (Δ[0] : SSet.{u}) L)).symm
      ⟨(joinDeltaOneIso L).inv ≫ γ ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1], by
        have h1 : simplicialJoinInl Δ[0] (simplicialJoin Δ[0] L) ≫ (joinDeltaOneIso L).inv =
            stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl Δ[1] L := by
          rw [Iso.comp_inv_eq, Category.assoc, joinDeltaOneIso_inl, ← Category.assoc]
          have h2 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
              simplicialJoinInl Δ[0] Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_zero_zero_inl]
          rw [h2, simplicialJoinInl_naturality, Category.id_comp]
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (simplicialJoinInl Δ[1] L),
          hγ_inl, liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_fst, hf0]⟩
  have hRangeP : Subcomplex.range (toUndC ≫ simplicialUndercategoryProjection (SSet.const c)) ≤
      fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [toUndC]
    rw [Equiv.apply_symm_apply]
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) L v with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · have h0 : simplicialJoinInl (Δ[0] : SSet.{u}) L ≫
          simplicialJoinInr Δ[0] (simplicialJoin Δ[0] L) ≫ (joinDeltaOneIso L).inv =
          stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u}) L := by
        rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, joinDeltaOneIso_inl, ← Category.assoc]
        have h2 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr Δ[0] Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_zero_zero_inr]
        rw [h2, simplicialJoinInr_naturality]
      have h0' := congrArg (· ≫ γ ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]) h0
      simp only [Category.assoc] at h0'
      rw [← Category.assoc (simplicialJoinInl Δ[1] L) γ, hγ_inl, liftLocalizationEdge_ι_assoc,
        CartesianMonoidalCategory.lift_fst, hf1] at h0'
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app h0' (op ⦋0⦌)) x
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hpt
      change P (SSet.HomotopyCategory.mk ((simplicialJoinInr Δ[0] (simplicialJoin Δ[0] L) ≫
          (joinDeltaOneIso L).inv ≫ γ ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]).app
        (op ⦋0⦌) ((simplicialJoinInl Δ[0] L).app (op ⦋0⦌) x)))
      rw [hpt]
      have hcd : (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C).app (op ⦋0⦌) x = d := by
        have h1 : x = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.ext; intro i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [h1]
        exact SSet.yonedaEquiv_const d
      rw [hcd]
      exact hd
    · have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) L ≫
          simplicialJoinInr Δ[0] (simplicialJoin Δ[0] L) ≫ (joinDeltaOneIso L).inv =
          simplicialJoinInr (Δ[1] : SSet.{u}) L := by
        rw [← Category.assoc, Iso.comp_inv_eq, joinDeltaOneIso_inr]
      have h1' := congrArg (· ≫ γ) h1
      simp only [Category.assoc] at h1'
      have hmem := (mem_fullSubcategory_obj_zero (localizationSubcomplexProp C P) _).1
        ((simplicialJoinInr (Δ[1] : SSet.{u}) L ≫ γ).app (op ⦋0⦌) l).property
      have h2 : simplicialJoinInr (Δ[1] : SSet.{u}) L ≫ γ ≫ p = SSet.const (iv 1) := by
        rw [hγ_p, inr_deltaOneJoinConstOne]
      have h2' := ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋0⦌)) l
      change (((simplicialJoinInr (Δ[1] : SSet.{u}) L ≫ γ).app (op ⦋0⦌) l).val).2 = iv 1 at h2'
      have hp' := hmem (by
        change stdSimplex.obj₀Equiv
            (((simplicialJoinInr (Δ[1] : SSet.{u}) L ≫ γ).app (op ⦋0⦌) l).val).2 = 1
        rw [h2', Equiv.apply_symm_apply])
      have hpt := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (congrArg (· ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]) h1')
          (op ⦋0⦌)) l
      simp only [Category.assoc] at hpt
      change P (SSet.HomotopyCategory.mk ((simplicialJoinInr Δ[0] (simplicialJoin Δ[0] L) ≫
          (joinDeltaOneIso L).inv ≫ γ ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1]).app
        (op ⦋0⦌) ((simplicialJoinInr Δ[0] L).app (op ⦋0⦌) l)))
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hpt
      rw [hpt]
      exact hp'
  let toU : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ U :=
    pullback.lift toUndC (Subcomplex.lift _ hRangeP) (by rw [Subcomplex.lift_ι])
  have hToU_fst : simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ toU ≫
      pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι =
      (SSet.const fU : (Δ[0] : SSet.{u}) ⟶ U) ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι := by
    rw [pullback.lift_fst, localizationUndercategoryVertex_fst]
    apply (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [toUndC]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc]
    have h1 : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInl Δ[0] L) ≫ (joinDeltaOneIso L).inv =
        (simplicialJoinStdIso 0 0).hom ≫ simplicialJoinInl Δ[1] L := by
      rw [Iso.comp_inv_eq, Category.assoc, joinDeltaOneIso_inl, Iso.hom_inv_id_assoc]
    rw [h1, Category.assoc, ← Category.assoc (simplicialJoinInl Δ[1] L) γ, hγ_inl,
      liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_fst]
  refine (simplicialUndercategoryHomEquiv (SSet.const fU) L).symm ⟨toU, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hToU_fst]
  · apply (cancel_mono (fullSubcategory C P).ι).1
    have h := congrArg (· ≫ simplicialUndercategoryProjection (SSet.const c)) hToU_fst
    simpa only [Category.assoc, pullback.condition] using h

private theorem localizationDomainToLU_homEquiv_fst {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    (simplicialUndercategoryHomEquiv (SSet.const (f.app (op ⦋0⦌) (iv 0))) _
        ((simplicialUndercategoryHomEquiv (SSet.const (localizationUndercategoryVertex P f hd)) _
            (localizationDomainToLU P f hd)).val ≫
          pullback.fst (simplicialUndercategoryProjection _) (fullSubcategory C P).ι)).val =
      (joinDeltaOneIso _).inv ≫
        (simplicialUndercategoryHomEquiv (liftLocalizationEdge P f hd) _ (𝟙 _)).val ≫
        (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1] := by
  unfold localizationDomainToLU
  rw [Equiv.apply_symm_apply, pullback.lift_fst, Equiv.apply_symm_apply]

private def localizationLUToDomain {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    simplicialUndercategory (SSet.const (localizationUndercategoryVertex P f hd) :
        (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))) ⟶
      simplicialUndercategory (liftLocalizationEdge P f hd) := by
  let c := f.app (op ⦋0⦌) (iv 0)
  let fLift := liftLocalizationEdge P f hd
  let U := localizationUndercategory C P c
  let fU := localizationUndercategoryVertex P f hd
  let LU := simplicialUndercategory (SSet.const fU : (Δ[0] : SSet.{u}) ⟶ U)
  let δ := (simplicialUndercategoryHomEquiv (SSet.const fU) LU (𝟙 LU)).val
  have hδ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) LU ≫ δ = SSet.const fU :=
    (simplicialUndercategoryHomEquiv (SSet.const fU) LU (𝟙 LU)).property
  let δC := (simplicialUndercategoryHomEquiv (SSet.const c) (simplicialJoin Δ[0] LU)
    (δ ≫ pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι)).val
  let γC : simplicialJoin (Δ[1] : SSet.{u}) LU ⟶ C := (joinDeltaOneIso LU).hom ≫ δC
  let γI : simplicialJoin (Δ[1] : SSet.{u}) LU ⟶ Δ[1] := deltaOneJoinConstOne LU
  have hγC_inl : simplicialJoinInl (Δ[1] : SSet.{u}) LU ≫ γC = f := by
    dsimp only [γC]
    rw [← Category.assoc, joinDeltaOneIso_inl, Category.assoc,
      ← simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, hδ_inl,
      localizationUndercategoryVertex_fst, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hRangeD : Subcomplex.range (lift γC γI) ≤ localizationCorrespondenceSubcomplex C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hfst : ((lift γC γI).app (op ⦋0⦌) v).1 = γC.app (op ⦋0⦌) v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst γC γI) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
    have hsnd : ((lift γC γI).app (op ⦋0⦌) v).2 = γI.app (op ⦋0⦌) v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd γC γI) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
    change stdSimplex.obj₀Equiv ((lift γC γI).app (op ⦋0⦌) v).2 = 1 →
      P (SSet.HomotopyCategory.mk ((lift γC γI).app (op ⦋0⦌) v).1)
    rw [hfst, hsnd]
    rcases simplicialJoin_vertex_mem_range (Δ[1] : SSet.{u}) LU v with ⟨x, rfl⟩ | ⟨u, rfl⟩
    · have h0 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (inl_deltaOneJoinConstOne LU) (op ⦋0⦌)) x
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h0
      intro hx1
      have hx' : x = iv 1 := by
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        rwa [h0] at hx1
      subst hx'
      have hf' := ConcreteCategory.congr_hom (NatTrans.congr_app hγC_inl (op ⦋0⦌)) (iv 1)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hf'
      rw [hf']
      exact hd
    · intro _
      have hγC_inr : simplicialJoinInr (Δ[1] : SSet.{u}) LU ≫ γC =
          simplicialJoinInr (Δ[0] : SSet.{u}) LU ≫ δ ≫
            pullback.snd (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι ≫
            (fullSubcategory C P).ι := by
        dsimp only [γC]
        rw [← Category.assoc, joinDeltaOneIso_inr, Category.assoc,
          ← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition]
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hγC_inr (op ⦋0⦌)) u
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hpt
      rw [hpt]
      exact (mem_fullSubcategory_obj_zero P _).1
        ((simplicialJoinInr (Δ[0] : SSet.{u}) LU ≫ δ ≫ pullback.snd _ _).app (op ⦋0⦌) u).property
  refine (simplicialUndercategoryHomEquiv fLift LU).symm ⟨Subcomplex.lift (lift γC γI) hRangeD, ?_⟩
  apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, liftLocalizationEdge_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hγC_inl,
      CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, inl_deltaOneJoinConstOne,
      CartesianMonoidalCategory.lift_snd]

private theorem localizationLUToDomain_homEquiv_fst {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    (simplicialUndercategoryHomEquiv (liftLocalizationEdge P f hd) _
        (localizationLUToDomain P f hd)).val ≫
      (localizationCorrespondenceSubcomplex C P).ι ≫ fst C Δ[1] =
      (joinDeltaOneIso _).hom ≫
        (simplicialUndercategoryHomEquiv (SSet.const (f.app (op ⦋0⦌) (iv 0))) _
          ((simplicialUndercategoryHomEquiv (SSet.const (localizationUndercategoryVertex P f hd)) _
              (𝟙 _)).val ≫
            pullback.fst (simplicialUndercategoryProjection _) (fullSubcategory C P).ι)).val := by
  unfold localizationLUToDomain
  rw [Equiv.apply_symm_apply, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst]

private def localizationDomainIso {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    simplicialUndercategory (liftLocalizationEdge P f hd) ≅
      simplicialUndercategory (SSet.const (localizationUndercategoryVertex P f hd) :
        (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0))) where
  hom := localizationDomainToLU P f hd
  inv := localizationLUToDomain P f hd
  hom_inv_id := by
    let fLift := liftLocalizationEdge P f hd
    let p := localizationCorrespondenceProj C P
    let L := simplicialUndercategory fLift
    apply (simplicialUndercategoryHomEquiv fLift L).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
    rw [Category.assoc]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, localizationLUToDomain_homEquiv_fst, ← Category.assoc,
        joinDeltaOneIso_nat, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality,
        ← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
        localizationDomainToLU_homEquiv_fst, Iso.hom_inv_id_assoc, Category.assoc]
    · have h1 : (simplicialUndercategoryHomEquiv fLift _ (localizationLUToDomain P f hd)).val ≫
          (localizationCorrespondenceSubcomplex C P).ι ≫ snd C Δ[1] = deltaOneJoinConstOne _ := by
        unfold localizationLUToDomain
        rw [Equiv.apply_symm_apply, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_snd]
      rw [Category.assoc, Category.assoc, h1, deltaOneJoinConstOne_nat]
      symm
      apply eq_deltaOneJoinConstOne_of_inl
      rw [← Category.assoc, ← Category.assoc (simplicialJoinInl Δ[1] L),
        (simplicialUndercategoryHomEquiv fLift L (𝟙 L)).property]
      exact liftLocalizationEdge_proj P f hd
  inv_hom_id := by
    let c := f.app (op ⦋0⦌) (iv 0)
    let U := localizationUndercategory C P c
    let fU := localizationUndercategoryVertex P f hd
    let LU := simplicialUndercategory (SSet.const fU : (Δ[0] : SSet.{u}) ⟶ U)
    apply (simplicialUndercategoryHomEquiv (SSet.const fU) LU).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    have hfst : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ localizationLUToDomain P f hd) ≫
        (simplicialUndercategoryHomEquiv (SSet.const fU) _ (localizationDomainToLU P f hd)).val ≫
          pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι =
        (simplicialUndercategoryHomEquiv (SSet.const fU) LU (𝟙 LU)).val ≫
          pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι := by
      apply (simplicialUndercategoryHomEquiv (SSet.const c) (simplicialJoin Δ[0] LU)).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, localizationDomainToLU_homEquiv_fst,
        ← Category.assoc]
      have h1 : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ
            simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ localizationLUToDomain P f hd)) ≫
          (joinDeltaOneIso _).inv =
          (joinDeltaOneIso LU).inv ≫
            simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ localizationLUToDomain P f hd) := by
        rw [Iso.comp_inv_eq, Category.assoc, joinDeltaOneIso_nat, Iso.inv_hom_id_assoc]
      rw [h1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
        localizationLUToDomain_homEquiv_fst, Iso.inv_hom_id_assoc]
    apply pullback.hom_ext
    · rw [Category.assoc, hfst]
    · apply (cancel_mono (fullSubcategory C P).ι).1
      have h := congrArg (· ≫ simplicialUndercategoryProjection (SSet.const c)) hfst
      simpa only [Category.assoc, pullback.condition] using h

/-- The relative undercategory comparison for `liftLocalizationEdge P f hd` is isomorphic (as an
arrow in `SSet`) to the undercategory projection `(C₀)_{f(0)/}_{f/} ⟶ (C₀)_{f(0)/}`. -/
private def localizationRelativeComparisonArrowIso {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    Arrow.mk (simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2))
        (liftLocalizationEdge P f hd) (localizationCorrespondenceProj C P)) ≅
      Arrow.mk (simplicialUndercategoryProjection
        (SSet.const (localizationUndercategoryVertex P f hd) :
          (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0)))) := by
  let c := f.app (op ⦋0⦌) (iv 0)
  let fLift := liftLocalizationEdge P f hd
  let p := localizationCorrespondenceProj C P
  let L := simplicialUndercategory fLift
  let U := localizationUndercategory C P c
  let fU := localizationUndercategoryVertex P f hd
  refine Arrow.isoMk (localizationDomainIso P f hd) (localizationCodomainIso P f hd) ?_
  have hSqFst : simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2)) fLift p ≫
      localizationCodomainToU P f hd ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι =
      localizationDomainToLU P f hd ≫
        simplicialUndercategoryProjection (SSet.const fU : (Δ[0] : SSet.{u}) ⟶ U) ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (fullSubcategory C P).ι := by
    apply (simplicialUndercategoryHomEquiv (SSet.const c) L).injective
    apply Subtype.ext
    rw [← Category.assoc (localizationDomainToLU P f hd), simplicialUndercategoryProjection_homEquiv,
      Category.assoc, simplicialUndercategoryHomEquiv_naturality,
      localizationCodomainToU_fst_homEquiv, simplicialUndercategoryHomEquiv_naturality,
      localizationDomainToLU_homEquiv_fst, ← Category.assoc, ← Category.assoc,
      ← joinDeltaOneIso_restrict, Category.assoc (simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 L)),
      Iso.hom_inv_id_assoc]
    have hfst := simplicialUndercategoryRelativeComparison_fst (stdSimplex.δ (1 : Fin 2)) fLift p
    rw [← simplicialUndercategoryHomEquiv_naturality, hfst,
      ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change, Category.comp_id, Category.assoc, Category.assoc]
  apply pullback.hom_ext
  · change (localizationDomainToLU P f hd ≫
        simplicialUndercategoryProjection (SSet.const fU : (Δ[0] : SSet.{u}) ⟶ U)) ≫
        pullback.fst _ _ =
      (simplicialUndercategoryRelativeComparison _ fLift p ≫ localizationCodomainToU P f hd) ≫
        pullback.fst _ _
    simp only [Category.assoc]
    exact hSqFst.symm
  · apply (cancel_mono (fullSubcategory C P).ι).1
    change ((localizationDomainToLU P f hd ≫
        simplicialUndercategoryProjection (SSet.const fU : (Δ[0] : SSet.{u}) ⟶ U)) ≫
        pullback.snd _ _) ≫ (fullSubcategory C P).ι =
      ((simplicialUndercategoryRelativeComparison _ fLift p ≫ localizationCodomainToU P f hd) ≫
        pullback.snd _ _) ≫ (fullSubcategory C P).ι
    simp only [Category.assoc, ← pullback.condition]
    rw [← Category.assoc (localizationDomainToLU P f hd),
      ← Category.assoc (simplicialUndercategoryRelativeComparison _ _ _),
      ← Category.assoc _ (pullback.fst _ _), ← Category.assoc _ (pullback.fst _ _)]
    congr 1
    simpa only [Category.assoc] using hSqFst.symm

/-- `liftLocalizationEdge P f hd` is `p`-coCartesian if and only if `f` is a strongly initial
object of `(C₀)_{f(0)/}`. -/
theorem isCocartesianEdge_liftLocalizationEdge_iff_isInitial {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    IsCocartesianEdge (localizationCorrespondenceProj C P) (liftLocalizationEdge P f hd) ↔
      IsInitial (localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0)))
        (localizationUndercategoryVertex P f hd) := by
  rw [isCocartesianEdge_iff_shared,
    isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  change (monomorphisms SSet.{u}).rlp
      (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison
        (stdSimplex.δ (1 : Fin 2)) (liftLocalizationEdge P f hd) (localizationCorrespondenceProj C P)) ↔ _
  rw [← trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared]
  exact trivialKanFibrations.arrow_mk_iso_iff (localizationRelativeComparisonArrowIso P f hd)

/-- **HTT Remark 5.2.7.7 (strong initiality)**: a morphism `f : c → d` with `d ∈ C₀` exhibits `d`
as a `C₀`-localization of `c` if and only if it is strongly initial in `(C₀)_{c/} = C_{c/} ×_C C₀`. -/
theorem isLocalizationMorphism_iff_isInitial {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    IsLocalizationMorphism P f ↔
      IsInitial (localizationUndercategory C P (f.app (op ⦋0⦌) (iv 0)))
        (localizationUndercategoryVertex P f hd) :=
  (isLocalizationMorphism_iff_isCocartesianEdge P f hd).trans
    (isCocartesianEdge_liftLocalizationEdge_iff_isInitial P f hd)

/-- **HTT Remark 5.2.7.7 (H-initiality)**: a morphism `f : c → d` with `d ∈ C₀` exhibits `d` as a
`C₀`-localization of `c` if and only if it is an initial object of `(C₀)_{c/} = C_{c/} ×_C C₀`. -/
theorem isLocalizationMorphism_iff_isHInitial {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) :
    IsLocalizationMorphism P f ↔
      SimplicialMap.IsHInitial (localizationUndercategoryVertex P f hd) :=
  (isLocalizationMorphism_iff_isInitial P f hd).trans
    (SimplicialMap.isHInitial_iff_isInitial _).symm

open SSet.modelCategoryQuillen in
/-- **HTT Remark 5.2.7.7 (uniqueness)**: the full subcategory of `(C₀)_{c/} = C_{c/} ×_C C₀`
spanned by the `C₀`-localizations of `c` (i.e. the initial objects of `(C₀)_{c/}`) is either empty
or a contractible Kan complex. -/
theorem fullSubcategory_localizationMorphisms_eq_bot_or_contractibleKan {C : SSet.{u}}
    [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory) (c : C _⦋0⦌) :
    fullSubcategory (localizationUndercategory C P c) (hInitial _) = ⊥ ∨
      (SSet.KanComplex (fullSubcategory (localizationUndercategory C P c) (hInitial _) : SSet.{u}) ∧
        trivialKanFibrations
          (terminal.from
            (fullSubcategory (localizationUndercategory C P c) (hInitial _) : SSet.{u}))) := by
  let U := localizationUndercategory C P c
  let A : U.Subcomplex := fullSubcategory U (hInitial U)
  have hOp : A.op = LeanFormalizations.Quasicategories.finalVertices U.op := by
    ext d x
    constructor
    · intro h v
      exact (SimplicialMap.isHInitial_iff_isInitial _).1 (h (SimplexCategory.rev.map v))
    · intro h v
      rw [← SimplexCategory.rev_map_rev_map v]
      exact (SimplicialMap.isHInitial_iff_isInitial _).2 (h (SimplexCategory.rev.map v))
  by_cases h : ∃ x : U _⦋0⦌, IsInitial U x
  · right
    obtain ⟨hKan, hfib⟩ :=
      (LeanFormalizations.Quasicategories.finalVertices_eq_bot_or_contractibleKan U.op).resolve_left
        fun h' ↦ (LeanFormalizations.Quasicategories.finalVertices_eq_bot_iff U.op).1 h' h
    rw [← hOp] at hKan hfib
    have : SSet.KanComplex (A : SSet.{u}).op := hKan
    let e : Arrow.mk (SSet.opFunctor.map (terminal.from (A : SSet.{u}))) ≅
        Arrow.mk (terminal.from (A.op : SSet.{u})) :=
      Arrow.isoMk (Iso.refl _) ((terminalIsTerminal.isTerminalObj
        SSet.opEquivalence.{u}.functor).uniqueUpToIso terminalIsTerminal) (terminal.hom_ext _ _)
    rw [← (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e,
      LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff, SSet.rlp_monomorphisms] at hfib
    exact ⟨HomotopicalAlgebra.isFibrant_of_fibration (Y := (A : SSet.{u}).op.op)
      (SSet.opFunctorCompOpFunctorIso.app (A : SSet.{u})).inv, hfib⟩
  · left
    have hBotOp : A.op = ⊥ :=
      hOp.trans ((LeanFormalizations.Quasicategories.finalVertices_eq_bot_iff U.op).2 h)
    ext d x
    exact Set.ext_iff.1 (congrArg (fun B : U.op.Subcomplex ↦ B.obj d) hBotOp) x

/-! ### Section 5: Reflective subcategories (HTT Proposition 5.2.7.8 & Remark 5.2.7.9) -/

/-- **HTT Remark 5.2.7.9**: a full subcategory `C₀ = fullSubcategory C P ⊆ C` is *reflective*
if its inclusion admits a left adjoint `L : C ⟶ C₀`. -/
@[expose]
def IsReflectiveSubcategory {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∃ L : C ⟶ (fullSubcategory C P : SSet.{u}), IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι

private theorem intervalEdge_eq_id_or_const' (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    g = 𝟙 _ ∨ ∃ i : Fin 2, g = SSet.const (iv i) := by
  let d := stdSimplex.fullyFaithful.preimage g
  have hd : stdSimplex.map d = g := stdSimplex.fullyFaithful.map_preimage g
  have hFin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hm : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
  have hext (e : ⦋1⦌ ⟶ ⦋1⦌) (h0 : d.toOrderHom 0 = e.toOrderHom 0)
      (h1 : d.toOrderHom 1 = e.toOrderHom 1) : d = e := by
    apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext i; fin_cases i
    · exact h0
    · exact h1
  have hconst (i : Fin 2) (h : d = SimplexCategory.const ⦋1⦌ ⦋1⦌ i) :
      g = SSet.const (iv i) := by
    rw [← hd, h]
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro j; rfl
  rcases hFin (d.toOrderHom 0) with h0 | h0 <;> rcases hFin (d.toOrderHom 1) with h1 | h1
  · exact Or.inr ⟨0, hconst 0 (hext _ h0 h1)⟩
  · left
    have h : d = 𝟙 ⦋1⦌ := hext _ h0 h1
    rw [← hd, h, CategoryTheory.Functor.map_id]
  · rw [h0, h1] at hm
    exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hm)
  · exact Or.inr ⟨1, hconst 1 (hext _ h0 h1)⟩

private theorem isCocartesianFibration_localizationCorrespondenceProj_of_forall_exists
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (hLoc : ∀ c : C _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      f.app (op ⦋0⦌) (iv 0) = c ∧ IsLocalizationMorphism P f) :
    IsCocartesianFibration (localizationCorrespondenceProj C P) := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  refine ⟨innerFibration_localizationCorrespondenceProj P, fun g x hx ↦ ?_⟩
  rcases intervalEdge_eq_id_or_const' g with rfl | ⟨i, rfl⟩
  · let x₀ : (localizationCorrespondenceTotal C P) _⦋0⦌ := SSet.yonedaEquiv x
    have hx_const : x = SSet.const x₀ := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact (Equiv.symm_apply_apply _ _).symm
    obtain ⟨f, hf0, hfLoc⟩ := hLoc x₀.val.1
    refine ⟨liftLocalizationEdge P f hfLoc.1, ?_, liftLocalizationEdge_proj P f hfLoc.1,
      (isLocalizationMorphism_iff_isCocartesianEdge P f hfLoc.1).1 hfLoc⟩
    apply (cancel_mono (localizationCorrespondenceSubcomplex C P).ι).1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, liftLocalizationEdge_ι_assoc,
        CartesianMonoidalCategory.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, hf0]
      rw [hx_const, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    · rw [Category.assoc, Category.assoc, liftLocalizationEdge_ι_assoc,
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
      simpa only [Category.assoc, Category.comp_id, localizationCorrespondenceProj] using hx.symm
  · let v := SSet.yonedaEquiv x
    have hv : SSet.const v = x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have : InnerFibration (localizationCorrespondenceProj C P) :=
      innerFibration_localizationCorrespondenceProj P
    refine ⟨SSet.const v, ?_, ?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const
        (localizationCorrespondenceProj C P) v)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hx' : x ≫ localizationCorrespondenceProj C P = SSet.const (iv i) :=
        hx.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hx'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h

private theorem exists_opCartesianCylinder_of_isCocartesianFibration
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (hCocart : IsCocartesianFibration (localizationCorrespondenceProj C P)) :
    ∃ K : C.op ⊗ (Δ[1] : SSet.{u}) ⟶ (localizationCorrespondenceTotal C P).op,
      K ≫ (opFunctor.map (localizationCorrespondenceProj C P) ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) =
        snd C.op Δ[1] ∧
      IntervalCorrespondence.intervalFace C.op 1 ≫ K =
        opFunctor.map ((localizationCorrespondence C P).sourceInclusion :
          C ⟶ localizationCorrespondenceTotal C P) ∧
      ∀ x : C.op _⦋0⦌,
        IsCartesianEdge (opFunctor.map (localizationCorrespondenceProj C P) ≫
            (stdSimplex.opIso.{u} ⦋1⦌).hom)
          (IntervalCorrespondence.intervalEdge x ≫ K) := by
  let src : C ⟶ localizationCorrespondenceTotal C P :=
    (localizationCorrespondence C P).sourceInclusion
  let pOp : (localizationCorrespondenceTotal C P).op ⟶ Δ[1] :=
    opFunctor.map (localizationCorrespondenceProj C P) ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom
  have hCartOp : IsCartesianFibration pOp := by
    have h1 : IsCartesianFibration (opFunctor.map (localizationCorrespondenceProj C P)) := hCocart
    have h2 : IsCartesianFibration (stdSimplex.opIso.{u} ⦋1⦌).hom :=
      isCartesianFibration_of_isIso _
    exact isCartesianFibration_comp h1 h2
  have hSrc_p : src ≫ localizationCorrespondenceProj C P = SSet.const (iv 0) := by
    dsimp only [src, localizationCorrespondence, IntervalCorrespondence.sourceInclusion,
      localizationCorrespondenceFiberZeroIso]
    rw [pullback.lift_fst, localizationCorrespondenceProj, Subcomplex.lift_ι_assoc,
      CartesianMonoidalCategory.lift_snd]
  have hSrcOp_pOp : opFunctor.map src ≫ pOp = SSet.const (iv 1) := by
    dsimp only [pOp]
    rw [← opFunctor.map_comp_assoc, hSrc_p]
    have hconst : (SSet.const (iv 0) : C ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from C ≫ deltaOneZero.{u} := by
      rw [SSet.comp_const]
    rw [hconst, opFunctor.map_comp, Category.assoc, op_deltaOneZero_comp_opIso,
      ← Category.assoc, SSet.comp_const]
  let topM : MarkedSSet.flat.obj C.op ⊗ MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⟶
      MarkedSSet.natural pOp hCartOp :=
    fst _ _ ≫ (MarkedSSet.flatHomEquiv _ _).symm (opFunctor.map src)
  let botM : MarkedSSet.flat.obj C.op ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⟶
      MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) :=
    snd _ _
  let iM : MarkedSSet.flat.obj C.op ⊗ MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⟶
      MarkedSSet.flat.obj C.op ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) :=
    MarkedSSet.flat.obj C.op ◁ MarkedSSet.markedFinalVertex 1
  have hSqM : CommSq topM iM (MarkedSSet.naturalHom pOp hCartOp) botM := ⟨by
    apply MarkedSSet.hom_ext
    change fst C.op Δ[0] ≫ opFunctor.map src ≫ pOp =
      (𝟙 C.op ⊗ₘ SSet.const (iv 1)) ≫ snd C.op Δ[1]
    rw [hSrcOp_pOp, SSet.comp_const, CartesianMonoidalCategory.tensorHom_snd, SSet.comp_const]⟩
  have hiAnod : MarkedSSet.markedAnodyne iM :=
    MarkedSSet.markedAnodyne_whiskerLeft (MarkedSSet.markedAnodyne_markedFinalVertex 1) _
  obtain ⟨lM⟩ := ((MarkedSSet.rlp_markedAnodyne_naturalHom hCartOp) iM hiAnod).sq_hasLift hSqM |>.exists_lift
  let lH : C.op ⊗ (Δ[1] : SSet.{u}) ⟶ (localizationCorrespondenceTotal C P).op := lM.l.hom
  refine ⟨lH, congrArg MarkedSSet.Hom.hom lM.fac_right, ?_, ?_⟩
  · have hfac : (𝟙 C.op ⊗ₘ SSet.const (iv 1)) ≫ lH = fst C.op Δ[0] ≫ opFunctor.map src :=
      congrArg MarkedSSet.Hom.hom lM.fac_left
    have h1 : (lift (𝟙 C.op) (stdSimplex.isTerminalObj₀.from C.op) ≫
        (𝟙 C.op ⊗ₘ SSet.const (iv 1))) ≫ lH = opFunctor.map src := by
      rw [Category.assoc, hfac, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    refine Eq.trans ?_ h1
    congr 1
  · intro x
    have hmarked : IntervalCorrespondence.intervalEdge x ∈
        (MarkedSSet.flat.obj C.op ⊗ MarkedSSet.sharp.obj Δ[1]).marked := by
      refine ⟨?_, trivial⟩
      change IntervalCorrespondence.intervalEdge x ≫ fst C.op Δ[1] ∈ (MarkedSSet.flat.obj C.op).marked
      rw [CartesianMonoidalCategory.lift_fst]
      exact (SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]) x) ▸
        MarkedSSet.comp_vertex_mem (MarkedSSet.flat.obj C.op)
          (stdSimplex.isTerminalObj₀.from Δ[1]) (SSet.const x)
    exact lM.l.map_mem hmarked

private theorem exists_cocartesianCylinder_of_isCocartesianFibration
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (hCocart : IsCocartesianFibration (localizationCorrespondenceProj C P)) :
    ∃ (L : C ⟶ (fullSubcategory C P : SSet.{u}))
      (Fcyl : (localizationCorrespondence C P).Cylinder
        (localizationCorrespondence C P).sourceInclusion
        (L ≫ (localizationCorrespondence C P).targetInclusion)),
      ∀ c : C _⦋0⦌,
        IsCocartesianEdge (localizationCorrespondenceProj C P)
          (IntervalCorrespondence.intervalEdge c ≫ Fcyl.hom) := by
  let src : C ⟶ localizationCorrespondenceTotal C P :=
    (localizationCorrespondence C P).sourceInclusion
  let pOp : (localizationCorrespondenceTotal C P).op ⟶ Δ[1] :=
    opFunctor.map (localizationCorrespondenceProj C P) ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom
  obtain ⟨K, hK_over, hK_atOne, hK_cart⟩ :=
    exists_opCartesianCylinder_of_isCocartesianFibration P hCocart
  -- Dualize `K : C.op ⊗ Δ[1] ⟶ D.op` back to a coCartesian cylinder `Fhom : C ⊗ Δ[1] ⟶ D`
  let prodOpToOpProd : (C ⊗ (Δ[1] : SSet.{u})).op ⟶ C.op ⊗ Δ[1] :=
    lift (opFunctor.map (fst C Δ[1])) (opFunctor.map (snd C Δ[1]) ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom)
  let Fhom : C ⊗ (Δ[1] : SSet.{u}) ⟶ localizationCorrespondenceTotal C P :=
    (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1])).inv ≫
      opFunctor.map (prodOpToOpProd ≫ K) ≫
      (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P)).hom
  have hF_over : Fhom ≫ localizationCorrespondenceProj C P = snd C Δ[1] := by
    dsimp only [Fhom]
    have hnatP : opFunctor.map (opFunctor.map (localizationCorrespondenceProj C P)) ≫
        (SSet.opFunctorCompOpFunctorIso.app Δ[1]).hom =
        (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P)).hom ≫
          localizationCorrespondenceProj C P :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality (localizationCorrespondenceProj C P)
    rw [Category.assoc, Category.assoc, ← hnatP, ← opFunctor.map_comp_assoc]
    have h1 : (prodOpToOpProd ≫ K) ≫ opFunctor.map (localizationCorrespondenceProj C P) =
        opFunctor.map (snd C Δ[1]) := by
      have h2 : K ≫ opFunctor.map (localizationCorrespondenceProj C P) =
          snd C.op Δ[1] ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv := by
        have h := congrArg (· ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv) hK_over
        simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
      rw [Category.assoc, h2, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h1]
    have hnatS : opFunctor.map (opFunctor.map (snd C (Δ[1] : SSet.{u}))) ≫
        (SSet.opFunctorCompOpFunctorIso.app Δ[1]).hom =
        (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1])).hom ≫ snd C Δ[1] :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality (snd C Δ[1])
    rw [hnatS, Iso.inv_hom_id_assoc]
  have hF_atZero : IntervalCorrespondence.intervalFace C 0 ≫ Fhom = src := by
    dsimp only [Fhom]
    have hnat : IntervalCorrespondence.intervalFace C 0 ≫
        (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1])).inv =
        (SSet.opFunctorCompOpFunctorIso.app C).inv ≫
          opFunctor.map (opFunctor.map (IntervalCorrespondence.intervalFace C 0)) :=
      (SSet.opFunctorCompOpFunctorIso.inv.naturality (IntervalCorrespondence.intervalFace C 0)).symm
    rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc,
      ← opFunctor.map_comp_assoc]
    have h0 : opFunctor.map (IntervalCorrespondence.intervalFace C 0) ≫ prodOpToOpProd =
        IntervalCorrespondence.intervalFace C.op 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← opFunctor.map_comp,
          CartesianMonoidalCategory.lift_fst, opFunctor.map_id, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← opFunctor.map_comp_assoc,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        have hconst : (SSet.const (iv 0) : C ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from C ≫ deltaOneZero.{u} := by
          rw [SSet.comp_const]
        rw [hconst, opFunctor.map_comp, Category.assoc, op_deltaOneZero_comp_opIso,
          ← Category.assoc, SSet.comp_const]
    rw [← Category.assoc (opFunctor.map (IntervalCorrespondence.intervalFace C 0)), h0, hK_atOne]
    have hnatSrc : opFunctor.map (opFunctor.map src) ≫
        (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P)).hom =
        (SSet.opFunctorCompOpFunctorIso.app C).hom ≫ src :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality src
    change (SSet.opFunctorCompOpFunctorIso.app C).inv ≫
        opFunctor.map (opFunctor.map src) ≫
        (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P)).hom = src
    rw [hnatSrc, Iso.inv_hom_id_assoc]
  let LtoFib : C ⟶ correspondenceFiber (localizationCorrespondenceProj C P) 1 :=
    pullback.lift (IntervalCorrespondence.intervalFace C 1 ≫ Fhom)
      (stdSimplex.isTerminalObj₀.from C) (by
        rw [Category.assoc, hF_over, CartesianMonoidalCategory.lift_snd, SSet.comp_const])
  let L : C ⟶ (fullSubcategory C P : SSet.{u}) :=
    LtoFib ≫ (localizationCorrespondenceFiberOneIso C P).inv
  have hF_atOne : IntervalCorrespondence.intervalFace C 1 ≫ Fhom =
      L ≫ (localizationCorrespondence C P).targetInclusion := by
    dsimp only [L, localizationCorrespondence, IntervalCorrespondence.targetInclusion]
    rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  refine ⟨L, { hom := Fhom, over := hF_over, atSource := hF_atZero, atTarget := hF_atOne }, fun c ↦ ?_⟩
  change IsCartesianEdge (opFunctor.map (localizationCorrespondenceProj C P))
    (opEdgeMap (IntervalCorrespondence.intervalEdge c ≫ Fhom))
  rw [← isCartesianEdge_comp_iso_iff (stdSimplex.opIso.{u} ⦋1⦌)]
  have hopEq : opEdgeMap (IntervalCorrespondence.intervalEdge c ≫ Fhom) =
      IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm c) ≫ K := by
    dsimp only [opEdgeMap, Fhom]
    have h1 : opFunctor.map (IntervalCorrespondence.intervalEdge c ≫
          (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1])).inv ≫
          opFunctor.map (prodOpToOpProd ≫ K) ≫
          (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P)).hom) =
        opFunctor.map (IntervalCorrespondence.intervalEdge c) ≫ prodOpToOpProd ≫ K := by
      rw [opFunctor.map_comp, opFunctor.map_comp, opFunctor.map_comp]
      have hInv : opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1])).inv =
          (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1]).op).inv := rfl
      have hHom : opFunctor.map
            (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P)).hom =
          (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P).op).hom := rfl
      rw [hInv, hHom]
      have hnat : (opFunctor ⋙ opFunctor).map (prodOpToOpProd ≫ K) ≫
          (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P).op).hom =
          (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1]).op).hom ≫ (prodOpToOpProd ≫ K) :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality (prodOpToOpProd ≫ K)
      change (opFunctor.map (IntervalCorrespondence.intervalEdge c)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (C ⊗ Δ[1]).op).inv ≫
          ((opFunctor ⋙ opFunctor).map (prodOpToOpProd ≫ K) ≫
            (SSet.opFunctorCompOpFunctorIso.app (localizationCorrespondenceTotal C P).op).hom) = _
      rw [hnat, Iso.inv_hom_id_assoc]
    rw [h1, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst, ← opFunctor.map_comp,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x; rfl
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, ← opFunctor.map_comp_assoc,
        CartesianMonoidalCategory.lift_snd, opFunctor.map_id, Category.id_comp, Iso.inv_hom_id,
        CartesianMonoidalCategory.lift_snd]
  rw [hopEq]
  exact hK_cart (SSet.opObjEquiv.symm c)

/-- **(1) ⇒ (2) of HTT Proposition 5.2.7.8**: if every object of `C` admits a `C₀`-localization,
then `C₀ = fullSubcategory C P` is a reflective subcategory of `C`. -/
theorem isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (hLoc : ∀ c : C _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      f.app (op ⦋0⦌) (iv 0) = c ∧ IsLocalizationMorphism P f) :
    IsReflectiveSubcategory P := by
  have hCart : IsCartesianFibration (localizationCorrespondenceProj C P) :=
    isCartesianFibration_localizationCorrespondenceProj P
  have hCocart : IsCocartesianFibration (localizationCorrespondenceProj C P) :=
    isCocartesianFibration_localizationCorrespondenceProj_of_forall_exists P hLoc
  obtain ⟨L, Fcyl, hF_cocart⟩ := exists_cocartesianCylinder_of_isCocartesianFibration P hCocart
  have hQ : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  refine ⟨L, { toIntervalCorrespondence := localizationCorrespondence C P
               sourceQuasicategory := inferInstance
               targetQuasicategory := hQ
               cartesian := hCart
               cocartesian := hCocart },
    ⟨Fcyl, hF_cocart⟩, isAssociatedRight_localizationCorrespondence P⟩

/-! ### Enriched homotopy-category bridge for the converse of HTT Proposition 5.2.7.8 -/

set_option backward.isDefEq.respectTransparency false in
private def hoToForgetEnrichment (X : SSet.{u}) :
    X.HomotopyCategory ⥤ ForgetEnrichment H (SimplicialMap.homotopyEnrichment X) :=
  (coherentRealizationComponentsIso.app X).inv.toFunctor ⋙
    SimplicialFunctor.geometricComponentComparison (coherentRealization.obj X)

set_option backward.isDefEq.respectTransparency false in
private theorem hoToForgetEnrichment_obj {X : SSet.{u}} (x : X _⦋0⦌) :
    (hoToForgetEnrichment X).obj (SSet.HomotopyCategory.mk x) =
      ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment X) (vtx X x) := by
  dsimp only [hoToForgetEnrichment, Functor.comp_obj]
  rw [← coherentRealizationComponentsIso_vertex x]
  have hi := congrArg Cat.Hom.toFunctor (coherentRealizationComponentsIso.app X).hom_inv_id
  exact congrArg (fun F : _ ⥤ _ ↦
    (SimplicialFunctor.geometricComponentComparison (coherentRealization.obj X)).obj (F.obj _)) hi

set_option backward.isDefEq.respectTransparency false in
private theorem hoToForgetEnrichment_comp_eq {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.mapHomotopyCategory f ⋙ hoToForgetEnrichment Y =
      hoToForgetEnrichment X ⋙ (SimplicialMap.homotopyEnrichedFunctor f).forget := by
  have hinv := congrArg Cat.Hom.toFunctor (coherentRealizationComponentsIso.inv.naturality f)
  dsimp only [hoToForgetEnrichment]
  rw [← Functor.assoc]
  have hL : SSet.mapHomotopyCategory f ⋙ (coherentRealizationComponentsIso.app Y).inv.toFunctor =
      (coherentRealizationComponentsIso.app X).inv.toFunctor ⋙
        ((coherentRealization ⋙ simplicialComponentFunctor).map f).toFunctor := hinv
  rw [hL, Functor.assoc, Functor.assoc]
  congr 1
  refine CategoryTheory.Functor.ext (fun x ↦ rfl) (fun x y u ↦ ?_)
  simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact SimplicialFunctor.geometricComponentComparison_map (coherentRealization.map f)
    (x := x) (y := y) u

private def edgeOfSimplicialMap {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    X.Edge (e.app (op ⦋0⦌) (iv 0)) (e.app (op ⦋0⦌) (iv 1)) :=
  SSet.Edge.mk (SSet.yonedaEquiv e)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const])

set_option backward.isDefEq.respectTransparency false in
private theorem hoToForgetEnrichment_homMk_edge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge e) =
      eqToHom (hoToForgetEnrichment_obj _).symm ≫
        (hoToForgetEnrichment X).map (SSet.HomotopyCategory.homMk (edgeOfSimplicialMap e)) ≫
        eqToHom (hoToForgetEnrichment_obj _) := by
  have hI : ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u}))) =
      eqToHom (hoToForgetEnrichment_obj (iv 0)).symm ≫
        (hoToForgetEnrichment Δ[1]).map
          (SSet.HomotopyCategory.homMk (edgeOfSimplicialMap (𝟙 (Δ[1] : SSet.{u})))) ≫
        eqToHom (hoToForgetEnrichment_obj (iv 1)) := by
    rw [← ForgetEnrichment.homOf_homTo H (eqToHom (hoToForgetEnrichment_obj (iv 0)).symm ≫
        (hoToForgetEnrichment Δ[1]).map
          (SSet.HomotopyCategory.homMk (edgeOfSimplicialMap (𝟙 (Δ[1] : SSet.{u})))) ≫
        eqToHom (hoToForgetEnrichment_obj (iv 1)))]
    congr 1
    exact (isTerminalLocalizedObj (L_H) simplicialGeometricWeakEquivalences
      (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide))).hom_ext _ _
  have hMap : (SSet.mapHomotopyCategory e).map
        (SSet.HomotopyCategory.homMk (edgeOfSimplicialMap (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.HomotopyCategory.homMk (edgeOfSimplicialMap e) := by
    change SSet.HomotopyCategory.homMk ((edgeOfSimplicialMap (𝟙 (Δ[1] : SSet.{u}))).map e) = _
    congr 1
  have hEdge : ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment X)
        (SimplicialMap.homotopyEnrichmentEdge e) =
      eqToHom (congrArg (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment X))
        (vertex_map coherentRealization coherentRealizationObjectsIso e (iv 0))).symm ≫
      (SimplicialMap.homotopyEnrichedFunctor e).forget.map
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment Δ[1])
          (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))) ≫
      eqToHom (congrArg (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment X))
        (vertex_map coherentRealization coherentRealizationObjectsIso e (iv 1))) := by
    rw [SimplicialMap.homotopyEnrichmentEdge_eq e
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))]
    rw [← ForgetEnrichment.homOf_homTo H (C := SimplicialMap.homotopyEnrichment X)
      (eqToHom _ ≫ _ ≫ eqToHom _)]
    congr 1
    unfold realizedHomMap homMap SimplicialMap.homotopyEnrichedFunctor
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    have hAux : ∀ {C : Type u} [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C]
        {a b a' b' : C} (ha : a = a') (hb : b = b')
        (u : 𝟙_ SimplicialGeometricHomotopyCategory.{u} ⟶ (a ⟶[SimplicialGeometricHomotopyCategory.{u}] b)),
        ForgetEnrichment.homTo SimplicialGeometricHomotopyCategory.{u}
          (eqToHom (congrArg (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u}) ha.symm) ≫
            ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} u ≫
            eqToHom (congrArg (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u}) hb)) =
        u ≫ eqToHom (by subst ha hb; rfl) := by
      intro C _ a b a' b' ha hb u; subst ha hb
      simp [ForgetEnrichment.homTo_homOf]
    have hForget : (simplicialGeometricHomotopyFunctor (coherentRealization.map e)).forget.map
          (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment Δ[1])
            (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))) =
        ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment X)
          (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})) ≫
            (L_H).map ((coherentRealization.map e).map
              (vtx Δ[1] (iv 0)) (vtx Δ[1] (iv 1)))) := by
      change ForgetEnrichment.homOf H (ForgetEnrichment.homTo H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))) ≫ _) = _
      rw [ForgetEnrichment.homTo_homOf]
      rfl
    rw [hForget]
    have h1 := hAux (C := SimplicialMap.homotopyEnrichment X)
      (vertex_map coherentRealization coherentRealizationObjectsIso e (iv 0))
      (vertex_map coherentRealization coherentRealizationObjectsIso e (iv 1))
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})) ≫
        (L_H).map ((coherentRealization.map e).map
          (vtx Δ[1] (iv 0)) (vtx Δ[1] (iv 1))))
    simpa only [Category.assoc] using h1.symm
  rw [hEdge, hI, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← hMap]
  have hnat := Functor.congr_hom (hoToForgetEnrichment_comp_eq e).symm
    (SSet.HomotopyCategory.homMk (edgeOfSimplicialMap (𝟙 (Δ[1] : SSet.{u}))))
  simp only [Functor.comp_map] at hnat
  rw [hnat]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentEdge_const {X : SSet.{u}} (x : X _⦋0⦌) :
    ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X)) =
      eqToHom rfl := by
  rw [hoToForgetEnrichment_homMk_edge]
  have hconst (i : Fin 2) : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) (iv i) = x := by
    have h := congrArg SSet.yonedaEquiv
      (SSet.comp_const (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) x)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  have hedge : SSet.HomotopyCategory.homMk (edgeOfSimplicialMap (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X)) =
      eqToHom (congrArg SSet.HomotopyCategory.mk (hconst 0)) ≫
        𝟙 (SSet.HomotopyCategory.mk x) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk (hconst 1)).symm := by
    rw [← SSet.HomotopyCategory.homMk_id x]
    have hAux : ∀ {a b : X _⦋0⦌} (ha : a = x) (hb : b = x) (e : X.Edge a b),
        e.edge = (SSet.Edge.id x).edge →
        SSet.HomotopyCategory.homMk e =
          eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫
          SSet.HomotopyCategory.homMk (SSet.Edge.id x) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hb).symm := by
      intro a b ha hb e he; subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      congr 1; ext; exact he
    exact hAux (hconst 0) (hconst 1) _ (by
      change SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x
      rw [show (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.const x by rw [SSet.comp_const],
        SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const])
  rw [hedge, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [eqToHom_map, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentEdge_comp_of_twoSimplex {X : SSet.{u}}
    (τ : (Δ[2] : SSet.{u}) ⟶ X) :
    (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
      eqToHom rfl) ≫
      ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (0 : Fin 3) ≫ τ)) =
    eqToHom rfl ≫
      ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (1 : Fin 3) ≫ τ)) ≫
      eqToHom rfl := by
  rw [hoToForgetEnrichment_homMk_edge, hoToForgetEnrichment_homMk_edge,
    hoToForgetEnrichment_homMk_edge]
  let σ : X _⦋2⦌ := SSet.yonedaEquiv τ
  let x₀ := (stdSimplex.δ (2 : Fin 3) ≫ τ).app (op ⦋0⦌) (iv 0)
  let x₁ := (stdSimplex.δ (2 : Fin 3) ≫ τ).app (op ⦋0⦌) (iv 1)
  let x₂ := (stdSimplex.δ (0 : Fin 3) ≫ τ).app (op ⦋0⦌) (iv 1)
  have h10 : (stdSimplex.δ (0 : Fin 3) ≫ τ).app (op ⦋0⦌) (iv 0) = x₁ := rfl
  have h00 : (stdSimplex.δ (1 : Fin 3) ≫ τ).app (op ⦋0⦌) (iv 0) = x₀ := rfl
  have h22 : (stdSimplex.δ (1 : Fin 3) ≫ τ).app (op ⦋0⦌) (iv 1) = x₂ := rfl
  let e01 : X.Edge x₀ x₁ := edgeOfSimplicialMap (stdSimplex.δ (2 : Fin 3) ≫ τ)
  let e12 : X.Edge x₁ x₂ := edgeOfSimplicialMap (stdSimplex.δ (0 : Fin 3) ≫ τ)
  let e02 : X.Edge x₀ x₂ := edgeOfSimplicialMap (stdSimplex.δ (1 : Fin 3) ≫ τ)
  have hcomp : SSet.HomotopyCategory.homMk e01 ≫ SSet.HomotopyCategory.homMk e12 =
      SSet.HomotopyCategory.homMk e02 :=
    SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk σ
        (by change X.δ 2 (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ)
            exact (SSet.stdSimplex.yonedaEquiv_δ_comp τ 2).symm)
        (by change X.δ 0 (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (stdSimplex.δ 0 ≫ τ)
            exact (SSet.stdSimplex.yonedaEquiv_δ_comp τ 0).symm)
        (by change X.δ 1 (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ)
            exact (SSet.stdSimplex.yonedaEquiv_δ_comp τ 1).symm) :
        SSet.Edge.CompStruct e01 e12 e02)
  have hMap := congrArg (hoToForgetEnrichment X).map hcomp
  rw [CategoryTheory.Functor.map_comp] at hMap
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((hoToForgetEnrichment X).map (SSet.HomotopyCategory.homMk e01)),
    hMap]

set_option backward.isDefEq.respectTransparency false in
private theorem hMap_postWhisker {A B : SSet.{u}} (g : A ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (z : A _⦋0⦌) :
    eHomWhiskerLeft H (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment A) (vtx A z))
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f)) ≫
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
        (x := z) (y := f.app (op ⦋0⦌) (iv 1)) rfl rfl) =
    (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
        (x := z) (y := f.app (op ⦋0⦌) (iv 0)) rfl rfl) ≫
      eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment B) (vtx B (g.app (op ⦋0⦌) z)))
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment B)
          (SimplicialMap.homotopyEnrichmentEdge (f ≫ g))) := by
  let F := SimplicialMap.homotopyEnrichedFunctor g
  let a := f.app (op ⦋0⦌) (iv 0)
  let b := f.app (op ⦋0⦌) (iv 1)
  have h1 : SimplicialMap.homotopyEnrichmentEdge (f ≫ g) =
      SimplicialMap.homotopyEnrichmentEdge f ≫
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := a) (y := b) rfl rfl) := by
    rw [SimplicialMap.homotopyEnrichmentEdge_eq (f ≫ g)
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))]
    rw [SimplicialMap.homotopyEnrichmentEdge_eq f
      (SimplicialMap.homotopyEnrichmentEdge (𝟙 (Δ[1] : SSet.{u})))]
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    exact (realizedHomMap_comp coherentRealization coherentRealizationObjectsIso
      (rfl : f ≫ g = f ≫ g) rfl rfl rfl rfl rfl rfl).symm
  have hEq : ∀ {x y : A _⦋0⦌},
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
        (x := x) (y := y) rfl rfl) =
      F.map (vtx A x) (vtx A y) ≫
        eqToHom (congrArg₂ (fun s t ↦ (s ⟶[H] t))
          (vertex_map coherentRealization coherentRealizationObjectsIso g x)
          (vertex_map coherentRealization coherentRealizationObjectsIso g y)) := by
    intro x y
    unfold realizedHomMap homMap F SimplicialMap.homotopyEnrichedFunctor
    rw [Functor.map_comp, eqToHom_map]
    rfl
  have hPost : ∀ {C₁ C₂ : Type u} [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C₁]
      [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C₂]
      (K : EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} C₁ C₂) {p q r : C₁} {p' q' r' : C₂}
      (hp : K.obj p = p') (hq : K.obj q = q') (hr : K.obj r = r')
      (e : 𝟙_ SimplicialGeometricHomotopyCategory.{u} ⟶ (q ⟶[SimplicialGeometricHomotopyCategory.{u}] r)),
      eHomWhiskerLeft SimplicialGeometricHomotopyCategory.{u}
          (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u} p)
          (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} (X := q) (Y := r) e) ≫
          K.map p r ≫ eqToHom (by rw [hp, hr]; rfl) =
        (K.map p q ≫ eqToHom (by rw [hp, hq]; rfl)) ≫
          eHomWhiskerLeft SimplicialGeometricHomotopyCategory.{u}
            (ForgetEnrichment.of SimplicialGeometricHomotopyCategory.{u} p')
            (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory.{u} (X := q') (Y := r')
              (e ≫ K.map q r ≫ eqToHom (by rw [hq, hr]))) := by
    intro C₁ C₂ _ _ K p q r p' q' r' hp hq hr e
    subst hp hq hr
    simp only [eqToHom_refl, Category.comp_id]
    change ((ρ_ _).inv ≫ _ ◁ e ≫ eComp SimplicialGeometricHomotopyCategory.{u} p q r) ≫ K.map p r =
      K.map p q ≫ (ρ_ _).inv ≫ _ ◁ (e ≫ K.map q r) ≫
        eComp SimplicialGeometricHomotopyCategory.{u} (K.obj p) (K.obj q) (K.obj r)
    simp only [Category.assoc]
    rw [K.map_comp, ← Category.assoc, ← Category.assoc, whiskerLeft_comp_assoc]
    have hru : (ρ_ (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q)).inv ≫
          (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q) ◁ e ≫ (K.map p q ⊗ₘ K.map q r) =
        K.map p q ≫ (ρ_ (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q)).inv ≫
          (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ e ≫
          (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ K.map q r := by
      rw [tensorHom_def, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    rw [← Category.assoc ((ρ_ _).inv), ← Category.assoc ((ρ_ _).inv ≫ _)]
    have hru' : ((ρ_ (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q)).inv ≫
          (p ⟶[SimplicialGeometricHomotopyCategory.{u}] q) ◁ e) ≫ (K.map p q ⊗ₘ K.map q r) =
        K.map p q ≫ (ρ_ (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q)).inv ≫
          (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ e ≫
          (K.obj p ⟶[SimplicialGeometricHomotopyCategory.{u}] K.obj q) ◁ K.map q r := by
      simpa only [Category.assoc] using hru
    rw [hru']
    simp only [Category.assoc]
  rw [hEq, hEq, h1, hEq]
  exact hPost F
    (vertex_map coherentRealization coherentRealizationObjectsIso g z)
    (vertex_map coherentRealization coherentRealizationObjectsIso g a)
    (vertex_map coherentRealization coherentRealizationObjectsIso g b)
    (SimplicialMap.homotopyEnrichmentEdge f)

set_option backward.isDefEq.respectTransparency false in
private theorem isFullyFaithful_correspondenceFiber_fst {M : SSet.{u}} [M.Quasicategory]
    (q : M ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    SimplicialMap.IsFullyFaithful
      (pullback.fst q (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  let Qi : ObjectProperty M.HomotopyCategory :=
    fun z ↦ stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv z)) = i
  let toQ : correspondenceFiber q i ⟶ (fullSubcategory M Qi : SSet.{u}) :=
    Subcomplex.lift (pullback.fst q (SSet.const (iv i))) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := q) (g := SSet.const (iv i))) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
        ConcreteCategory.comp_apply] at hcond
      change stdSimplex.obj₀Equiv
        (q.app (op ⦋0⦌) ((pullback.fst q (SSet.const (iv i))).app (op ⦋0⦌) v)) = i
      rw [hcond]
      have hci : (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          ((pullback.snd q (SSet.const (iv i))).app (op ⦋0⦌) v) = iv i := by
        have h1 : (pullback.snd q (SSet.const (iv i))).app (op ⦋0⦌) v =
            stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.ext; intro j
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [h1]
        exact SSet.yonedaEquiv_const (iv i)
      rw [hci, Equiv.apply_symm_apply])
  let fromQ : (fullSubcategory M Qi : SSet.{u}) ⟶ correspondenceFiber q i :=
    pullback.lift (fullSubcategory M Qi).ι (stdSimplex.isTerminalObj₀.from _) (by
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro j
      have hj := x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)
      have hnat := congrArg (fun t ↦ t 0)
        (ConcreteCategory.congr_hom (q.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) x.1)
      change (q.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x.1)) 0 =
        (q.app (op ⦋n⦌) x.1) j at hnat
      change (q.app (op ⦋n⦌) x.1) j = _
      rw [← hnat]
      exact hj)
  let e : correspondenceFiber q i ≅ (fullSubcategory M Qi : SSet.{u}) :=
    { hom := toQ
      inv := fromQ
      hom_inv_id := by
        apply pullback.hom_ext
        · dsimp only [toQ, fromQ]
          rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory M Qi).ι).1
        dsimp only [toQ, fromQ]
        rw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp] }
  have hcomp : e.hom ≫ (fullSubcategory M Qi).ι = pullback.fst q (SSet.const (iv i)) := by
    dsimp only [e, toQ]; exact Subcomplex.lift_ι _ _
  rw [SimplicialMap.isFullyFaithful_iff (L_H)]
  intro x y
  have h1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization coherentRealizationObjectsIso
    hcomp (x := x) (y := y) rfl rfl rfl rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) _).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) _).symm)
  rw [Functor.map_comp] at h1
  have hIso1 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      e.hom (x := x) (y := y) rfl rfl)) := by
    have : IsIso e.hom := e.isIso_hom
    exact ((SimplicialMap.isFullyFaithful_iff (L_H) e.hom).1
      ((SimplicialFunctor.isFullyFaithful_iff_geometric _).2
        ((SimplicialMap.isGeometricEquivalence_iff e.hom).1
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e.hom).2
            (SSet.categoricalEquivalences.of_isIso e.hom))).1)) x y
  have hIso2 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (fullSubcategory M Qi).ι (x := e.hom.app (op ⦋0⦌) x) (y := e.hom.app (op ⦋0⦌) y) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff (L_H) (fullSubcategory M Qi).ι).1
      (isFullyFaithful_fullSubcategory_ι Qi) _ _
  have hBoth : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        e.hom (x := x) (y := y) rfl rfl) ≫
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fullSubcategory M Qi).ι (x := e.hom.app (op ⦋0⦌) x) (y := e.hom.app (op ⦋0⦌) y) rfl rfl)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hIso2
  exact h1 ▸ hBoth

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_postWhisker_of_isPCartesianEdge_deltaOne
    {M : SSet.{u}} [M.Quasicategory] (q : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration q]
    (w : (Δ[1] : SSet.{u}) ⟶ M) (hw_over : w ≫ q = 𝟙 (Δ[1] : SSet.{u}))
    (hw : IsPCartesianEdge q w) (a : M _⦋0⦌)
    (ha : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ M) ≫ q = stdSimplex.δ (1 : Fin 2)) :
    IsIso (eHomWhiskerLeft H
      (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M) (vtx M a))
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))) := by
  have hCartW := (isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose q w hw_over).1 hw
  have hδ1 : stdSimplex.δ (1 : Fin 2) = (SSet.const (iv 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    stdSimplex.δ_one_eq_const
  let aSrc : (correspondenceSourceFiber q) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const a) (𝟙 Δ[0]) (by rw [Category.id_comp]; exact ha))
  have haSrc_eq : (correspondenceSourceInclusion q).app (op ⦋0⦌) aSrc = a := by
    have h := congrArg SSet.yonedaEquiv
      (pullback.lift_fst (f := q) (g := stdSimplex.δ (1 : Fin 2))
        (SSet.const a) (𝟙 Δ[0]) (by rw [Category.id_comp]; exact ha))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact h
  have hIsoC := hCartW aSrc
  rw [cartesianCorrespondencePostcompose_eq] at hIsoC
  have hFFsrc : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (correspondenceSourceInclusion q) (x := aSrc)
      (y := correspondenceSourceVertex q w hw_over) rfl
      (correspondenceSourceVertex_inclusion q w hw_over))) := by
    have hIsoPull : SimplicialMap.IsFullyFaithful (correspondenceSourceInclusion q) := by
      have heq : correspondenceSourceInclusion q =
          (pullback.congrHom rfl hδ1).hom ≫
            pullback.fst q (SSet.const (iv 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
        simp [correspondenceSourceInclusion]
      rw [heq, SimplicialMap.isFullyFaithful_iff (L_H)]
      intro x y
      have h1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
        coherentRealizationObjectsIso
        (rfl : (pullback.congrHom (f₁ := q) rfl hδ1).hom ≫
          pullback.fst q (SSet.const (iv 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = _)
        (x := x) (y := y) rfl rfl rfl rfl rfl rfl)
      rw [Functor.map_comp] at h1
      have hI1 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (pullback.congrHom (f₁ := q) rfl hδ1).hom (x := x) (y := y) rfl rfl)) :=
        (SimplicialMap.isFullyFaithful_iff (L_H) _).1
          ((SimplicialFunctor.isFullyFaithful_iff_geometric _).2
            ((SimplicialMap.isGeometricEquivalence_iff _).1
              ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
                (SSet.categoricalEquivalences.of_isIso _))).1) x y
      have hI2 := (SimplicialMap.isFullyFaithful_iff (L_H) _).1
        (isFullyFaithful_correspondenceFiber_fst q 0)
        ((pullback.congrHom (f₁ := q) rfl hδ1).hom.app (op ⦋0⦌) x)
        ((pullback.congrHom (f₁ := q) rfl hδ1).hom.app (op ⦋0⦌) y)
      exact h1 ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hI1 hI2
    have hSub := (SimplicialMap.isFullyFaithful_iff (L_H) _).1 hIsoPull aSrc
      (correspondenceSourceVertex q w hw_over)
    have hCongr : ∀ {z : M _⦋0⦌}
        (hz : (correspondenceSourceInclusion q).app (op ⦋0⦌)
          (correspondenceSourceVertex q w hw_over) = z),
        IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (correspondenceSourceInclusion q) (x := aSrc)
          (y := correspondenceSourceVertex q w hw_over) rfl hz)) := by
      intro z hz; subst hz; exact hSub
    exact hCongr (correspondenceSourceVertex_inclusion q w hw_over)
  have hIsoPost := (isIso_comp_left_iff _ _).1 hIsoC
  have hTransport : ∀ {b : M _⦋0⦌} (hb : (correspondenceSourceInclusion q).app (op ⦋0⦌) aSrc = b),
      IsIso (eHomWhiskerLeft H (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M) (vtx M b))
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))) := by
    intro b hb; subst hb; exact hIsoPost
  exact hTransport haSrc_eq

private theorem intervalEdge_app_zero {A : SSet.{u}} (z : A _⦋0⦌) (i : Fin 2) :
    (IntervalCorrespondence.intervalEdge z).app (op ⦋0⦌) (iv i) = (z, iv i) := by
  have h1 : (IntervalCorrespondence.intervalEdge z).app (op ⦋0⦌) (iv i) =
      ((SSet.const z : (Δ[1] : SSet.{u}) ⟶ A).app (op ⦋0⦌) (iv i), iv i) := rfl
  rw [h1]
  have h2 : (SSet.const z : (Δ[1] : SSet.{u}) ⟶ A).app (op ⦋0⦌) (iv i) = z := by
    have h := congrArg SSet.yonedaEquiv
      (SSet.comp_const (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) z)
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  rw [h2]

private theorem intervalFace_app_zero {A : SSet.{u}} (z : A _⦋0⦌) (i : Fin 2) :
    (IntervalCorrespondence.intervalFace A i).app (op ⦋0⦌) z = (z, iv i) := by
  have h1 : (IntervalCorrespondence.intervalFace A i).app (op ⦋0⦌) z =
      (z, (SSet.const (iv i) : A ⟶ Δ[1]).app (op ⦋0⦌) z) := rfl
  rw [h1]
  have h2 : (SSet.const (iv i) : A ⟶ Δ[1]).app (op ⦋0⦌) z = iv i := by
    apply stdSimplex.ext; intro j; rfl
  rw [h2]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinder_square_enriched {C₀ : SSet.{u}} (d₀ e₀ : C₀ _⦋0⦌) :
    (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (IntervalCorrespondence.intervalFace C₀ 0) (x := d₀) (y := e₀)
      (s := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
      (t := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 0))
      ((intervalFace_app_zero d₀ 0).trans (intervalEdge_app_zero d₀ 0).symm)
      ((intervalFace_app_zero e₀ 0).trans (intervalEdge_app_zero e₀ 0).symm)) ≫
      eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))))
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge e₀))) =
    (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (IntervalCorrespondence.intervalFace C₀ 1) (x := d₀) (y := e₀)
      (s := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 1))
      (t := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
      ((intervalFace_app_zero d₀ 1).trans (intervalEdge_app_zero d₀ 1).symm)
      ((intervalFace_app_zero e₀ 1).trans (intervalEdge_app_zero e₀ 1).symm)) ≫
      eHomWhiskerRight H
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge d₀)))
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)))) := by
  have hIE := @intervalEdge_app_zero.{u} C₀
  have hIF := @intervalFace_app_zero.{u} C₀
  have hFstIso : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (fst C₀ (Δ[1] : SSet.{u}))
      (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
      (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
      (s := d₀) (t := e₀) (by rw [hIE]; rfl) (by rw [hIE]; rfl))) := by
    have hTr : ∀ {a b : (C₀ ⊗ (Δ[1] : SSet.{u})) _⦋0⦌}
        (ha : a = (d₀, iv 0)) (hb : b = (e₀, iv 1)),
        IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (fst C₀ (Δ[1] : SSet.{u})) (x := a) (y := b) (s := d₀) (t := e₀)
          (by rw [ha]; rfl) (by rw [hb]; rfl))) := by
      intro a b ha hb; subst ha hb; exact isIso_hMap_fst_to_one d₀ e₀ 0
    exact hTr (hIE d₀ 0) (hIE e₀ 1)
  apply (cancel_mono ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
    (fst C₀ (Δ[1] : SSet.{u}))
    (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
    (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
    (s := d₀) (t := e₀) (by rw [hIE]; rfl) (by rw [hIE]; rfl)))).1
  have hL : eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))))
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge e₀))) ≫
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fst C₀ (Δ[1] : SSet.{u}))
        (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
        (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
        (s := d₀) (t := e₀) (by rw [hIE]; rfl) (by rw [hIE]; rfl)) =
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fst C₀ (Δ[1] : SSet.{u}))
        (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
        (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 0))
        (s := d₀) (t := e₀) (by rw [hIE]; rfl) (by rw [hIE]; rfl)) := by
    have h1 := hMap_postWhisker (fst C₀ (Δ[1] : SSet.{u}))
      (IntervalCorrespondence.intervalEdge e₀)
      ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
    have hc : IntervalCorrespondence.intervalEdge e₀ ≫ fst C₀ (Δ[1] : SSet.{u}) = SSet.const e₀ :=
      CartesianMonoidalCategory.lift_fst _ _
    have hconst := homotopyEnrichmentEdge_const e₀
    have h2 : eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment C₀)
          (vtx C₀ ((fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
            ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0)))))
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment C₀)
          (SimplicialMap.homotopyEnrichmentEdge
            (IntervalCorrespondence.intervalEdge e₀ ≫ fst C₀ (Δ[1] : SSet.{u})))) =
        eqToHom (by rw [hc]; rfl) := by
      have hAux : ∀ {f' : (Δ[1] : SSet.{u}) ⟶ C₀} (hf' : f' = SSet.const e₀),
          eHomWhiskerLeft H
            (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment C₀)
              (vtx C₀ ((fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
                ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0)))))
            (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment C₀)
              (SimplicialMap.homotopyEnrichmentEdge f')) =
          eqToHom (by rw [hf']; rfl) := by
        intro f' hf'; subst hf'; rw [hconst]; simp
      exact hAux hc
    have hTr : ∀ {s₀ t₀ t₁ : C₀ _⦋0⦌}
        (hs₀ : (fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0)) = s₀)
        (ht₀ : (fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 0)) = t₀)
        (ht₁ : (fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)) = t₁),
        eHomWhiskerLeft H
          (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
            (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))))
          (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
            (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge e₀))) ≫
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (fst C₀ (Δ[1] : SSet.{u}))
          (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
          (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
          (s := s₀) (t := t₁) hs₀ ht₁) =
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (fst C₀ (Δ[1] : SSet.{u}))
          (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
          (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 0))
          (s := s₀) (t := t₀) hs₀ ht₀) ≫ eqToHom (by
            congr 1; exact congrArg₂
              (fun a b ↦ realizedHom coherentRealization coherentRealizationObjectsIso a b) rfl
              (ht₀.symm.trans ((by rw [hIE, hIE]; rfl : _ = _).trans ht₁))) := by
      intro s₀ t₀ t₁ hs₀ ht₀ ht₁; subst hs₀ ht₀ ht₁
      rw [h1, h2]
    simpa only [eqToHom_refl, Category.comp_id] using
      hTr (s₀ := d₀) (t₀ := e₀) (t₁ := e₀)
        (by rw [hIE]; rfl) (by rw [hIE]; rfl) (by rw [hIE]; rfl)
  have hR : eHomWhiskerRight H
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge d₀)))
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
          (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)))) ≫
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fst C₀ (Δ[1] : SSet.{u}))
        (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
        (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
        (s := d₀) (t := e₀) (by rw [hIE]; rfl) (by rw [hIE]; rfl)) =
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (fst C₀ (Δ[1] : SSet.{u}))
        (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 1))
        (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
        (s := d₀) (t := e₀) (by rw [hIE]; rfl) (by rw [hIE]; rfl)) := by
    have h1 := hMap_preWhisker (fst C₀ (Δ[1] : SSet.{u}))
      (IntervalCorrespondence.intervalEdge d₀)
      ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
    have hc : IntervalCorrespondence.intervalEdge d₀ ≫ fst C₀ (Δ[1] : SSet.{u}) = SSet.const d₀ :=
      CartesianMonoidalCategory.lift_fst _ _
    have hconst := homotopyEnrichmentEdge_const d₀
    have h2 : eHomWhiskerRight H
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment C₀)
          (SimplicialMap.homotopyEnrichmentEdge
            (IntervalCorrespondence.intervalEdge d₀ ≫ fst C₀ (Δ[1] : SSet.{u}))))
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment C₀)
          (vtx C₀ ((fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
            ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))))) =
        eqToHom (by rw [hc]; rfl) := by
      have hAux : ∀ {f' : (Δ[1] : SSet.{u}) ⟶ C₀} (hf' : f' = SSet.const d₀),
          eHomWhiskerRight H
            (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment C₀)
              (SimplicialMap.homotopyEnrichmentEdge f'))
            (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment C₀)
              (vtx C₀ ((fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
                ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))))) =
          eqToHom (by rw [hf']; rfl) := by
        intro f' hf'; subst hf'; rw [hconst]; dsimp only [eqToHom_refl]; rw [eHomWhiskerRight_id]; rfl
      exact hAux hc
    have hTr : ∀ {s₀ s₁ t₁ : C₀ _⦋0⦌}
        (hs₀ : (fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0)) = s₀)
        (hs₁ : (fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 1)) = s₁)
        (ht₁ : (fst C₀ (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)) = t₁),
        eHomWhiskerRight H
          (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
            (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge d₀)))
          (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
            (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)))) ≫
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (fst C₀ (Δ[1] : SSet.{u}))
          (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
          (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
          (s := s₀) (t := t₁) hs₀ ht₁) =
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (fst C₀ (Δ[1] : SSet.{u}))
          (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 1))
          (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
          (s := s₁) (t := t₁) hs₁ ht₁) ≫ eqToHom (by
            congr 1; exact congrArg₂
              (fun a b ↦ realizedHom coherentRealization coherentRealizationObjectsIso a b)
              (hs₁.symm.trans ((by rw [hIE, hIE]; rfl : _ = _).trans hs₀)) rfl) := by
      intro s₀ s₁ t₁ hs₀ hs₁ ht₁; subst hs₀ hs₁ ht₁
      rw [h1, h2]
    simpa only [eqToHom_refl, Category.comp_id] using
      hTr (s₀ := d₀) (s₁ := d₀) (t₁ := e₀)
        (by rw [hIE]; rfl) (by rw [hIE]; rfl) (by rw [hIE]; rfl)
  rw [Category.assoc, hL, Category.assoc, hR]
  have hcomp0 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
    coherentRealizationObjectsIso
    (CartesianMonoidalCategory.lift_fst (𝟙 C₀) (SSet.const (iv 0)) :
      IntervalCorrespondence.intervalFace C₀ 0 ≫ fst C₀ Δ[1] = 𝟙 C₀)
    (x := d₀) (y := e₀)
    ((hIF d₀ 0).trans (hIE d₀ 0).symm) ((hIF e₀ 0).trans (hIE e₀ 0).symm)
    (by rw [hIE]; rfl) (by rw [hIE]; rfl) rfl rfl)
  have hcomp1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
    coherentRealizationObjectsIso
    (CartesianMonoidalCategory.lift_fst (𝟙 C₀) (SSet.const (iv 1)) :
      IntervalCorrespondence.intervalFace C₀ 1 ≫ fst C₀ Δ[1] = 𝟙 C₀)
    (x := d₀) (y := e₀)
    ((hIF d₀ 1).trans (hIE d₀ 1).symm) ((hIF e₀ 1).trans (hIE e₀ 1).symm)
    (by rw [hIE]; rfl) (by rw [hIE]; rfl) rfl rfl)
  rw [Functor.map_comp] at hcomp0 hcomp1
  exact hcomp0.trans hcomp1.symm

set_option backward.isDefEq.respectTransparency false in
/-- **(2) ⇒ (1) of HTT Proposition 5.2.7.8**: if `C₀ = fullSubcategory C P ⊆ C` is a reflective
subcategory (admits a left adjoint `L : C ⟶ C₀`), then every object of `C` admits a
`C₀`-localization morphism. -/
theorem forall_exists_isLocalizationMorphism_of_isReflectiveSubcategory
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (hRefl : IsReflectiveSubcategory P) :
    ∀ c : C _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      f.app (op ⦋0⦌) (iv 0) = c ∧ IsLocalizationMorphism P f := by
  obtain ⟨L, M, ⟨F, hF⟩, ⟨G, hG⟩⟩ := hRefl
  let C₀ : SSet.{u} := fullSubcategory C P
  have : InnerFibration M.projection := M.cartesian.innerFibration
  have : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have hSrcFF : SimplicialMap.IsFullyFaithful M.source :=
    (SimplicialFunctor.isFullyFaithful_iff_geometric _).2
      ((SimplicialMap.isGeometricEquivalence_iff M.source).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences M.source).2
          M.sourceEquivalence)).1
  have hTgtFF : SimplicialMap.IsFullyFaithful M.target :=
    (SimplicialFunctor.isFullyFaithful_iff_geometric _).2
      ((SimplicialMap.isGeometricEquivalence_iff M.target).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences M.target).2
          M.targetEquivalence)).1
  have hSrcIncFF : SimplicialMap.IsFullyFaithful M.sourceInclusion := by
    rw [SimplicialMap.isFullyFaithful_iff (L_H)]
    intro x y
    have h1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
      coherentRealizationObjectsIso (rfl : M.source ≫ pullback.fst _ _ = M.sourceInclusion)
      (x := x) (y := y) rfl rfl rfl rfl rfl rfl)
    rw [Functor.map_comp] at h1
    have hIso1 := (SimplicialMap.isFullyFaithful_iff (L_H) M.source).1 hSrcFF x y
    have hIso2 := (SimplicialMap.isFullyFaithful_iff (L_H) (pullback.fst _ _)).1
      (isFullyFaithful_correspondenceFiber_fst M.projection 0)
      (M.source.app (op ⦋0⦌) x) (M.source.app (op ⦋0⦌) y)
    exact h1 ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hIso2
  have hTgtIncFF : SimplicialMap.IsFullyFaithful M.targetInclusion := by
    rw [SimplicialMap.isFullyFaithful_iff (L_H)]
    intro x y
    have h1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
      coherentRealizationObjectsIso (rfl : M.target ≫ pullback.fst _ _ = M.targetInclusion)
      (x := x) (y := y) rfl rfl rfl rfl rfl rfl)
    rw [Functor.map_comp] at h1
    have hIso1 := (SimplicialMap.isFullyFaithful_iff (L_H) M.target).1 hTgtFF x y
    have hIso2 := (SimplicialMap.isFullyFaithful_iff (L_H) (pullback.fst _ _)).1
      (isFullyFaithful_correspondenceFiber_fst M.projection 1)
      (M.target.app (op ⦋0⦌) x) (M.target.app (op ⦋0⦌) y)
    exact h1 ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hIso2
  intro c
  let d₀ : C₀ _⦋0⦌ := L.app (op ⦋0⦌) c
  let u : (Δ[1] : SSet.{u}) ⟶ M.total := IntervalCorrespondence.intervalEdge c ≫ F.hom
  let v : (Δ[1] : SSet.{u}) ⟶ M.total := IntervalCorrespondence.intervalEdge d₀ ≫ G.hom
  -- Endpoints of `u` and `v`
  have hu0 : stdSimplex.δ (1 : Fin 2) ≫ u = SSet.const c ≫ M.sourceInclusion := by
    dsimp only [u]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge c =
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ IntervalCorrespondence.intervalFace C 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const]
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const,
          stdSimplex.δ_one_eq_const]
    rw [h1, Category.assoc, F.atSource]
  have hu1 : stdSimplex.δ (0 : Fin 2) ≫ u = SSet.const d₀ ≫ M.targetInclusion := by
    dsimp only [u]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge c =
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ IntervalCorrespondence.intervalFace C 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const]
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const,
          stdSimplex.δ_zero_eq_const]
    rw [h1, Category.assoc, F.atTarget, ← Category.assoc, SSet.const_comp]
  have hv0 : stdSimplex.δ (1 : Fin 2) ≫ v = SSet.const d₀.val ≫ M.sourceInclusion := by
    dsimp only [v]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge d₀ =
        (SSet.const d₀ : (Δ[0] : SSet.{u}) ⟶ C₀) ≫ IntervalCorrespondence.intervalFace C₀ 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const]
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const,
          stdSimplex.δ_one_eq_const]
    rw [h1, Category.assoc, G.atSource, ← Category.assoc, SSet.const_comp]
    rfl
  have hv1 : stdSimplex.δ (0 : Fin 2) ≫ v = SSet.const d₀ ≫ M.targetInclusion := by
    dsimp only [v]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge d₀ =
        (SSet.const d₀ : (Δ[0] : SSet.{u}) ⟶ C₀) ≫ IntervalCorrespondence.intervalFace C₀ 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const]
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const,
          stdSimplex.δ_zero_eq_const]
    rw [h1, Category.assoc, G.atTarget]
  -- Step 1: Build the outer 2-horn `Λ[2, 2] ⟶ M.total` with `d₀ = v` and `d₁ = u` over `σ 0`
  have hUV1 : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (0 : Fin 2) ≫ v := hu1.trans hv1.symm
  let hp := SSet.horn₂₂.isPushout.{u}
  let hornMap : (Λ[2, 2] : SSet.{u}) ⟶ M.total := hp.desc u v hUV1
  have hHorn_d0 : SSet.horn.ι (2 : Fin 3) (0 : Fin 3) (by decide) ≫ hornMap = v :=
    hp.inr_desc u v hUV1
  have hHorn_d1 : SSet.horn.ι (2 : Fin 3) (1 : Fin 3) (by decide) ≫ hornMap = u :=
    hp.inl_desc u v hUV1
  have hHornSq : CommSq hornMap (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι M.projection
      (stdSimplex.σ (0 : Fin 2)) := ⟨by
    apply hp.hom_ext
    · have hfu : u ≫ M.projection = 𝟙 Δ[1] := by dsimp only [u]; rw [Category.assoc, F.edge_over]
      have hδ1σ0 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] := by
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
            stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 Δ[1]
        rw [← stdSimplex.map_comp]
        have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
        rw [h, CategoryTheory.Functor.map_id]
      change SSet.horn.ι (2 : Fin 3) (1 : Fin 3) (by decide) ≫ hornMap ≫ M.projection =
        SSet.horn.ι (2 : Fin 3) (1 : Fin 3) (by decide) ≫ (horn 2 2).ι ≫ stdSimplex.σ (0 : Fin 2)
      rw [← Category.assoc, hHorn_d1, hfu, ← Category.assoc, SSet.horn.ι_ι, hδ1σ0]
    · have hgv : v ≫ M.projection = 𝟙 Δ[1] := by dsimp only [v]; rw [Category.assoc, G.edge_over]
      have hδ0σ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
            stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 Δ[1]
        rw [← stdSimplex.map_comp]
        have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
        rw [h, CategoryTheory.Functor.map_id]
      change SSet.horn.ι (2 : Fin 3) (0 : Fin 3) (by decide) ≫ hornMap ≫ M.projection =
        SSet.horn.ι (2 : Fin 3) (0 : Fin 3) (by decide) ≫ (horn 2 2).ι ≫ stdSimplex.σ (0 : Fin 2)
      rw [← Category.assoc, hHorn_d0, hgv, ← Category.assoc, SSet.horn.ι_ι, hδ0σ0]⟩
  have hLast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 0 ≫ hornMap = v := by
    have hEq : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 =
        SSet.horn.ι (Fin.last (0 + 0 + 2)) (0 : Fin 3) (by decide) := by
      apply (cancel_mono (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι).1
      rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion, SSet.horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      ext j; fin_cases j <;> rfl
    rw [hEq]
    exact hHorn_d0
  obtain ⟨⟨lτ⟩⟩ := (isCartesianEdge_iff_hasLift_lastOuterHorn M.projection v).1 (hG d₀) 0 hHornSq hLast
  let τ : (Δ[2] : SSet.{u}) ⟶ M.total := lτ.l
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = v := by
    rw [← SSet.horn.ι_ι (Fin.last (0 + 0 + 2)) (0 : Fin 3) (by decide), Category.assoc,
      lτ.fac_left]
    exact hHorn_d0
  have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ = u := by
    rw [← SSet.horn.ι_ι (Fin.last (0 + 0 + 2)) (1 : Fin 3) (by decide), Category.assoc,
      lτ.fac_left]
    exact hHorn_d1
  let ηM : (Δ[1] : SSet.{u}) ⟶ M.total := stdSimplex.δ (2 : Fin 3) ≫ τ
  have hηM_proj : ηM ≫ M.projection = SSet.const (iv 0) := by
    dsimp only [ηM]
    rw [Category.assoc, lτ.fac_right]
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = SSet.const (iv 0)
    rw [← stdSimplex.map_comp]
    have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by decide
    rw [h]
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro j; rfl
  have hηM0 : ηM.app (op ⦋0⦌) (iv 0) = M.sourceInclusion.app (op ⦋0⦌) c := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ ηM = stdSimplex.δ (1 : Fin 2) ≫ u := by
      dsimp only [ηM]; rw [← hτ1, ← Category.assoc, ← Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
    rw [hu0] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  have hηM1 : ηM.app (op ⦋0⦌) (iv 1) = M.sourceInclusion.app (op ⦋0⦌) d₀.val := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ ηM = stdSimplex.δ (1 : Fin 2) ≫ v := by
      dsimp only [ηM]; rw [← hτ0, ← Category.assoc, ← Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
    rw [hv0] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  -- Step 2: Lift `ηM` along the fully faithful `M.sourceInclusion : C ⟶ M.total` to an edge `η : Δ[1] ⟶ C`
  obtain ⟨ffSrcInc⟩ := hSrcIncFF.ordinary
  let mM : (SSet.mapHomotopyCategory M.sourceInclusion).obj (SSet.HomotopyCategory.mk c) ⟶
      (SSet.mapHomotopyCategory M.sourceInclusion).obj (SSet.HomotopyCategory.mk d₀.val) :=
    SSet.HomotopyCategory.homMk (SSet.Edge.mk (SSet.yonedaEquiv ηM)
      ((edgeOfSimplicialMap ηM).src_eq.trans hηM0)
      ((edgeOfSimplicialMap ηM).tgt_eq.trans hηM1))
  let mC : SSet.HomotopyCategory.mk c ⟶ SSet.HomotopyCategory.mk d₀.val :=
    ffSrcInc.preimage mM
  let E := (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor
  obtain ⟨g₀, hg₀⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (E.map mC)
  let gEdge : C.Edge c d₀.val := SSet.Edge.ofTruncated g₀
  have hgEdge : SSet.HomotopyCategory.homMk gEdge = mC := by
    apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory C)).functor.map_injective
    change E.map (SSet.HomotopyCategory.homMk gEdge) = E.map mC
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
    exact hg₀
  let η : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm gEdge.edge
  have hη0 : η.app (op ⦋0⦌) (iv 0) = c := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ η = SSet.const c := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
      dsimp only [η]; rw [Equiv.apply_symm_apply]; exact gEdge.src_eq
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
  have hη1 : η.app (op ⦋0⦌) (iv 1) = d₀.val := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ η = SSet.const d₀.val := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
      dsimp only [η]; rw [Equiv.apply_symm_apply]; exact gEdge.tgt_eq
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
  have hη_mem : P (SSet.HomotopyCategory.mk (η.app (op ⦋0⦌) (iv 1))) := by
    rw [hη1]
    exact (mem_fullSubcategory_obj_zero P d₀.val).1 d₀.property
  -- `η ≫ M.sourceInclusion` has the same `homotopyEnrichmentEdge` as `ηM`!
  have hη_eq_ηM :
      ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)) =
      eqToHom (by
        congr 1; apply congrArg (vtx M.total)
        change (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0) = ηM.app (op ⦋0⦌) (iv 0)
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hη0, hηM0]) ≫
      ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge ηM) ≫
      eqToHom (by
        congr 1; apply congrArg (vtx M.total)
        change ηM.app (op ⦋0⦌) (iv 1) = (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 1)
        rw [hηM1, show (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 1) =
          M.sourceInclusion.app (op ⦋0⦌) (η.app (op ⦋0⦌) (iv 1)) from rfl, hη1]) := by
    rw [hoToForgetEnrichment_homMk_edge, hoToForgetEnrichment_homMk_edge]
    have hmap : SSet.HomotopyCategory.homMk (gEdge.map M.sourceInclusion) = mM := by
      change (SSet.mapHomotopyCategory M.sourceInclusion).map (SSet.HomotopyCategory.homMk gEdge) = mM
      rw [hgEdge, ffSrcInc.map_preimage]
    have h1 : SSet.HomotopyCategory.homMk (edgeOfSimplicialMap (η ≫ M.sourceInclusion)) =
        eqToHom (congrArg SSet.HomotopyCategory.mk (by
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hη0])) ≫
        SSet.HomotopyCategory.homMk (gEdge.map M.sourceInclusion) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk (by
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hη1])).symm := by
      have hAux : ∀ {a b : M.total _⦋0⦌}
          (ha : a = M.sourceInclusion.app (op ⦋0⦌) c)
          (hb : b = M.sourceInclusion.app (op ⦋0⦌) d₀.val) (e : M.total.Edge a b),
          e.edge = (gEdge.map M.sourceInclusion).edge →
          SSet.HomotopyCategory.homMk e =
            eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫
            SSet.HomotopyCategory.homMk (gEdge.map M.sourceInclusion) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hb).symm := by
        intro a b ha hb e he; subst ha hb
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; congr 1; ext; exact he
      exact hAux (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hη0])
        (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hη1]) _ (by
          change SSet.yonedaEquiv (η ≫ M.sourceInclusion) = M.sourceInclusion.app (op ⦋1⦌) gEdge.edge
          rw [SSet.yonedaEquiv_comp]; dsimp only [η]; rw [Equiv.apply_symm_apply])
    have h2 : SSet.HomotopyCategory.homMk (edgeOfSimplicialMap ηM) =
        eqToHom (congrArg SSet.HomotopyCategory.mk hηM0) ≫ mM ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hηM1).symm := by
      have hAux : ∀ {a b : M.total _⦋0⦌}
          (ha : a = M.sourceInclusion.app (op ⦋0⦌) c)
          (hb : b = M.sourceInclusion.app (op ⦋0⦌) d₀.val) (e : M.total.Edge a b),
          e.edge = SSet.yonedaEquiv ηM →
          SSet.HomotopyCategory.homMk e =
            eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫ mM ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hb).symm := by
        intro a b ha hb e he; subst ha hb
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; congr 1; ext; exact he
      exact hAux hηM0 hηM1 _ rfl
    rw [h1, h2, hmap, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  -- Step 3: Verify `IsLocalizationMorphism P η` by chasing the enriched square in `H`!
  refine ⟨η, hη0, (isLocalizationMorphism_iff P η).2 ⟨hη_mem, fun e he ↦ ?_⟩⟩
  let e₀ : C₀ _⦋0⦌ := ⟨e, (mem_fullSubcategory_obj_zero P e).2 he⟩
  let w : (Δ[1] : SSet.{u}) ⟶ M.total := IntervalCorrespondence.intervalEdge e₀ ≫ G.hom
  -- 3a: In `C₀ ⊗ Δ[1]`, `hMap (intervalFace 0) ≫ postWhisker (intervalEdge e₀) = hMap (intervalFace 1) ≫ preWhisker (intervalEdge d₀)`
  have hIE := @intervalEdge_app_zero.{u} C₀
  have hIF := @intervalFace_app_zero.{u} C₀
  have hCylSq := cylinder_square_enriched d₀ e₀
  -- 3b: Push `hCylSq` forward along `G.hom : C₀ ⊗ Δ[1] ⟶ M.total`!
  have hGSq :
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
        (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)) ≫
        eHomWhiskerLeft H
          (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (v.app (op ⦋0⦌) (iv 0))))
          (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment M.total)
            (SimplicialMap.homotopyEnrichmentEdge w)) =
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        M.targetInclusion (x := d₀) (y := e₀)
        (s := v.app (op ⦋0⦌) (iv 1)) (t := w.app (op ⦋0⦌) (iv 1))
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) d₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) e₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)) ≫
        eHomWhiskerRight H
          (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment M.total)
            (SimplicialMap.homotopyEnrichmentEdge v))
          (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) := by
    have h1 := congrArg (· ≫ (L_H).map (realizedHomMap coherentRealization
      coherentRealizationObjectsIso G.hom
      (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
      (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
      rfl rfl)) hCylSq
    have hcomp0 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
      coherentRealizationObjectsIso G.atSource (x := d₀) (y := e₀)
      ((hIF d₀ 0).trans (hIE d₀ 0).symm) ((hIF e₀ 0).trans (hIE e₀ 0).symm)
      rfl rfl
      (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        rw [← h, hIF, ← hIE])
      (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        rw [← h, hIF, ← hIE]))
    have hcomp1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
      coherentRealizationObjectsIso G.atTarget (x := d₀) (y := e₀)
      ((hIF d₀ 1).trans (hIE d₀ 1).symm) ((hIF e₀ 1).trans (hIE e₀ 1).symm)
      rfl rfl
      (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) d₀
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        rw [← h, hIF, ← hIE])
      (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) e₀
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        rw [← h, hIF, ← hIE]))
    rw [Functor.map_comp] at hcomp0 hcomp1
    have hL' :
        ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (IntervalCorrespondence.intervalFace C₀ 0) (x := d₀) (y := e₀)
          (s := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
          (t := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 0))
          ((hIF d₀ 0).trans (hIE d₀ 0).symm) ((hIF e₀ 0).trans (hIE e₀ 0).symm)) ≫
          eHomWhiskerLeft H
            (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
              (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))))
            (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
              (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge e₀)))) ≫
          (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso G.hom
            (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
            (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)) rfl rfl) =
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
          (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)) ≫
          eHomWhiskerLeft H
            (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
              (vtx M.total (v.app (op ⦋0⦌) (iv 0))))
            (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment M.total)
              (SimplicialMap.homotopyEnrichmentEdge w)) := by
      rw [Category.assoc,
        hMap_postWhisker G.hom (IntervalCorrespondence.intervalEdge e₀)
          ((IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0)),
        ← Category.assoc ((L_H).map _)]
      exact congrArg (· ≫ _) hcomp0
    have hR' :
        ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          (IntervalCorrespondence.intervalFace C₀ 1) (x := d₀) (y := e₀)
          (s := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 1))
          (t := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))
          ((hIF d₀ 1).trans (hIE d₀ 1).symm) ((hIF e₀ 1).trans (hIE e₀ 1).symm)) ≫
          eHomWhiskerRight H
            (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
              (SimplicialMap.homotopyEnrichmentEdge (IntervalCorrespondence.intervalEdge d₀)))
            (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment (C₀ ⊗ Δ[1]))
              (vtx (C₀ ⊗ Δ[1]) ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1))))) ≫
          (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso G.hom
            (x := (IntervalCorrespondence.intervalEdge d₀).app (op ⦋0⦌) (iv 0))
            (y := (IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)) rfl rfl) =
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          M.targetInclusion (x := d₀) (y := e₀)
          (s := v.app (op ⦋0⦌) (iv 1)) (t := w.app (op ⦋0⦌) (iv 1))
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) d₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) e₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)) ≫
          eHomWhiskerRight H
            (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment M.total)
              (SimplicialMap.homotopyEnrichmentEdge v))
            (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
              (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) := by
      rw [Category.assoc,
        hMap_preWhisker G.hom (IntervalCorrespondence.intervalEdge d₀)
          ((IntervalCorrespondence.intervalEdge e₀).app (op ⦋0⦌) (iv 1)),
        ← Category.assoc ((L_H).map _)]
      exact congrArg (· ≫ _) hcomp1
    exact hL'.symm.trans (h1.trans hR')
  -- 3c: `postWhisker w` at `u(0) = M.sourceInclusion(c)` is an isomorphism (since `w` is `M`-Cartesian!)
  have hw_iso : IsIso (eHomWhiskerLeft H
      (ForgetEnrichment.of H (vtx M.total (M.sourceInclusion.app (op ⦋0⦌) c)))
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))) :=
    isIso_postWhisker_of_isPCartesianEdge_deltaOne M.projection w
      (by dsimp only [w]; rw [Category.assoc, G.edge_over]) (hG e₀)
      (M.sourceInclusion.app (op ⦋0⦌) c) (by
        rw [← SSet.const_comp, Category.assoc, IntervalCorrespondence.sourceInclusion, Category.assoc,
          pullback.condition, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const,
          SSet.comp_const])
  -- 3d: `preWhisker u` at `w(1) = M.targetInclusion(e₀)` is an isomorphism (since `u` is `M`-coCartesian!)
  have hu_iso : IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u))
      (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) := by
    let pOp : M.total.op ⟶ Δ[1] := opFunctor.map M.projection ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom
    have : InnerFibration (opFunctor.map M.projection) :=
      (innerFibration_iff _).2
        ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations M.projection).1
          ((innerFibration_iff M.projection).1 inferInstance))
    have : InnerFibration pOp := by
      rw [innerFibration_iff]
      exact innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 inferInstance)
        (innerFibrations.of_isIso _)
    have : M.total.op.Quasicategory := quasicategory_op
    have hu_over : opEdgeMap u ≫ pOp = 𝟙 (Δ[1] : SSet.{u}) := by
      dsimp only [opEdgeMap, pOp, u]
      rw [Category.assoc, ← opFunctor.map_comp_assoc, Category.assoc, F.edge_over,
        opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]
    have hu_cartOp : IsPCartesianEdge pOp (opEdgeMap u) :=
      (isCartesianEdge_comp_iso_iff (stdSimplex.opIso.{u} ⦋1⦌)).2 (hF c)
    let z : M.total _⦋0⦌ := w.app (op ⦋0⦌) (iv 1)
    have hz_proj : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ M.total) ≫ M.projection = deltaOneOne := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ w = SSet.const z := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const]
      rw [← h1, Category.assoc]
      have hw_over : w ≫ M.projection = 𝟙 Δ[1] := by dsimp only [w]; rw [Category.assoc, G.edge_over]
      rw [hw_over, Category.comp_id, stdSimplex.δ_zero_eq_const]
    have hzp : (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{u}) ⟶ M.total.op) ≫ pOp =
        stdSimplex.δ (1 : Fin 2) := by
      have h1 : opFunctor.map ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ M.total) ≫ M.projection) ≫
          (stdSimplex.opIso.{u} ⦋1⦌).hom = (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneZero.{u} := by
        rw [hz_proj, op_deltaOneOne_comp_opIso]
      rw [opFunctor.map_comp, Category.assoc] at h1
      have h2 := congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h1
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h2
      dsimp only [deltaOneZero] at h2
      rw [← stdSimplex.δ_one_eq_const] at h2
      refine Eq.trans ?_ h2
      congr 1
    rw [← isIso_eHomWhiskerRight_iff_op_postWhisker u z]
    exact isIso_postWhisker_of_isPCartesianEdge_deltaOne pOp (opEdgeMap u) hu_over hu_cartOp
      (SSet.opObjEquiv.symm z) hzp
  -- 3e: Combine `hGSq` with `preWhisker (η ≫ M.sourceInclusion)` and 2-simplex `τ`!
  have hv0_eq : v.app (op ⦋0⦌) (iv 0) = (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 1) := by
    have h := congrArg SSet.yonedaEquiv hv0
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h.trans (by
      rw [show (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 1) =
        M.sourceInclusion.app (op ⦋0⦌) (η.app (op ⦋0⦌) (iv 1)) from rfl, hη1])
  have hu1_eq : v.app (op ⦋0⦌) (iv 1) = u.app (op ⦋0⦌) (iv 1) := by
    have h1 := congrArg SSet.yonedaEquiv hv1
    have h2 := congrArg SSet.yonedaEquiv hu1
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h1 h2
    exact h1.trans h2.symm
  have hu0_eq : u.app (op ⦋0⦌) (iv 0) = (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0) := by
    have h := congrArg SSet.yonedaEquiv hu0
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h.trans (by
      rw [show (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0) =
        M.sourceInclusion.app (op ⦋0⦌) (η.app (op ⦋0⦌) (iv 0)) from rfl, hη0])
  have h2Simp := homotopyEnrichmentEdge_comp_of_twoSimplex τ
  have hPreComp :
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge v))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) ≫
        eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hv0_eq) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) =
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hu1_eq) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) ≫
        eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hu0_eq) := by
    have hη_eq : ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)) ≫
        eqToHom (congrArg (fun t ↦ ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t)) hv0_eq.symm) ≫
        ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge v) =
      eqToHom (congrArg (fun t ↦ ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t)) hu0_eq.symm) ≫
        ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u) ≫
        eqToHom (congrArg (fun t ↦ ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t)) hu1_eq.symm) := by
      have hTr : ∀ {v' u' : (Δ[1] : SSet.{u}) ⟶ M.total}
          (hv' : stdSimplex.δ (0 : Fin 3) ≫ τ = v') (hu' : stdSimplex.δ (1 : Fin 3) ≫ τ = u'),
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge ηM) ≫
            eqToHom (by subst hv'; rfl)) ≫
            ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge v') =
          eqToHom (by subst hu'; rfl) ≫
            ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u') ≫
            eqToHom (by subst hv' hu'; rfl) := by
        intro v' u' hv' hu'; subst hv' hu'; exact h2Simp
      have hT := hTr hτ0 hτ1
      rw [hη_eq_ηM]
      simp only [Category.assoc, eqToHom_trans_assoc]
      rw [← Category.assoc (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge ηM)),
        hT]
      simp only [eqToHom_trans_assoc]
    have hClean : ∀ {a a' b b' c' d' w₀ : ForgetEnrichment H (SimplicialMap.homotopyEnrichment M.total)}
        (ha : a = a') (hb : b = b') (hc : c' = d')
        (f₁ : a ⟶ b) (f₂ : b' ⟶ d') (f₃ : a' ⟶ c'),
        f₁ ≫ eqToHom hb ≫ f₂ = eqToHom ha ≫ f₃ ≫ eqToHom hc →
        eHomWhiskerRight H f₂ w₀ ≫ eqToHom (by rw [hb]) ≫ eHomWhiskerRight H f₁ w₀ =
          eqToHom (by rw [hc]) ≫ eHomWhiskerRight H f₃ w₀ ≫ eqToHom (by rw [ha]) := by
      intro a a' b b' c' d' w₀ ha hb hc f₁ f₂ f₃ h
      subst ha hb hc
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h ⊢
      rw [← h, eHomWhiskerRight_comp]
    exact hClean _ _ _ _ _ _ hη_eq
  -- Now compare the two paths around the big diagram:
  have hBig := congrArg (· ≫
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hv0_eq) ≫
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
        (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hGSq
  rw [Category.assoc, Category.assoc, hPreComp] at hBig
  -- Commute `postWhisker w` and `preWhisker (η ≫ M.sourceInclusion)` on LHS of `hBig`!
  have hComm :
      eHomWhiskerLeft H (ForgetEnrichment.of H (vtx M.total (v.app (op ⦋0⦌) (iv 0))))
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w)) ≫
        eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hv0_eq) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) =
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hv0_eq) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0)))) ≫
        eHomWhiskerLeft H (ForgetEnrichment.of H (vtx M.total ((η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0))))
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w)) := by
    have hExch : ∀ {a b b' c' d' : ForgetEnrichment H (SimplicialMap.homotopyEnrichment M.total)}
        (hb : b = b') (f : a ⟶ b) (g : c' ⟶ d'),
        eHomWhiskerLeft H b' g ≫ eqToHom (by rw [hb]) ≫ eHomWhiskerRight H f d' =
          eqToHom (by rw [hb]) ≫ eHomWhiskerRight H f c' ≫ eHomWhiskerLeft H a g := by
      intro a b b' c' d' hb f g; subst hb
      simp only [eqToHom_refl, Category.id_comp]
      exact eHom_whisker_exchange H f g
    exact hExch (congrArg (fun t ↦ ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
        (vtx M.total t)) hv0_eq.symm)
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))
  -- RHS of `hBig` is an isomorphism!
  have hIsoTgt : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      M.targetInclusion (x := d₀) (y := e₀)
      (s := v.app (op ⦋0⦌) (iv 1)) (t := w.app (op ⦋0⦌) (iv 1))
      (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) d₀
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        rw [← h, hIF, ← hIE]; rfl)
      (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) e₀
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        rw [← h, hIF, ← hIE]; rfl))) := by
    have hSub := (SimplicialMap.isFullyFaithful_iff (L_H) M.targetInclusion).1 hTgtIncFF d₀ e₀
    have hTr : ∀ {s t : M.total _⦋0⦌}
        (hs : M.targetInclusion.app (op ⦋0⦌) d₀ = s)
        (ht : M.targetInclusion.app (op ⦋0⦌) e₀ = t),
        IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          M.targetInclusion (x := d₀) (y := e₀) (s := s) (t := t) hs ht)) := by
      intro s t hs ht; subst hs ht; exact hSub
    exact hTr _ _
  have hIsoRHS : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        M.targetInclusion (x := d₀) (y := e₀)
        (s := v.app (op ⦋0⦌) (iv 1)) (t := w.app (op ⦋0⦌) (iv 1))
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) d₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atTarget (op ⦋0⦌)) e₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)) ≫
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hu1_eq) ≫
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u))
        (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 1)))) ≫
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 1))))) hu0_eq)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoTgt
      (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hu_iso inferInstance))
  rw [hComm] at hBig
  have hIsoLHS : IsIso (((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
        (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)) ≫
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hv0_eq) ≫
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
        (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) ≫
      eHomWhiskerLeft H (ForgetEnrichment.of H (vtx M.total ((η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0))))
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))) := by
    have h0 : IsIso _ := hBig.symm ▸ hIsoRHS
    have hAssoc :
        ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
          (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)) ≫
        eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hv0_eq) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) ≫
        eHomWhiskerLeft H (ForgetEnrichment.of H (vtx M.total ((η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0))))
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w)) =
        (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
          (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)) ≫
        eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hv0_eq) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0)))) ≫
        eHomWhiskerLeft H (ForgetEnrichment.of H (vtx M.total ((η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0))))
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w)) := by
      simp only [Category.assoc]
    exact hAssoc.symm ▸ h0
  -- Cancel `postWhisker w` on the right!
  have hw_iso' : IsIso (eHomWhiskerLeft H
      (ForgetEnrichment.of H (vtx M.total ((η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0))))
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))) := by
    have hTransport : ∀ {a : M.total _⦋0⦌} (ha : M.sourceInclusion.app (op ⦋0⦌) c = a),
        IsIso (eHomWhiskerLeft H (ForgetEnrichment.of H (vtx M.total a))
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w))) := by
      intro a ha; subst ha; exact hw_iso
    exact hTransport (by
      rw [show (η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0) =
        M.sourceInclusion.app (op ⦋0⦌) (η.app (op ⦋0⦌) (iv 0)) from rfl, hη0])
  have hIsoPreM0 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
        (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)
        (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          rw [← h, hIF, ← hIE]; rfl)) ≫
      eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
          (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hv0_eq) ≫
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
        (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) :=
    IsIso.of_isIso_comp_right _
      (eHomWhiskerLeft H
        (ForgetEnrichment.of H (vtx M.total ((η ≫ M.sourceInclusion).app (op ⦋0⦌) (iv 0))))
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge w)))
  have hPreW : IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
      (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) := by
    let fLeft :=
      (L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
          ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
          (s := v.app (op ⦋0⦌) (iv 0)) (t := w.app (op ⦋0⦌) (iv 0))
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) d₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)
          (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app G.atSource (op ⦋0⦌)) e₀
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
            rw [← h, hIF, ← hIE]; rfl)) ≫
        eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
            (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hv0_eq)
    have hSub : IsIso fLeft := by
      have hSub' : ∀ {s₁ s₂ : M.total _⦋0⦌}
          (hs₁ : ((fullSubcategory C P).ι ≫ M.sourceInclusion).app (op ⦋0⦌) d₀ = s₁)
          (hs₂ : s₁ = s₂)
          (ht : ((fullSubcategory C P).ι ≫ M.sourceInclusion).app (op ⦋0⦌) e₀ = w.app (op ⦋0⦌) (iv 0)),
          IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
              ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
              (s := s₁) (t := w.app (op ⦋0⦌) (iv 0)) hs₁ ht) ≫
            eqToHom (congrArg (fun t ↦ (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
                (vtx M.total t) ⟶[H] ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment M.total)
                (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) hs₂)) := by
        intro s₁ s₂ hs₁ hs₂ ht; subst hs₁ hs₂
        simp only [eqToHom_refl, Category.comp_id]
        have hFF : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
            ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀) rfl rfl)) := by
          have h1 := congrArg (L_H).map (realizedHomMap_comp coherentRealization
            coherentRealizationObjectsIso (rfl : (fullSubcategory C P).ι ≫ M.sourceInclusion = _)
            (x := d₀) (y := e₀) rfl rfl rfl rfl rfl rfl)
          rw [Functor.map_comp] at h1
          have hI1 := (SimplicialMap.isFullyFaithful_iff (L_H) _).1
            (isFullyFaithful_fullSubcategory_ι P) d₀ e₀
          have hI2 := (SimplicialMap.isFullyFaithful_iff (L_H) _).1 hSrcIncFF d₀.val e₀.val
          exact h1 ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hI1 hI2
        have hTrT : ∀ {t : M.total _⦋0⦌}
            (ht' : ((fullSubcategory C P).ι ≫ M.sourceInclusion).app (op ⦋0⦌) e₀ = t),
            IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
              ((fullSubcategory C P).ι ≫ M.sourceInclusion) (x := d₀) (y := e₀)
              (s := _) (t := t) rfl ht')) := by
          intro t ht'; subst ht'; exact hFF
        exact hTrT ht
      exact hSub' _ hv0_eq _
    have hIsoPreM0' : IsIso (fLeft ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total (w.app (op ⦋0⦌) (iv 0))))) := by
      dsimp only [fLeft]
      rw [Category.assoc]
      exact hIsoPreM0
    exact IsIso.of_isIso_comp_left fLeft _
  -- Factor through `M.sourceInclusion` using `hMap_preWhisker`!
  have hFactor := hMap_preWhisker M.sourceInclusion η e
  have hIsoSrc0 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      M.sourceInclusion (x := η.app (op ⦋0⦌) (iv 0)) (y := e) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff (L_H) M.sourceInclusion).1 hSrcIncFF _ _
  have hIsoSrc1 : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      M.sourceInclusion (x := η.app (op ⦋0⦌) (iv 1)) (y := e) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff (L_H) M.sourceInclusion).1 hSrcIncFF _ _
  have hw0_eq : w.app (op ⦋0⦌) (iv 0) = M.sourceInclusion.app (op ⦋0⦌) e := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ w = SSet.const e ≫ M.sourceInclusion := by
      dsimp only [w]
      rw [← Category.assoc]
      have h2 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge e₀ =
          (SSet.const e₀ : (Δ[0] : SSet.{u}) ⟶ C₀) ≫ IntervalCorrespondence.intervalFace C₀ 0 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const]
        · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const,
            stdSimplex.δ_one_eq_const]
      rw [h2, Category.assoc, G.atSource, ← Category.assoc, SSet.const_comp]
      rfl
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  have hPreM_only : IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
      (ForgetEnrichment.of H (vtx M.total (M.sourceInclusion.app (op ⦋0⦌) e)))) := by
    have hTrW : ∀ {b : M.total _⦋0⦌} (hb : w.app (op ⦋0⦌) (iv 0) = b),
        IsIso (eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
          (ForgetEnrichment.of H (vtx M.total b))) := by
      intro b hb; subst hb; exact hPreW
    exact hTrW hw0_eq
  have hIsoPreM'' : IsIso ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        M.sourceInclusion (x := η.app (op ⦋0⦌) (iv 1)) (y := e) rfl rfl) ≫
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (η ≫ M.sourceInclusion)))
        (ForgetEnrichment.of H (vtx M.total (M.sourceInclusion.app (op ⦋0⦌) e)))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoSrc1 hPreM_only
  rw [← hFactor] at hIsoPreM''
  exact IsIso.of_isIso_comp_right _
    ((L_H).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      M.sourceInclusion (x := η.app (op ⦋0⦌) (iv 0)) (y := e) rfl rfl))

/-- **HTT Proposition 5.2.7.8**: for a full subcategory `C₀ = fullSubcategory C P` of an
∞-category `C`, the following are equivalent:
1. `C₀` is a reflective subcategory of `C` (i.e. `C₀.ι : C₀ ⟶ C` admits a left adjoint),
2. every object `c` of `C` admits a `C₀`-localization morphism `f : c → d`. -/
theorem isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory) :
    IsReflectiveSubcategory P ↔
      ∀ c : C _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
        f.app (op ⦋0⦌) (iv 0) = c ∧ IsLocalizationMorphism P f :=
  ⟨forall_exists_isLocalizationMorphism_of_isReflectiveSubcategory P,
   isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P⟩

/-! ### Section 6: Final objects form a reflective subcategory (HTT Example 5.2.7.10) -/

/-- **HTT Example 5.2.7.10**: let `C` be an ∞-category that admits a final object. Then the full
subcategory `fullSubcategory C (hFinal C)` spanned by the final objects of `C` is reflective. -/
theorem isReflectiveSubcategory_hFinal_of_exists_isHFinal {C : SSet.{u}} [C.Quasicategory]
    (h : ∃ y : C _⦋0⦌, SimplicialMap.IsHFinal y) :
    IsReflectiveSubcategory (hFinal C) := by
  rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism]
  obtain ⟨y, hy⟩ := h
  have hyFin : IsFinal C y := (SimplicialMap.isHFinal_iff_isFinal y).1 hy
  have hTriv : trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hyFin
  intro c
  -- Lift `c : Δ[0] ⟶ C` along the trivial Kan fibration `C_{/y} ⟶ C` to obtain an edge `f : c → y`
  have hInit : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]; exact Subcomplex.isInitialBot
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have hLift : HasLiftingProperty (SSet.boundary 0).ι
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :=
    hTriv _ (by rw [monomorphisms.iff]; infer_instance)
  have sq : CommSq (hInit.to _) (SSet.boundary 0).ι
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.const c) := ⟨hInit.hom_ext _ _⟩
  obtain ⟨l⟩ := hLift.sq_hasLift sq |>.exists_lift
  let f : (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0] l.l).val
  have hf0 : f.app (op ⦋0⦌) (iv 0) = c := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const c := by
      dsimp only [f]
      rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc,
        ← simplicialOvercategoryProjection_homEquiv, l.fac_right]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
  have hf1 : f.app (op ⦋0⦌) (iv 1) = y := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const y := by
      dsimp only [f]
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
      exact (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0] l.l).property
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
  refine ⟨f, hf0, (isLocalizationMorphism_iff (hFinal C) f).2 ⟨?_, fun e he ↦ ?_⟩⟩
  · change SimplicialMap.IsHFinal (f.app (op ⦋0⦌) (iv 1))
    rw [hf1]
    exact hy
  · -- Any morphism between two terminal objects of `H` is an isomorphism!
    have he' : SimplicialMap.IsHFinal e := he
    obtain ⟨t₁⟩ := he' (vtx C (f.app (op ⦋0⦌) (iv 1)))
    obtain ⟨t₀⟩ := he' (vtx C (f.app (op ⦋0⦌) (iv 0)))
    exact ⟨⟨t₁.from _, t₁.hom_ext _ _, t₀.hom_ext _ _⟩⟩

/-! ### Section 7: Pullbacks of reflective subcategories along coCartesian fibrations (HTT Corollary 5.2.7.11) -/

private theorem isCocartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (hp : IsCocartesianEdge p e)
    (hq : IsCocartesianEdge q (e ≫ p)) : IsCocartesianEdge (p ≫ q) e := by
  change IsCartesianEdge (opFunctor.map (p ≫ q)) (opEdgeMap e)
  rw [opFunctor.map_comp]
  exact isCartesianEdge_comp (opFunctor.map p) (opFunctor.map q) (opEdgeMap e) hp
    (by rwa [← LeanFormalizations.Quasicategories.opEdgeMap_comp])

/-- **HTT Corollary 5.2.7.11 (subcomplex form)**: let `p : C ⟶ D` be a coCartesian fibration of
∞-categories, and let `D₀ = fullSubcategory D P ⊆ D` be a reflective subcategory. Then the full
subcategory `C₀ = fullSubcategory C (fun x ↦ P ((mapHomotopyCategory p).obj x))` spanned by
objects of `C` whose image lies in `D₀` is reflective in `C`. -/
theorem IsCocartesianFibration.isReflectiveSubcategory_preimage
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : C ⟶ D} (hp : IsCocartesianFibration p)
    (P : ObjectProperty D.HomotopyCategory) (hP : IsReflectiveSubcategory P) :
    IsReflectiveSubcategory (fun x : C.HomotopyCategory ↦ P ((SSet.mapHomotopyCategory p).obj x)) := by
  let Q : ObjectProperty C.HomotopyCategory := fun x ↦ P ((SSet.mapHomotopyCategory p).obj x)
  -- Induced map `pLoc : locTotal C Q ⟶ locTotal D P` fitting into a strict pullback square with `p`
  let pLoc : localizationCorrespondenceTotal C Q ⟶ localizationCorrespondenceTotal D P :=
    Subcomplex.lift ((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hfst : (((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))).app
          (op ⦋0⦌) v).1 = p.app (op ⦋0⦌) v.val.1 := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))) ≫ fst D Δ[1] =
            (localizationCorrespondenceSubcomplex C Q).ι ≫ fst C Δ[1] ≫ p by
              rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]) (op ⦋0⦌)) v
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
      have hsnd : (((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))).app
          (op ⦋0⦌) v).2 = v.val.2 := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))) ≫ snd D Δ[1] =
            (localizationCorrespondenceSubcomplex C Q).ι ≫ snd C Δ[1] by
              rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]) (op ⦋0⦌)) v
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
      change stdSimplex.obj₀Equiv
          ((((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))).app (op ⦋0⦌) v).2) = 1 →
        P (SSet.HomotopyCategory.mk
          ((((localizationCorrespondenceSubcomplex C Q).ι ≫ (p ▷ (Δ[1] : SSet.{u}))).app (op ⦋0⦌) v).1))
      rw [hfst, hsnd]
      exact (mem_fullSubcategory_obj_zero (localizationSubcomplexProp C Q) v.val).1 v.property)
  have hpLoc_proj : pLoc ≫ localizationCorrespondenceProj D P = localizationCorrespondenceProj C Q := by
    dsimp only [pLoc, localizationCorrespondenceProj]
    rw [Subcomplex.lift_ι_assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  have hPb : IsPullback ((localizationCorrespondenceSubcomplex C Q).ι ≫ fst C Δ[1]) pLoc
      p ((localizationCorrespondenceSubcomplex D P).ι ≫ fst D Δ[1]) :=
    { w := by
        dsimp only [pLoc]
        rw [Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst]
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ Subcomplex.lift (lift s.fst (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])) (by
          apply range_le_fullSubcategory_of_vertices
          intro v
          have hfst : ((lift s.fst (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])).app
              (op ⦋0⦌) v).1 = s.fst.app (op ⦋0⦌) v := by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app
              (CartesianMonoidalCategory.lift_fst s.fst
                (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])) (op ⦋0⦌)) v
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
          have hsnd : ((lift s.fst (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])).app
              (op ⦋0⦌) v).2 = (s.snd.app (op ⦋0⦌) v).val.2 := by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app
              (CartesianMonoidalCategory.lift_snd s.fst
                (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])) (op ⦋0⦌)) v
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h; exact h
          change stdSimplex.obj₀Equiv
              ((lift s.fst (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])).app (op ⦋0⦌) v).2 = 1 →
            P (SSet.HomotopyCategory.mk (p.app (op ⦋0⦌)
              ((lift s.fst (s.snd ≫ (localizationCorrespondenceSubcomplex D P).ι ≫ snd D Δ[1])).app (op ⦋0⦌) v).1))
          rw [hfst, hsnd]
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋0⦌)) v
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcond
          rw [hcond]
          exact (mem_fullSubcategory_obj_zero (localizationSubcomplexProp D P) _).1
            (s.snd.app (op ⦋0⦌) v).property))
        (fun s ↦ by
          rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst])
        (fun s ↦ by
          apply (cancel_mono (localizationCorrespondenceSubcomplex D P).ι).1
          apply CartesianMonoidalCategory.hom_ext
          · dsimp only [pLoc]
            rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc,
              CartesianMonoidalCategory.whiskerRight_fst, Subcomplex.lift_ι_assoc,
              CartesianMonoidalCategory.lift_fst_assoc, s.condition, Category.assoc]
          · dsimp only [pLoc]
            rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc,
              CartesianMonoidalCategory.whiskerRight_snd, Subcomplex.lift_ι_assoc,
              CartesianMonoidalCategory.lift_snd, Category.assoc])
        (fun s m hm₁ hm₂ ↦ by
          apply (cancel_mono (localizationCorrespondenceSubcomplex C Q).ι).1
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
              CartesianMonoidalCategory.lift_fst, ← hm₁]
          · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
              CartesianMonoidalCategory.lift_snd, ← hm₂, Category.assoc]
            exact (congrArg (m ≫ ·) hpLoc_proj).symm)⟩ }
  -- Apply Proposition 5.2.7.8!
  rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism] at hP ⊢
  intro c
  obtain ⟨f, hf0, hfLoc⟩ := hP (p.app (op ⦋0⦌) c)
  have hpc : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ p = stdSimplex.δ (1 : Fin 2) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const, hf0]
  obtain ⟨e, he0, hep, heCocart⟩ :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).2 f (SSet.const c) hpc
  have he_src : e.app (op ⦋0⦌) (iv 0) = c := by
    have h := congrArg SSet.yonedaEquiv he0
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
  have he_tgt : Q (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 1))) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hep (op ⦋0⦌)) (iv 1)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    change P (SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) (e.app (op ⦋0⦌) (iv 1))))
    rw [h]
    exact hfLoc.1
  refine ⟨e, he_src, (isLocalizationMorphism_iff_isCocartesianEdge Q e he_tgt).2 ?_⟩
  rw [← hpLoc_proj]
  refine isCocartesianEdge_comp pLoc (localizationCorrespondenceProj D P) ?_ ?_
  · refine isCocartesianEdge_of_isPullback hPb (liftLocalizationEdge Q e he_tgt) ?_
    rw [liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_fst]
    exact heCocart
  · have hEq : liftLocalizationEdge Q e he_tgt ≫ pLoc = liftLocalizationEdge P f hfLoc.1 := by
      apply (cancel_mono (localizationCorrespondenceSubcomplex D P).ι).1
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [pLoc]
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, liftLocalizationEdge_ι_assoc,
          CartesianMonoidalCategory.lift_fst_assoc, hep, Category.assoc,
          liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_fst]
      · dsimp only [pLoc]
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_snd, liftLocalizationEdge_ι_assoc,
          CartesianMonoidalCategory.lift_snd, Category.assoc,
          liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_snd]
    rw [hEq]
    exact (isLocalizationMorphism_iff_isCocartesianEdge P f hfLoc.1).1 hfLoc

/-- **HTT Corollary 5.2.7.11 (pullback form)**: let `p : C ⟶ D` be a coCartesian fibration of
∞-categories and let `D₀ = fullSubcategory D P ⊆ D` be a reflective subcategory. Then the pullback
inclusion `pullback.fst p D₀.ι : C ×_D D₀ ⟶ C` admits a left adjoint. -/
theorem IsCocartesianFibration.exists_leftAdjoint_pullback_fullSubcategory
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : C ⟶ D} (hp : IsCocartesianFibration p)
    (P : ObjectProperty D.HomotopyCategory) (hP : IsReflectiveSubcategory P) :
    ∃ L : C ⟶ pullback p (fullSubcategory D P).ι,
      IsQuasicategoryLeftAdjoint L (pullback.fst p (fullSubcategory D P).ι) := by
  let Q : ObjectProperty C.HomotopyCategory := fun x ↦ P ((SSet.mapHomotopyCategory p).obj x)
  obtain ⟨L₀, M₀, ⟨F₀, hF₀⟩, ⟨G₀, hG₀⟩⟩ := hp.isReflectiveSubcategory_preimage P hP
  -- Strict isomorphism `e : fullSubcategory C Q ≅ pullback p (fullSubcategory D P).ι` over `C`
  let toD₀ : (fullSubcategory C Q : SSet.{u}) ⟶ (fullSubcategory D P : SSet.{u}) :=
    Subcomplex.lift ((fullSubcategory C Q).ι ≫ p) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      exact (mem_fullSubcategory_obj_zero Q v.val).1 v.property)
  let toPb : (fullSubcategory C Q : SSet.{u}) ⟶ pullback p (fullSubcategory D P).ι :=
    pullback.lift (fullSubcategory C Q).ι toD₀ (by dsimp only [toD₀]; rw [Subcomplex.lift_ι])
  let fromPb : pullback p (fullSubcategory D P).ι ⟶ (fullSubcategory C Q : SSet.{u}) :=
    Subcomplex.lift (pullback.fst p (fullSubcategory D P).ι) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := p) (g := (fullSubcategory D P).ι)) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcond
      change P (SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) ((pullback.fst p (fullSubcategory D P).ι).app (op ⦋0⦌) v)))
      rw [hcond]
      exact (mem_fullSubcategory_obj_zero P _).1 ((pullback.snd p (fullSubcategory D P).ι).app (op ⦋0⦌) v).property)
  let e : (fullSubcategory C Q : SSet.{u}) ≅ pullback p (fullSubcategory D P).ι :=
    { hom := toPb
      inv := fromPb
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory C Q).ι).1
        have h1 : fromPb ≫ (fullSubcategory C Q).ι = pullback.fst p (fullSubcategory D P).ι :=
          Subcomplex.lift_ι _ _
        have h2 : toPb ≫ pullback.fst p (fullSubcategory D P).ι = (fullSubcategory C Q).ι :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, h1, h2, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · have h1 : toPb ≫ pullback.fst p (fullSubcategory D P).ι = (fullSubcategory C Q).ι :=
            pullback.lift_fst _ _ _
          have h2 : fromPb ≫ (fullSubcategory C Q).ι = pullback.fst p (fullSubcategory D P).ι :=
            Subcomplex.lift_ι _ _
          rw [Category.assoc, h1, h2, Category.id_comp]
        · apply (cancel_mono (fullSubcategory D P).ι).1
          have h1 : toPb ≫ pullback.snd p (fullSubcategory D P).ι = toD₀ :=
            pullback.lift_snd _ _ _
          have h2 : toD₀ ≫ (fullSubcategory D P).ι = (fullSubcategory C Q).ι ≫ p :=
            Subcomplex.lift_ι _ _
          have h3 : fromPb ≫ (fullSubcategory C Q).ι = pullback.fst p (fullSubcategory D P).ι :=
            Subcomplex.lift_ι _ _
          rw [Category.assoc, Category.assoc, ← Category.assoc toPb, h1, h2, ← Category.assoc, h3,
            pullback.condition, Category.id_comp] }
  have he_fst : e.inv ≫ (fullSubcategory C Q).ι = pullback.fst p (fullSubcategory D P).ι := by
    dsimp only [e, fromPb]; exact Subcomplex.lift_ι _ _
  have : (pullback p (fullSubcategory D P).ι).Quasicategory := by
    have hInner : InnerFibration (pullback.fst p (fullSubcategory D P).ι) := by
      rw [innerFibration_iff]
      exact innerFibrations.of_isPullback
        (IsPullback.of_hasPullback p (fullSubcategory D P).ι).flip
        ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι P))
    exact quasicategory_of_innerFibration (pullback.fst p (fullSubcategory D P).ι)
  have : IsIso e.inv := e.isIso_inv
  let M : QuasicategoryAdjunction C (pullback p (fullSubcategory D P).ι) :=
    { total := M₀.total
      projection := M₀.projection
      source := M₀.source
      target := e.inv ≫ M₀.target
      sourceEquivalence := M₀.sourceEquivalence
      targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso e.inv) M₀.targetEquivalence
      sourceQuasicategory := M₀.sourceQuasicategory
      targetQuasicategory := inferInstance
      cartesian := M₀.cartesian
      cocartesian := M₀.cocartesian }
  refine ⟨L₀ ≫ e.hom, M, ?_, ?_⟩
  · refine ⟨{ hom := F₀.hom
              over := F₀.over
              atSource := F₀.atSource
              atTarget := by
                change IntervalCorrespondence.intervalFace C 1 ≫ F₀.hom =
                  (L₀ ≫ e.hom) ≫ (e.inv ≫ M₀.target) ≫ pullback.fst _ _
                rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
                exact F₀.atTarget }, hF₀⟩
  · let Ghom : pullback p (fullSubcategory D P).ι ⊗ (Δ[1] : SSet.{u}) ⟶ M₀.total :=
      (e.inv ▷ (Δ[1] : SSet.{u})) ≫ G₀.hom
    refine ⟨{ hom := Ghom
              over := by
                dsimp only [Ghom, M]
                rw [Category.assoc, G₀.over, CartesianMonoidalCategory.whiskerRight_snd]
              atSource := by
                dsimp only [Ghom, M]
                have h1 : IntervalCorrespondence.intervalFace (pullback p (fullSubcategory D P).ι) 0 ≫
                    (e.inv ▷ (Δ[1] : SSet.{u})) =
                    e.inv ≫ IntervalCorrespondence.intervalFace (fullSubcategory C Q : SSet.{u}) 0 := by
                  apply CartesianMonoidalCategory.hom_ext
                  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
                      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, Category.assoc,
                      CartesianMonoidalCategory.lift_fst, Category.comp_id]
                  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
                      CartesianMonoidalCategory.lift_snd, Category.assoc,
                      CartesianMonoidalCategory.lift_snd, SSet.comp_const]
                rw [← Category.assoc, h1, Category.assoc, G₀.atSource, ← Category.assoc, he_fst]
              atTarget := by
                dsimp only [Ghom, M]
                have h1 : IntervalCorrespondence.intervalFace (pullback p (fullSubcategory D P).ι) 1 ≫
                    (e.inv ▷ (Δ[1] : SSet.{u})) =
                    e.inv ≫ IntervalCorrespondence.intervalFace (fullSubcategory C Q : SSet.{u}) 1 := by
                  apply CartesianMonoidalCategory.hom_ext
                  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
                      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, Category.assoc,
                      CartesianMonoidalCategory.lift_fst, Category.comp_id]
                  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
                      CartesianMonoidalCategory.lift_snd, Category.assoc,
                      CartesianMonoidalCategory.lift_snd, SSet.comp_const]
                rw [← Category.assoc, h1, Category.assoc, G₀.atTarget]
                rfl }, fun y ↦ ?_⟩
    have hEdge : IntervalCorrespondence.intervalEdge y ≫ Ghom =
        IntervalCorrespondence.intervalEdge (e.inv.app (op ⦋0⦌) y) ≫ G₀.hom := by
      dsimp only [Ghom]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hEdge]
    exact hG₀ (e.inv.app (op ⦋0⦌) y)

end

end HigherToposTheory
