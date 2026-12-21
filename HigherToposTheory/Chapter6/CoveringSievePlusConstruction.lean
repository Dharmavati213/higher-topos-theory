module

public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.Presheaves
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan

/-!
# The covering-sieve plus construction

[HTT Construction 6.2.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=598),
April 2017, printed p. 580. The source and sieve projections are defined on
the full subcategory of the actual arrow pullback. The two extensions use
pointwise colimits and limits in small spaces, then assemble coherently on
the original presheaves. The final arrow of the source composite is the
left adjoint to restriction along `ρ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- The actual pullback of target evaluation and the covering-sieve projection. -/
abbrev arrowPullback : SSet.{u} :=
  pullback (arrowEndpoint C 1) (covForget J)

/-- Evaluation of the arrow coordinate of an object of the pullback. -/
abbrev arrow (x : (arrowPullback J) _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  (pullback.fst (arrowEndpoint C 1) (covForget J)).app (op ⦋0⦌) x

/-- The covering-sieve coordinate of an object of the pullback. -/
abbrev cover (x : (arrowPullback J) _⦋0⦌) : (covInfinityCat J) _⦋0⦌ :=
  (pullback.snd (arrowEndpoint C 1) (covForget J)).app (op ⦋0⦌) x

/-- The ordinary sieve on the target in the mounted description of `Cov(C)`. -/
@[expose]
def chosenCover (y : (covInfinityCat J) _⦋0⦌) :
    CovCat (infinityGrothendieckTopologyEquivHomotopy C J) :=
  nerveEquiv ((pullback.snd (nerveAdjunction.unit.app C)
    (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app
      (op ⦋0⦌) y)

theorem chosenCover_obj (y : (covInfinityCat J) _⦋0⦌) :
    (chosenCover J y).obj = HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y) := by
  rw [← nerveAdjunction_unit_vertex]
  exact (congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := nerveAdjunction.unit.app C)
      (g := nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))))
      (op ⦋0⦌)) y)).symm

theorem arrow_target (x : (arrowPullback J) _⦋0⦌) :
    (arrowEndpoint C 1).app (op ⦋0⦌) (arrow J x) =
      (covForget J).app (op ⦋0⦌) (cover J x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := arrowEndpoint C 1) (g := covForget J)) (op ⦋0⦌)) x

/-- Membership in the selected sieve, expressed in the mounted homotopy-category model. -/
@[expose]
def arrowInCover (x : (arrowPullback J) _⦋0⦌) : Prop :=
  (chosenCover J (cover J x)).sieve
    (HomotopyCategory.homMk (evaluatedEdge (arrow J x)) ≫
      eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x)).trans
        (chosenCover_obj J (cover J x)).symm))

/-- The predicate defining the full subcategory `C⁺`. -/
@[expose]
def objects : ObjectProperty (arrowPullback J).HomotopyCategory :=
  fun x ↦ arrowInCover J (HomotopyCategory.objEquiv x)

/-- The full subcategory `C⁺` of arrows belonging to their chosen covering sieve. -/
abbrev plusSite : SSet.{u} := fullSubcategory (arrowPullback J) (objects J)

/-- Source evaluation `e : C⁺ ⟶ C`. -/
@[expose]
def source : plusSite J ⟶ C :=
  (fullSubcategory _ (objects J)).ι ≫
    pullback.fst (arrowEndpoint C 1) (covForget J) ≫ arrowEndpoint C 0

/-- The projection `π : C⁺ ⟶ Cov(C)`. -/
@[expose]
def projection : plusSite J ⟶ covInfinityCat J :=
  (fullSubcategory _ (objects J)).ι ≫ pullback.snd (arrowEndpoint C 1) (covForget J)

theorem projection_covForget :
    projection J ≫ covForget J = (fullSubcategory _ (objects J)).ι ≫
      pullback.fst (arrowEndpoint C 1) (covForget J) ≫ arrowEndpoint C 1 := by
  rw [projection, Category.assoc, ← pullback.condition]

theorem mem_plusSite_obj_zero (x : (arrowPullback J) _⦋0⦌) :
    x ∈ (fullSubcategory _ (objects J)).obj (op ⦋0⦌) ↔ arrowInCover J x :=
  mem_fullSubcategory_obj_zero (objects J) x

/-- The arrow pullback is a quasicategory by base change of `ρ`. -/
theorem arrowPullback_quasicategory : (arrowPullback J).Quasicategory := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : InnerFibration (covForget J) := (isCartesianFibration_covForget J).innerFibration
  let : InnerFibration (pullback.fst (arrowEndpoint C 1) (covForget J)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (mem_innerFibrations (covForget J))⟩
  exact quasicategory_of_innerFibration (pullback.fst (arrowEndpoint C 1) (covForget J))

/-- The full subcategory of the arrow pullback is a quasicategory. -/
theorem plusSite_quasicategory : (plusSite J).Quasicategory := by
  let : (arrowPullback J).Quasicategory := arrowPullback_quasicategory J
  exact fullSubcategory_quasicategory (objects J)

/-- Restriction on the original small-space-valued presheaf simplicial sets. -/
@[expose]
def restrict {A B : SSet.{u}} (f : A ⟶ B) : presheaves B ⟶ presheaves A :=
  (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app spaces.{u}

/-- The source restriction `e⁎ : P(C) ⟶ P(C⁺)`. -/
abbrev sourceRestriction : presheaves C ⟶ presheaves (plusSite J) := restrict (source J)

/-- The restriction `π⁎ : P(Cov(C)) ⟶ P(C⁺)`. -/
abbrev projectionRestriction : presheaves (covInfinityCat J) ⟶ presheaves (plusSite J) :=
  restrict (projection J)

/-- The restriction `ρ⁎ : P(C) ⟶ P(Cov(C))`. -/
abbrev forgetRestriction : presheaves C ⟶ presheaves (covInfinityCat J) :=
  restrict (covForget J)

/-- On vertices the actual restriction precomposes with the lifted opposite map. -/
theorem restrict_vertex {A B : SSet.{u}} (f : A ⟶ B) (x : (presheaves B) _⦋0⦌) :
    presheaves.vertexEquiv A ((restrict f).app (op ⦋0⦌) x) =
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f) ≫ presheaves.vertexEquiv B x := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let g := U.map (SSet.opFunctor.map f)
  let eA := SSet.functionSpaceVertexEquiv (U.obj A.op) spaces.{u}
  let eB := SSet.functionSpaceVertexEquiv (U.obj B.op) spaces.{u}
  change eA.symm (((pre g).app spaces.{u}).app (op ⦋0⦌) x) = g ≫ eB.symm x
  apply eA.injective
  rw [Equiv.apply_symm_apply]
  exact ((SSet.functionSpaceVertexEquiv_pre g (eB.symm x)).trans
    (congrArg (fun z ↦ ((pre g).app spaces.{u}).app (op ⦋0⦌) z) (eB.apply_symm_apply x))).symm

/-! ## Pointwise Kan extension on lifted small shapes -/

open LeanFormalizations.Quasicategories
open PointwiseKanExtension LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso)

private abbrev U := SSet.uliftFunctor.{u + 1, u}

/-- A simplex in the comma object is determined by its source simplex and its
joined simplex in the ambient quasicategory. This generalizes the lifted
comma argument in `IdempotentCompletionUniversalProperty`. -/
private theorem small_commaLink {Q : SSet.{u + 1}} [hQ : FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory) (x : Q _⦋0⦌) :
    FunctorToTypes.Small.{u} (commaLink P x) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let i := (fullSubcategory Q P).ι
    let σ := SSet.yonedaEquiv.symm x
    let p := simplicialOvercategoryProjection σ
    let e := simplicialOvercategoryHomEquiv σ (Δ[n] : SSet.{u+1})
    let j := simplicialJoinStdIso.{u+1} n 0
    let : Small.{u} (Q _⦋n⦌) := hQ _
    let : Small.{u} ((fullSubcategory Q P : SSet.{u+1}) _⦋n⦌) :=
      small_of_injective Subtype.val_injective
    let : Small.{u} (Q _⦋n + 0 + 1⦌) := hQ _
    refine small_of_injective (f := fun (z : (commaLink P x) _⦋n⦌) ↦
      (SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z ≫ pullback.fst p i)).val),
        (pullback.snd p i).app (op ⦋n⦌) z)) ?_
    intro a b h
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply e.injective
      apply Subtype.ext
      exact (cancel_epi j.inv).1 (SSet.yonedaEquiv.injective (congrArg Prod.fst h))
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h

private theorem small_cylinder {A B : SSet.{u+1}} [FunctorToTypes.Small.{u} A]
    [hB : FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    FunctorToTypes.Small.{u} (LeftExtensionCylinder δ) := by
  intro d
  let L := LeftExtensionCylinder δ
  let hA : FunctorToTypes.Small.{u} (A ⊗ (Δ[1] : SSet.{u+1})) := small_tensor_stdSimplex A 1
  let : Small.{u} ((A ⊗ (Δ[1] : SSet.{u+1})).obj d) := hA d
  let : Small.{u} (B.obj d) := hB d
  let f : (A ⊗ (Δ[1] : SSet.{u+1})).obj d ⊕ B.obj d → L.obj d :=
    Sum.elim ((LeftExtensionCylinder.prismIn δ).app d) ((LeftExtensionCylinder.targetIn δ).app d)
  apply small_of_surjective (f := f)
  intro x
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ :=
    Types.eq_or_eq_of_isPushout ((LeftExtensionCylinder.isPushout δ).map ((evaluation _ _).obj d)) x
  · exact ⟨Sum.inl y, hy⟩
  · exact ⟨Sum.inr y, hy⟩

private theorem exists_small_kanShape {A B : SSet.{u+1}} [FunctorToTypes.Small.{u} A]
    [FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    ∃ (Q : SSet.{u+1}) (_ : Q.Quasicategory) (_ : FunctorToTypes.Small.{u} Q)
      (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q),
      innerAnodyneExtensions k ∧ k ≫ p = LeftExtensionCylinder.projection δ := by
  let L := LeftExtensionCylinder δ
  let : FunctorToTypes.Small.{u} L := small_cylinder δ
  let S := FunctorToTypes.shrink.{u} L
  let e := simplicialShrinkLiftIso L
  let Q₀ := quasicategoryReplacement.obj S
  let Q := U.obj Q₀
  let k : L ⟶ Q := e.inv ≫ U.map (quasicategoryReplacementUnit.app S)
  have hk : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso e.inv)
      (innerAnodyneExtensions_ulift (innerAnodyneExtensions_quasicategoryReplacementUnit S))
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : (Δ[1] : SSet.{u+1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection δ) k
      (terminal.from (Δ[1] : SSet.{u+1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u+1})) :=
    hk _ (mem_innerFibrations _)
  exact ⟨Q, inferInstance, fun d ↦ small_ulift (Q₀.obj d), sq.lift, k, hk, sq.fac_left⟩

private theorem hasPointwiseExtensions_of_smallColimits {Q D : SSet.{u+1}}
    [Q.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory)
    (hD : ∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (b : K ⟶ D),
      ∃ q : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q) :
    HasPointwiseExtensions P (terminal.from D) (terminal.from Q) := by
  let : (⊤_ SSet.{u+1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  intro F hF
  apply (exists_pointwiseRelativeLeftKanExtension_iff P F (terminal.from D) (terminal.from Q)
    ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance) hF).2
  intro x
  let : FunctorToTypes.Small.{u} (commaLink P x) := small_commaLink P x
  obtain ⟨q, hq, hcol⟩ := hD (linkProjection (fullSubcategory Q P).ι (SSet.yonedaEquiv.symm x) ≫ F)
  let q' : simplicialJoin (commaLink P x) (Δ[0] : SSet.{u+1}) ⟶ D := q
  refine ⟨q', hq, terminal.hom_ext _ _, ?_⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  exact hcol

private def liftPointwiseFamily {Q D : SSet.{u+1}} [D.Quasicategory] (p : Q ⟶ Δ[1]) :
    (pointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q) : SSet.{u+1}) ⟶
      zeroFiberLeftKanDiagrams p D :=
  Subcomplex.lift (_ ≫ (terminalSectionSpaceIso (D := D) (terminal.from Q)).hom) (by
    apply range_le_fullSubcategory_of_vertices
    intro z
    let w := (pointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q)).ι.app
      (op ⦋0⦌) z
    have hw := (mem_pointwiseExtensions_vertex (zeroVertices p) (terminal.from D)
      (terminal.from Q) w).1 z.property
    change IsLeftKanFromZeroFiber p
      ((functionSpaceVertexEquiv Q D).symm ((terminalSectionSpaceIso (D := D)
        (terminal.from Q)).hom.app (op ⦋0⦌) w))
    change IsLeftKanFromZeroFiber p
      ((functionSpaceVertexEquiv Q D).symm ((pullback.fst ((ihom Q).map (terminal.from D))
        (functionSpaceDiagramPoint (terminal.from Q))).app (op ⦋0⦌) w))
    rw [← strictSectionVertex_projection (terminal.from D) (terminal.from Q), Equiv.symm_apply_apply]
    exact (isLeftKanFromZeroFiber_iff_pointwise p _).2 (hw.prefix_eq.symm ▸ hw))

private theorem exists_leftKanFamily {A B Q D : SSet.{u+1}} [Q.Quasicategory] [D.Quasicategory]
    {δ : A ⟶ B} (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q)
    (hi : innerAnodyneExtensions k) (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    (h : HasPointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q)) :
    ∃ l : (ihom A).obj D ⟶ zeroFiberLeftKanDiagrams p D,
      l ≫ diagramRestriction p D k = 𝟙 _ := by
  let P := zeroVertices p
  let f := terminal.from D
  let G := terminal.from Q
  let X := pointwiseExtensions P f G
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let e := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let q := e₀.hom ≫ (pre (sourceComparison k hk)).app D
  let : (⊤_ SSet.{u+1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hk hi))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f G h).hom)
  have hm : trivialKanFibrations ((X.ι ≫ r) ≫ q) :=
    trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u+1}).rlp ((X.ι ≫ r) ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hm
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  refine ⟨s ≫ liftPointwiseFamily p, ?_⟩
  have hcomp : e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D =
      r ≫ q := by
    change e.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← pre_map, ← sourceComparison_ι k hk, pre_map, NatTrans.comp_app,
      ← Category.assoc, ← FullInclusionKanExtension.terminalSectionSpaceIso_restriction j G,
      Category.assoc]
  unfold diagramRestriction cylinderFamily liftPointwiseFamily
  simp only [Category.assoc, Subcomplex.lift_ι_assoc]
  change s ≫ X.ι ≫ e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = _
  rw [hcomp, ← Category.assoc X.ι]
  rwa [Category.assoc] at hs

/-- An extension functor is pointwise when each of its vertices comes from a
left Kan extension on the original cylinder. -/
@[expose]
def IsPointwiseLeftExtensionFunctor {A B D : SSet.{u+1}} [D.Quasicategory]
    (δ : A ⟶ B) (L : (ihom A).obj D ⟶ (ihom B).obj D) : Prop :=
  ∀ F : A ⟶ D, ∃ H : LeftExtensionCylinder δ ⟶ D,
    LeftExtensionCylinder.sourceIn δ ≫ H = F ∧
    LeftExtensionCylinder.targetIn δ ≫ H =
      (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) (functionSpaceVertexEquiv A D F)) ∧
    IsLeftKanExtensionAlong H

set_option maxHeartbeats 1000000 in
private theorem exists_leftExtension_of_smallColimits {A B D : SSet.{u+1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] [D.Quasicategory]
    (δ : A ⟶ B)
    (hD : ∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (b : K ⟶ D),
      ∃ q : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q) :
    ∃ L : (ihom A).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint L ((pre δ).app D) ∧ IsPointwiseLeftExtensionFunctor δ L := by
  obtain ⟨Q, hQ, hsmall, p, k, hi, hk⟩ := exists_small_kanShape δ
  let : Q.Quasicategory := hQ
  let : FunctorToTypes.Small.{u} Q := hsmall
  obtain ⟨l, hl⟩ := exists_leftKanFamily p k hi hk
    (hasPointwiseExtensions_of_smallColimits (zeroVertices p) @hD)
  refine ⟨(l ≫ cylinderFamily p D k) ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D,
    leftKanExtension_isLeftAdjoint hi hk l hl, ?_⟩
  intro F
  let x := functionSpaceVertexEquiv A D F
  let y := l.app (op ⦋0⦌) x
  let G := (functionSpaceVertexEquiv Q D).symm y.val
  have hy : IsLeftKanFromZeroFiber p G :=
    (mem_fullSubcategory_obj_zero (zeroFiberLeftKanObjects p D) y.val).1 y.property
  have hVertex : functionSpaceVertexEquiv _ D (k ≫ G) =
      (l ≫ cylinderFamily p D k).app (op ⦋0⦌) x := by
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  refine ⟨k ≫ G, ?_, ?_, ⟨⟨Q, hQ, p, k, hi.categoricalEquivalence, hk, G, rfl, hy⟩⟩⟩
  · apply (functionSpaceVertexEquiv A D).injective
    rw [← functionSpaceVertexEquiv_pre, hVertex]
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) x
    change _ = x at hx
    exact hx
  · apply (functionSpaceVertexEquiv B D).injective
    rw [← functionSpaceVertexEquiv_pre, hVertex, Equiv.apply_symm_apply]
    rfl

private theorem small_op (K : SSet.{u+1}) [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := by
  intro d
  let : Small.{u} (K.obj d) := hK d
  exact small_of_injective (SSet.opObjEquiv (X := K) (n := d)).injective

private theorem exists_colimitDiagram_spaces_op {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}.op) :
    ∃ q : simplicialRightCone K ⟶ spaces.{u}.op,
      simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q := by
  let : FunctorToTypes.Small.{u} K.op := small_op K
  let b' : K.op ⟶ spaces.{u} := opFunctor.map b ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces b'
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let e : K.op.op ≅ K := opFunctorCompOpFunctorIso.app K
  let q' : simplicialRightCone K ⟶ spaces.{u}.op :=
    simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram q
  refine ⟨q', ?_, ?_⟩
  · dsimp only [q']
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality,
      Category.assoc, oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc,
      ← Functor.map_comp, hq, Functor.map_comp, ← Category.assoc]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim)

set_option maxHeartbeats 1000000 in
private theorem opposite_shape_rightKan {Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    [D.op.Quasicategory] (p : Q ⟶ Δ[1]) (G : Q ⟶ D.op)
    (h : IsLeftKanFromZeroFiber p G) :
    let P := oppositeObjectProperty (zeroVertices p)
    let F := opFunctor.map G ≫ (opFunctorCompOpFunctorIso.app D).hom
    IsPointwiseRelativeRightKanExtension P ((fullSubcategory Q.op P).ι ≫ F)
      (terminal.from D) (terminal.from Q.op) F := by
  dsimp only
  let P := zeroVertices p
  let P' := oppositeObjectProperty P
  let P'' := oppositeObjectProperty P'
  let d : D.op.op ⟶ D := (opFunctorCompOpFunctorIso.app D).hom
  let F : Q.op ⟶ D := opFunctor.map G ≫ d
  let eQ : Q.op.op ≅ Q := opFunctorCompOpFunctorIso.app Q
  let i := (fullSubcategory Q P).ι
  let i'' := (fullSubcategory Q.op.op P'').ι
  let eF : (fullSubcategory Q P : SSet.{u}) ≅ (fullSubcategory Q.op.op P'' : SSet.{u}) :=
    (opFunctorCompOpFunctorIso.app _).symm ≪≫ opFunctor.mapIso (fullSubcategoryOppositeIso P) ≪≫
      fullSubcategoryOppositeIso P'
  have hInc : eF.hom ≫ i'' = i ≫ eQ.inv := by
    change (opFunctorCompOpFunctorIso.app _).inv ≫
      (opFunctor.map (fullSubcategoryOppositeIso P).hom ≫ (fullSubcategoryOppositeIso P').hom) ≫
        i'' = _
    rw [Category.assoc, fullSubcategoryOppositeIso_hom_ι,
      ← Functor.map_comp, fullSubcategoryOppositeIso_hom_ι]
    exact (opFunctorCompOpFunctorIso.inv.naturality i).symm
  have hInc' : i'' ≫ eQ.hom = eF.inv ≫ i := by
    apply (cancel_epi eF.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, hInc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let E := ⊤_ SSet.{u}
  let hE : IsTerminal E := terminalIsTerminal
  let hE' : IsTerminal E.op := hE.isTerminalObj opFunctor
  let eE := hE'.uniqueUpToIso hE
  let : E.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 E) hE).2 ⟨innerFibrations.id_mem _⟩
  let : E.op.Quasicategory := quasicategory_op
  let : Q.op.Quasicategory := quasicategory_op
  let : Q.op.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map (terminal.from D)) :=
    (quasicategory_iff_of_isTerminal _ hE').1 inferInstance
  let : InnerFibration (terminal.from D.op) :=
    (quasicategory_iff_of_isTerminal _ hE).1 inferInstance
  have hF : opFunctor.map F ≫ 𝟙 D.op = eQ.hom ≫ G := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have hL := (isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences hInc' hF
    (terminal.hom_ext (opFunctor.map (terminal.from D) ≫ eE.hom) (𝟙 D.op ≫ terminal.from D.op))
    (SSet.categoricalEquivalences.of_isIso _) (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.of_isIso _)).2
    (by
      have H := (isLeftKanFromZeroFiber_iff_pointwise p G).1 h
      rwa [terminal.comp_from])
  apply (isPointwiseRelativeRightKanExtension_iff_opposite P'
    ((fullSubcategory Q.op P').ι ≫ F) (terminal.from D) (terminal.from Q.op) F).2
  refine ⟨?_, ?_, hL.pointwise⟩
  · exact (oppositeFullSubcategoryDiagram_prefix_iff P' _ F).2 rfl
  · exact hE'.hom_ext _ _

/-- Each value of the functor comes from the right Kan extension of the
original diagram. The cylinder is written in its opposite orientation.
The opposite of its factorization has limiting outgoing comma cones by
the dual pointwise criterion of HTT Remark 4.3.2.18. -/
@[expose]
def IsPointwiseRightExtensionFunctor {A B D : SSet.{u+1}} [D.Quasicategory]
    (δ : A ⟶ B) (R : (ihom A).obj D ⟶ (ihom B).obj D) : Prop :=
  letI : D.op.Quasicategory := quasicategory_op
  ∀ F : A ⟶ D, ∃ H : LeftExtensionCylinder (opFunctor.map δ) ⟶ D.op,
    LeftExtensionCylinder.sourceIn (opFunctor.map δ) ≫ H = opFunctor.map F ∧
    LeftExtensionCylinder.targetIn (opFunctor.map δ) ≫ H =
      opFunctor.map ((functionSpaceVertexEquiv B D).symm
        (R.app (op ⦋0⦌) (functionSpaceVertexEquiv A D F))) ∧
    ∃ w : LeftKanExtension.Factorization H,
      let P := oppositeObjectProperty (zeroVertices w.projection)
      let G := opFunctor.map w.diagram ≫ (opFunctorCompOpFunctorIso.app D).hom
      IsPointwiseRelativeRightKanExtension P ((fullSubcategory w.shape.op P).ι ≫ G)
        (terminal.from D) (terminal.from w.shape.op) G

set_option maxHeartbeats 1000000 in
private theorem exists_rightExtension_spaces {A B : SSet.{u+1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    ∃ R : (ihom A).obj spaces.{u} ⟶ (ihom B).obj spaces.{u},
      IsQuasicategoryLeftAdjoint ((pre δ).app spaces.{u}) R ∧ IsPointwiseRightExtensionFunctor δ R := by
  let D := spaces.{u}
  let : D.Quasicategory := spaces.quasicategory
  let : D.op.Quasicategory := quasicategory_op
  let : FunctorToTypes.Small.{u} A.op := small_op A
  let : FunctorToTypes.Small.{u} B.op := small_op B
  let X := (ihom A).obj D
  let Y := (ihom B).obj D
  let eA := functionSpaceOpIso A D
  let eB := functionSpaceOpIso B D
  obtain ⟨L, hL, hp⟩ := exists_leftExtension_of_smallColimits (opFunctor.map δ)
    @exists_colimitDiagram_spaces_op
  let ff : opFunctor.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let R : X ⟶ Y := ff.preimage (eA.hom ≫ L ≫ eB.inv)
  have hR' : opFunctor.map R = eA.hom ≫ L ≫ eB.inv := ff.map_preimage _
  have hR : opFunctor.map R ≫ eB.hom = eA.hom ≫ L := by simp [hR']
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Y.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  refine ⟨R, isQuasicategoryLeftAdjoint_of_op (hL.of_endpointIso eA eB hR.symm
    (functionSpaceOpIso_pre δ).symm), ?_⟩
  intro F
  obtain ⟨H, h₀, h₁, hKan⟩ := hp (opFunctor.map F)
  refine ⟨H, h₀, h₁.trans ?_, ?_⟩
  · apply (functionSpaceVertexEquiv B.op D.op).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceOpIso_vertex, ← functionSpaceOpIso_vertex,
      Equiv.apply_symm_apply]
    change (L.app (op ⦋0⦌)) ((eA.hom.app (op ⦋0⦌))
      (opObjEquiv.symm (functionSpaceVertexEquiv A D F))) =
        (eB.hom.app (op ⦋0⦌)) (opObjEquiv.symm
          ((R.app (op ⦋0⦌)) (functionSpaceVertexEquiv A D F)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hR.symm (op ⦋0⦌)) _
  · obtain ⟨w⟩ := hKan
    let : w.shape.Quasicategory := w.quasicategory
    exact ⟨w, opposite_shape_rightKan w.projection w.diagram w.isLeftKan⟩


/-- The contravariant map on the original presheaf indexing shapes. -/
private abbrev indexingMap {A B : SSet.{u}} (f : A ⟶ B) := U.map (opFunctor.map f)

private theorem exists_forgetLeftExtension :
    ∃ L : presheaves (covInfinityCat J) ⟶ presheaves C,
      IsQuasicategoryLeftAdjoint L (forgetRestriction J) ∧
      IsPointwiseLeftExtensionFunctor (indexingMap (covForget J)) L := by
  let : FunctorToTypes.Small.{u} (U.obj (covInfinityCat J).op) := fun d ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (U.obj C.op) := fun d ↦ small_ulift _
  exact exists_leftExtension_of_smallColimits (indexingMap (covForget J))
    @exists_colimitDiagram_spaces

private theorem exists_projectionRightExtension :
    ∃ R : presheaves (plusSite J) ⟶ presheaves (covInfinityCat J),
      IsQuasicategoryLeftAdjoint (projectionRestriction J) R ∧
      IsPointwiseRightExtensionFunctor (indexingMap (projection J)) R := by
  let : FunctorToTypes.Small.{u} (U.obj (plusSite J).op) := fun d ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (U.obj (covInfinityCat J).op) := fun d ↦ small_ulift _
  exact exists_rightExtension_spaces (indexingMap (projection J))

/-- The functor `ρ! : P(Cov(C)) ⟶ P(C)` given by pointwise left Kan extension. -/
def forgetLeftExtension : presheaves (covInfinityCat J) ⟶ presheaves C :=
  (exists_forgetLeftExtension J).choose

/-- The actual functor `ρ!` is left adjoint to `ρ⁎`. -/
theorem forgetLeftExtension_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (forgetLeftExtension J) (forgetRestriction J) :=
  (exists_forgetLeftExtension J).choose_spec.1

/-- Each value of `ρ!` comes from a pointwise left Kan extension. -/
theorem forgetLeftExtension_pointwise :
    IsPointwiseLeftExtensionFunctor
      ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (covForget J)))
      (forgetLeftExtension J) :=
  (exists_forgetLeftExtension J).choose_spec.2

/-- The functor `π_* : P(C⁺) ⟶ P(Cov(C))` given by pointwise right Kan extension. -/
def projectionRightExtension : presheaves (plusSite J) ⟶ presheaves (covInfinityCat J) :=
  (exists_projectionRightExtension J).choose

/-- The actual functor `π_*` is right adjoint to `π⁎`. -/
theorem projectionRightExtension_isRightAdjoint :
    IsQuasicategoryLeftAdjoint (projectionRestriction J) (projectionRightExtension J) :=
  (exists_projectionRightExtension J).choose_spec.1

/-- Each value of `π_*` comes from a pointwise right Kan extension. -/
theorem projectionRightExtension_pointwise :
    IsPointwiseRightExtensionFunctor
      ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (projection J)))
      (projectionRightExtension J) :=
  (exists_projectionRightExtension J).choose_spec.2

/-- **HTT Construction 6.2.2.9.** The endofunctor `F ↦ F†` is the literal
composite of `e⁎`, `π_*`, and `ρ!`. -/
@[expose]
def plus : presheaves C ⟶ presheaves C :=
  sourceRestriction J ≫ projectionRightExtension J ≫ forgetLeftExtension J

end

end HigherToposTheory.CoveringSievePlus
