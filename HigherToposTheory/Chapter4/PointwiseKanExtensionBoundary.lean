module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Boundary assembly for relative pointwise left Kan extensions

The simplicial families in HTT Lemma 4.3.2.12 (April 2017, printed
pp. 279–281, PDF pp. 297–299) are sections over one fixed base diagram.
The suffix filtration reduces the strict extension of such a family
to its nondegenerate joined cells. The degenerate successors lift by
categorical anodyneness.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.Quasicategories
  (boundaryFirstVertex sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction
    sectionSpaceHomEquiv_comp_parameter sectionSpaceHomEquiv_comp_restriction)
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B D E : SSet.{u}}

/-- The local extension problem on the actual joined boundary of an outside simplex. -/
@[expose]
def OutsideCellLifts (P : ObjectProperty B.HomotopyCategory)
    (p : D ⟶ E) (G : B ⟶ E) (s : OutsideSimplex P) : Prop :=
  ∀ b : simplicialJoin (cellLink P s) (∂Δ[s.1] : SSet.{u}) ⟶ D,
    b ≫ p = outsideCellBoundary P s ≫ outsideCellEvaluation P s ≫ G →
    ∃ c : simplicialJoin (cellLink P s) Δ[s.1] ⟶ D,
      outsideCellBoundary P s ≫ c = b ∧ c ≫ p = outsideCellEvaluation P s ≫ G

private theorem exists_outsideVertexCone_of_outsideCellLifts
    (P : ObjectProperty B.HomotopyCategory)
    (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D) (p : D ⟶ E) (G : B ⟶ E)
    (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G) (x : OutsideVertex P)
    (hc : OutsideCellLifts P p G (outsideVertexIndex x)) :
    ∃ c : simplicialJoin (cellLink P (outsideVertexIndex x)) Δ[0] ⟶ D,
      simplicialJoinInl _ _ ≫ c =
        linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫ F₀ ∧
      c ≫ p = outsideCellEvaluation P (outsideVertexIndex x) ≫ G := by
  let s := outsideVertexIndex x
  let L := cellLink P s
  let k := linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val)
  have hE : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  let e := simplicialJoinRightUnitIso hE L
  have he : e.hom = simplicialJoinInl L (∂Δ[0] : SSet.{u}) :=
    simplicialJoinRightUnitIso_hom hE L
  let b := e.inv ≫ k ≫ F₀
  have hb : b ≫ p = outsideCellBoundary P s ≫ outsideCellEvaluation P s ≫ G := by
    apply (cancel_epi e.hom).1
    change e.hom ≫ (e.inv ≫ k ≫ F₀) ≫ p = _
    simp only [Iso.hom_inv_id_assoc, Category.assoc, h]
    rw [← Category.assoc e.hom, he, outsideCellBoundary, simplicialJoinInl_naturality,
      Category.id_comp]
    change k ≫ (fullSubcategory B P).ι ≫ G = simplicialJoinInl L Δ[0] ≫
      linkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫ G
    rw [linkEvaluation_inl_assoc]
  obtain ⟨c, hcb, hcp⟩ := hc b hb
  refine ⟨c, ?_, hcp⟩
  have hbc := congrArg (e.hom ≫ ·) hcb
  change e.hom ≫ outsideCellBoundary P s ≫ c = e.hom ≫ e.inv ≫ k ≫ F₀ at hbc
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, he, outsideCellBoundary,
    simplicialJoinInl_naturality, Category.id_comp] at hbc
  exact hbc

/-- The actual suffix filtration assembles local lifts on nondegenerate joined
cells into a map over the given base. Degenerate indices require only the
categorical fibration assumption. -/
theorem exists_strictExtension_of_outsideCellLifts [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory)
    (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (hcell : ∀ s : OutsideSimplex P, s.2.val ∈ B.nonDegenerate s.1 → OutsideCellLifts P p G s) :
    ∃ f : B ⟶ D, (fullSubcategory B P).ι ≫ f = F₀ ∧ f ≫ p = G := by
  classical
  have hv (x : OutsideVertex P) : x.val ∈ B.nonDegenerate 0 := by
    rw [SSet.nonDegenerate_zero]
    trivial
  choose q hqF hqG using fun x : OutsideVertex P ↦
    exists_outsideVertexCone_of_outsideCellLifts P F₀ p G h x (hcell (outsideVertexIndex x) (hv x))
  obtain ⟨f, hf, hg, _⟩ := exists_suffixStageExtension P F₀ p G q h hqF hqG
    (fun X s hs hlo hhi _ ↦ by
      by_cases hnd : s.2.val ∈ B.nonDegenerate s.1
      · let b := outsideCellBoundaryLift P s hlo ≫ X.diagram
        have hb : b ≫ p = outsideCellBoundary P s ≫ outsideCellEvaluation P s ≫ G := by
          change (outsideCellBoundaryLift P s hlo ≫ X.diagram) ≫ p = _
          rw [Category.assoc, X.base_eq, ← Category.assoc, outsideCellBoundaryLift,
            SSet.Subcomplex.lift_ι, Category.assoc]
        obtain ⟨c, hcb, hcg⟩ := hcell s hnd b hb
        let sq := isPushout_outsideCell_successor P s hlo hhi hs hnd
        let f := sq.desc X.diagram c hcb.symm
        refine ⟨f, sq.inl_desc _ _ _, ?_⟩
        apply sq.hom_ext
        · rw [← Category.assoc, sq.inl_desc, X.base_eq, SSet.Subcomplex.homOfLE_ι_assoc]
        · rw [← Category.assoc, sq.inr_desc, hcg, ← outsideCellStageMap_insert,
            outsideCellStageMap_ι_assoc]
      · have hdeg : s.2.val ∈ B.degenerate s.1 := by simpa [SSet.nonDegenerate] using hnd
        let j := suffixStageInclusion P (Set.subset_insert s X.indices)
        let H := (suffixStage P (insert s X.indices)).ι ≫ G
        have sq : CommSq X.diagram j p H := ⟨by
          rw [X.base_eq]
          exact (SSet.Subcomplex.homOfLE_ι_assoc
            (suffixStage_mono P (Set.subset_insert s X.indices)) G).symm⟩
        let : HasLiftingProperty j p := hp j ⟨inferInstance,
          categoricalEquivalences_suffixStage_insert_of_degenerate P s hlo hhi hs hdeg⟩
        exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩)
  exact ⟨f, hf, hg⟩


section Parameter

variable {K L : SSet.{u}}

/-- The parameter-boundary comparison takes a `D`-valued family to its restrictions
to the parameter boundary and its image in the base. -/
abbrev boundaryFamilyComparison (j : K ⟶ L) (p : D ⟶ E) :
    internalHom.PullbackObjObj j p :=
  Functor.PullbackObjObj.ofHasPullback internalHom j p

/-- A categorical fibration remains a categorical fibration under comparison
along a monomorphism of parameters. -/
theorem categoricalFibrations_boundaryFamilyComparison
    (j : K ⟶ L) [Mono j] (p : D ⟶ E) (hp : SSet.categoricalFibrations p) :
    SSet.categoricalFibrations (boundaryFamilyComparison j p).π := by
  intro A B i hi
  let : Mono i := hi.1
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod (boundaryFamilyComparison j p)]
  exact hp prod.ι (SSet.categoricalAnodyneExtensions_pushoutObjObjι prod (.inr hi.2))

/-- The bottom map of the parameter-boundary comparison consists of the given
boundary family together with the constant family of the base diagram. -/
def boundaryFamilyBase (j : K ⟶ L) (p : D ⟶ E) (G : B ⟶ E) (f : K ⊗ B ⟶ D)
    (hf : f ≫ p = snd K B ≫ G) : B ⟶ (boundaryFamilyComparison j p).pt :=
  (boundaryFamilyComparison j p).isPullback.lift (curry f) (curry (snd L B ≫ G)) (by
    change curry f ≫ (ihom K).map p = curry (snd L B ≫ G) ≫ (pre j).app E
    rw [← curry_natural_right, curry_pre_app, hf, CartesianMonoidalCategory.whiskerRight_snd_assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The strict uncurried square of families becomes a lifting square against the
parameter-boundary comparison. -/
theorem boundaryFamilyBase_commSq {A : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L)
    (p : D ⟶ E) (G : B ⟶ E) (f : K ⊗ B ⟶ D)
    (hf : f ≫ p = snd K B ≫ G) (g : L ⊗ A ⟶ D)
    (hg : g ≫ p = snd L A ≫ i ≫ G)
    (hfg : j ▷ A ≫ g = K ◁ i ≫ f) :
    CommSq (curry g) i (boundaryFamilyComparison j p).π (boundaryFamilyBase j p G f hf) := by
  let Q := boundaryFamilyComparison j p
  constructor
  change curry g ≫ Q.π = i ≫ boundaryFamilyBase j p G f hf
  apply Q.hom_ext
  · have hπ : Q.π ≫ Q.fst = (pre j).app D := Q.π_fst
    rw [Category.assoc, hπ, Category.assoc]
    change curry g ≫ (pre j).app D = i ≫ (boundaryFamilyBase j p G f hf ≫ Q.fst)
    rw [show boundaryFamilyBase j p G f hf ≫ Q.fst = curry f from Q.isPullback.lift_fst _ _ _,
      curry_pre_app, hfg, curry_natural_left]
  · have hπ : Q.π ≫ Q.snd = (ihom L).map p := Q.π_snd
    rw [Category.assoc, hπ, Category.assoc]
    change curry g ≫ (ihom L).map p = i ≫ (boundaryFamilyBase j p G f hf ≫ Q.snd)
    rw [show boundaryFamilyBase j p G f hf ≫ Q.snd = curry (snd L B ≫ G) from
      Q.isPullback.lift_snd _ _ _, ← curry_natural_right, hg,
      ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Lifting against the parameter-boundary comparison gives a family that agrees
strictly on both pieces and over the fixed base. -/
theorem exists_family_of_boundaryFamilyComparison_lift {A : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L)
    (p : D ⟶ E) (G : B ⟶ E) (f : K ⊗ B ⟶ D)
    (hf : f ≫ p = snd K B ≫ G) (g : L ⊗ A ⟶ D)
    (h : ∃ F : B ⟶ (ihom L).obj D, i ≫ F = curry g ∧
      F ≫ (boundaryFamilyComparison j p).π = boundaryFamilyBase j p G f hf) :
    ∃ F : L ⊗ B ⟶ D, j ▷ B ≫ F = f ∧ L ◁ i ≫ F = g ∧ F ≫ p = snd L B ≫ G := by
  obtain ⟨F, hFi, hFQ⟩ := h
  let Q := boundaryFamilyComparison j p
  change F ≫ Q.π = _ at hFQ
  refine ⟨uncurry F, ?_, ?_, ?_⟩
  · have hF := congrArg (· ≫ Q.fst) hFQ
    have hπ : Q.π ≫ Q.fst = (pre j).app D := Q.π_fst
    rw [Category.assoc, hπ] at hF
    rw [show boundaryFamilyBase j p G f hf ≫ Q.fst = curry f from Q.isPullback.lift_fst _ _ _] at hF
    rw [← uncurry_pre_app, hF, uncurry_curry]
  · rw [← uncurry_natural_left, hFi, uncurry_curry]
  · have hF := congrArg (· ≫ Q.snd) hFQ
    have hπ : Q.π ≫ Q.snd = (ihom L).map p := Q.π_snd
    rw [Category.assoc, hπ] at hF
    rw [show boundaryFamilyBase j p G f hf ≫ Q.snd = curry (snd L B ≫ G) from
      Q.isPullback.lift_snd _ _ _] at hF
    rw [← uncurry_natural_right, hF, uncurry_curry]

/-- The strict lifting square for a parameter-boundary comparison, expressed
on the pushout-product of the parameter boundary and the diagram map. -/
def boundaryFamilyProductSquare {A : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (p : D ⟶ E)
    {b : A ⟶ (ihom L).obj D} {g : B ⟶ (boundaryFamilyComparison j p).pt}
    (sq : CommSq b i (boundaryFamilyComparison j p).π g) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i).ι ⟶ Arrow.mk p :=
  (internalHomAdjunction₂.arrowHomEquiv _ (boundaryFamilyComparison j p)).symm
    (Arrow.homMk b g sq.w)

/-- Lifts for the comparison square and its actual pushout-product square
correspond, including both strict lift equations. -/
theorem hasLift_boundaryFamilyComparison_iff_product {A : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L)
    (p : D ⟶ E) {b : A ⟶ (ihom L).obj D} {g : B ⟶ (boundaryFamilyComparison j p).pt}
    (sq : CommSq b i (boundaryFamilyComparison j p).π g) :
    sq.HasLift ↔ Nonempty (Arrow.LiftStruct (boundaryFamilyProductSquare i j p sq)) := by
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i
  let Q := boundaryFamilyComparison j p
  let mate := internalHomAdjunction₂.arrowHomEquiv prod Q
  let pair := boundaryFamilyProductSquare i j p sq
  let α : Arrow.mk i ⟶ Arrow.mk Q.π := Arrow.homMk b g sq.w
  have hmate : mate pair = α := mate.apply_symm_apply _
  let l := internalHomAdjunction₂.liftStructEquiv prod Q pair
  constructor
  · intro h
    let lift : Arrow.LiftStruct α := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    have lift' : Arrow.LiftStruct (mate pair) := by
      rw [hmate]
      exact lift
    exact ⟨l.symm lift'⟩
  · rintro ⟨lift⟩
    have lift' := l lift
    rw [hmate] at lift'
    exact CommSq.HasLift.mk' ⟨lift'.l, lift'.fac_left, lift'.fac_right⟩

end Parameter

/-- Evaluate a boundary family at parameter vertex 0. -/
@[expose]
def boundaryFamilyFirstVertex (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) : B ⟶ D :=
  CartesianMonoidalCategory.lift (SSet.const (boundaryFirstVertex n)) (𝟙 B) ≫ f

/-- The vertex-zero slice restricts the parameter to the literal boundary vertex. -/
theorem boundaryFamilyFirstVertex_eq (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) :
    boundaryFamilyFirstVertex n f =
      CartesianMonoidalCategory.lift (SSet.const (boundaryFirstVertex n)) (𝟙 B) ≫ f := rfl

/-- The local nondegenerate hypothesis in the suffix-filtration reduction of
HTT Lemma 4.3.2.12. The input is the relative comma colimit at the first vertex
of the outside simplex, in the actual vertex zero boundary family. The
output is a lift on the joined cell for the parameter-boundary comparison. -/
@[expose]
def RelativeBoundaryCellLifts (P : ObjectProperty B.HomotopyCategory)
    (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) (hf : f ≫ p = snd _ _ ≫ G) : Prop :=
  ∀ s : OutsideSimplex P, s.2.val ∈ B.nonDegenerate s.1 →
    IsRelativeColimitDiagram p
      (inducedCommaCone P (boundaryFamilyFirstVertex n f) (outsideCellFirstVertex P s).val) →
    OutsideCellLifts P (boundaryFamilyComparison (SSet.boundary (n + 1)).ι p).π
      (boundaryFamilyBase (SSet.boundary (n + 1)).ι p G f hf) s

/-- The actual suffix-filtration reduction of HTT Lemma 4.3.2.12. The one local
hypothesis concerns the nondegenerate joined cell. Under that hypothesis,
the resulting family agrees strictly on both pieces and over the base. -/
theorem exists_boundaryFamilyExtension_of_relativeBoundaryCellLifts [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p)
    (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) (hf : f ≫ p = snd _ _ ≫ G)
    (g : (Δ[n + 1] : SSet.{u}) ⊗ (fullSubcategory B P : SSet.{u}) ⟶ D)
    (hg : g ≫ p = snd _ _ ≫ (fullSubcategory B P).ι ≫ G)
    (hfg : (SSet.boundary (n + 1)).ι ▷ _ ≫ g = _ ◁ (fullSubcategory B P).ι ≫ f)
    (hKan : IsPointwiseRelativeLeftKanExtension P
      (boundaryFamilyFirstVertex n ((SSet.boundary (n + 1)).ι ▷ _ ≫ g)) p G
      (boundaryFamilyFirstVertex n f))
    (hcell : RelativeBoundaryCellLifts P n p G f hf) :
    ∃ F : (Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D,
      (SSet.boundary (n + 1)).ι ▷ B ≫ F = f ∧
      _ ◁ (fullSubcategory B P).ι ≫ F = g ∧ F ≫ p = snd _ _ ≫ G := by
  let j := (SSet.boundary (n + 1)).ι
  let i := (fullSubcategory B P).ι
  let Q := boundaryFamilyComparison j p
  let H := boundaryFamilyBase j p G f hf
  have sq : CommSq (curry g) i Q.π H := boundaryFamilyBase_commSq i j p G f hf g hg hfg
  have hLift := exists_strictExtension_of_outsideCellLifts P (curry g) Q.π H
    (categoricalFibrations_boundaryFamilyComparison j p hp) sq.w
    (fun s hs ↦ hcell s hs (hKan.pointwise (outsideCellFirstVertex P s).val))
  exact exists_family_of_boundaryFamilyComparison_lift i j p G f hf g hLift


section Sections

variable {A K L : SSet.{u}}

/-- The uncurried family of lifts represented by a map into the strict section
space, with the parameter as the first factor. -/
def sectionSpaceParameterFamily (p : D ⟶ E) (G : B ⟶ E)
    (f : K ⟶ sectionSpace p G) : K ⊗ B ⟶ D :=
  (β_ K B).hom ≫ (sectionSpaceHomEquiv p G K f).val

/-- The parameter-first family is the ordinary section-space transpose after
swapping the two product factors. -/
theorem sectionSpaceParameterFamily_eq (p : D ⟶ E) (G : B ⟶ E)
    (f : K ⟶ sectionSpace p G) :
    sectionSpaceParameterFamily p G f = (β_ K B).hom ≫ (sectionSpaceHomEquiv p G K f).val := by
  rw [sectionSpaceParameterFamily]

@[reassoc]
theorem sectionSpaceParameterFamily_base (p : D ⟶ E) (G : B ⟶ E)
    (f : K ⟶ sectionSpace p G) :
    sectionSpaceParameterFamily p G f ≫ p = snd K B ≫ G := by
  rw [sectionSpaceParameterFamily, Category.assoc, (sectionSpaceHomEquiv p G K f).property,
    CartesianMonoidalCategory.braiding_hom_fst_assoc]

theorem sectionSpaceParameterFamily_parameter (p : D ⟶ E) (G : B ⟶ E)
    (f : L ⟶ sectionSpace p G) (j : K ⟶ L) :
    sectionSpaceParameterFamily p G (j ≫ f) = j ▷ B ≫ sectionSpaceParameterFamily p G f := by
  rw [sectionSpaceParameterFamily, sectionSpaceParameterFamily, sectionSpaceHomEquiv_comp_parameter,
    BraidedCategory.braiding_naturality_left_assoc]

theorem sectionSpaceParameterFamily_restriction (p : D ⟶ E) (G : B ⟶ E)
    (f : K ⟶ sectionSpace p G) (i : A ⟶ B) :
    sectionSpaceParameterFamily p (i ≫ G) (f ≫ sectionSpaceRestriction i p G) =
      K ◁ i ≫ sectionSpaceParameterFamily p G f := by
  rw [sectionSpaceParameterFamily, sectionSpaceParameterFamily, sectionSpaceHomEquiv_comp_restriction,
    BraidedCategory.braiding_naturality_right_assoc]

private theorem sectionSpaceParameterFamily_injective (p : D ⟶ E) (G : B ⟶ E) :
    Function.Injective (sectionSpaceParameterFamily p G (K := K)) := by
  intro f g h
  apply (sectionSpaceHomEquiv p G K).injective
  apply Subtype.ext
  exact (cancel_epi (β_ K B).hom).1 h

private theorem exists_sectionSpace_of_parameterFamily (p : D ⟶ E) (G : B ⟶ E)
    (f : K ⊗ B ⟶ D) (hf : f ≫ p = snd K B ≫ G) :
    ∃ F : K ⟶ sectionSpace p G, sectionSpaceParameterFamily p G F = f := by
  let g : {f : B ⊗ K ⟶ D // f ≫ p = fst B K ≫ G} := ⟨(β_ K B).inv ≫ f, by
    rw [Category.assoc, hf, CartesianMonoidalCategory.braiding_inv_snd_assoc]⟩
  refine ⟨(sectionSpaceHomEquiv p G K).symm g, ?_⟩
  rw [sectionSpaceParameterFamily, Equiv.apply_symm_apply]
  exact (β_ K B).hom_inv_id_assoc f

end Sections

/-- The boundary lifting square in the strict relative functor spaces of HTT
Lemma 4.3.2.12 has a lift once the local nondegenerate joined-cell comparison
is available. Both lift equations concern the actual section-space maps. -/
theorem hasLift_sectionSpaceRestriction_of_relativeBoundaryCellLifts [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p)
    {f : (∂Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p G}
    {g : (Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p ((fullSubcategory B P).ι ≫ G)}
    (sq : CommSq f (SSet.boundary (n + 1)).ι
      (sectionSpaceRestriction (fullSubcategory B P).ι p G) g)
    (hKan : IsPointwiseRelativeLeftKanExtension P
      (boundaryFamilyFirstVertex n
        (sectionSpaceParameterFamily p ((fullSubcategory B P).ι ≫ G)
          ((SSet.boundary (n + 1)).ι ≫ g))) p G
      (boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f)))
    (hcell : RelativeBoundaryCellLifts P n p G (sectionSpaceParameterFamily p G f)
      (sectionSpaceParameterFamily_base p G f)) :
    sq.HasLift := by
  let j := (SSet.boundary (n + 1)).ι
  let i := (fullSubcategory B P).ι
  let f' := sectionSpaceParameterFamily p G f
  let g' := sectionSpaceParameterFamily p (i ≫ G) g
  have hfg : j ▷ _ ≫ g' = _ ◁ i ≫ f' := by
    rw [← sectionSpaceParameterFamily_parameter p (i ≫ G) g j,
      ← sectionSpaceParameterFamily_restriction p G f i, sq.w]
  rw [sectionSpaceParameterFamily_parameter] at hKan
  obtain ⟨F, hFf, hFg, hFp⟩ := exists_boundaryFamilyExtension_of_relativeBoundaryCellLifts
    P n p G hp f' (sectionSpaceParameterFamily_base p G f) g'
    (sectionSpaceParameterFamily_base p (i ≫ G) g) hfg hKan hcell
  obtain ⟨F', hF'⟩ := exists_sectionSpace_of_parameterFamily p G F hFp
  refine CommSq.HasLift.mk' ⟨F', ?_, ?_⟩
  · apply sectionSpaceParameterFamily_injective p G
    rw [sectionSpaceParameterFamily_parameter, hF', hFf]
  · apply sectionSpaceParameterFamily_injective p (i ≫ G)
    rw [sectionSpaceParameterFamily_restriction, hF', hFg]

end

end HigherToposTheory.PointwiseKanExtension
