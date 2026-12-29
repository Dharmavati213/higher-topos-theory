module

public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne

/-!
# Joint preservation of sifted colimits

[HTT Proposition 5.5.8.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=525)
(April 2017, printed p. 507).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse functionSpaceDiagramPoint sectionSpace sectionSpaceRestriction
   sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter sectionSpaceHomEquiv_comp_restriction
   rightFibrations rightFibrations_internalHomComparison isPullback_sectionSpaceRestriction
   rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers
   hasSimplicialHomotopyInverse_of_rlp_monomorphisms
   rightAnodyneExtensions_simplicialJoinInr_point mono_rightConeInclusion
   KanHomotopyCategory)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The base of a vertex in an exponential family is the diagram given by
restricting the family to that vertex. -/
private theorem curry_comp_vertex {B T Y : SSet.{u}} (b : B ⊗ T ⟶ Y)
    (v : (Δ[0] : SSet.{u}) ⟶ T) :
    v ≫ curry b = functionSpaceDiagramPoint
      (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b) := by
  have e : (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) ≫
      functionSpaceDiagramPoint (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b) =
      functionSpaceDiagramPoint (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b) := by
    have ht : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← e,
    show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.isTerminalObj₀.hom_ext _ _,
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (fst B (Δ[0] : SSet.{u}) ≫ stdSimplex.isTerminalObj₀.from B) (snd B Δ[0])]

set_option backward.isDefEq.respectTransparency false in
/-- After holding the base family fixed, the function-space comparison for a
right fibration is trivial when the section restriction is trivial at each
vertex of the parameter. -/
private theorem rlp_parametrizedRestriction {A B T X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : rightFibrations p) (b : B ⊗ T ⟶ Y)
    (q : internalHom.PullbackObjObj i p)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ T,
      (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p
        (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b))) :
    (monomorphisms SSet.{u}).rlp
      (pullback.snd q.π (pullback.fst q.snd (curry b))) := by
  let r := pullback.fst q.snd (curry b)
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _
    (rightFibrations.pullback_snd q.π r (rightFibrations_internalHomComparison hp q))
  intro w
  let v := w ≫ pullback.snd q.snd (curry b)
  let g := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b
  have hw : (w ≫ r) ≫ q.snd = functionSpaceDiagramPoint g := by
    dsimp only [r, v, g]
    rw [Category.assoc, pullback.condition, ← Category.assoc, curry_comp_vertex]
  obtain ⟨k, hk₁, hk₂, hk⟩ := isPullback_sectionSpaceRestriction i p g q
  have hpre : functionSpaceDiagramPoint g ≫ (pre i).app Y =
      functionSpaceDiagramPoint (i ≫ g) := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
      (SSet.functionSpaceVertexEquiv_pre i g)
  have hq : q.fst ≫ (ihom A).map p = q.snd ≫ (pre i).app Y := q.isPullback.w
  let z : Δ[0] ⟶ sectionSpace p (i ≫ g) :=
    pullback.lift ((w ≫ r) ≫ q.fst) (𝟙 _) (by
      change ((w ≫ r) ≫ q.fst) ≫ _ = _
      rw [Category.assoc, hq, ← Category.assoc, hw, hpre]
      exact (Category.id_comp _).symm)
  have hz : z ≫ k = w ≫ r := by
    apply q.hom_ext
    · rw [Category.assoc, hk₁]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hk₂, ← Category.assoc,
        show z ≫ pullback.snd _ _ = 𝟙 _ from pullback.lift_snd _ _ _, Category.id_comp]
      exact hw.symm
  have hs := (IsPullback.of_hasPullback (pullback.snd q.π r) w).paste_horiz
    (IsPullback.of_hasPullback q.π r)
  have hs' := (IsPullback.of_hasPullback (sectionSpaceRestriction i p g) z).paste_horiz hk
  rw [hz] at hs'
  let e := hs.isoPullback ≪≫ hs'.isoPullback.symm
  have hr := (monomorphisms SSet.{u}).rlp.pullback_snd _ z (h v)
  let e₀ := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  have hh := (monomorphisms SSet.{u}).rlp.comp_mem _ e₀.hom
    ((monomorphisms SSet.{u}).rlp.comp_mem e.hom _ (rlp_of_isIso _ _) hr) (rlp_of_isIso _ _)
  convert hh using 1
  exact terminalIsTerminal.hom_ext _ _

@[reassoc]
private theorem assocInv_fst (B T U : SSet.{u}) :
    (α_ B T U).inv ≫ fst (B ⊗ T) U = B ◁ fst T U := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise equivalences of section restrictions give an equivalence on
sections over the whole parameter simplicial set. -/
private theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_whiskerRight
    {A B T X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    (hp : rightFibrations p) (b : B ⊗ T ⟶ Y)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse
      (sectionSpaceRestriction i p (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b))) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ▷ T) p b) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have hr := rlp_parametrizedRestriction i p hp b q fun v ↦ by
    let g := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ b
    change (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p g)
    let := fibration_sectionSpaceRestriction hp i g
    let := sectionSpace_kanComplex_of_rightFibration p hp g
    let := sectionSpace_kanComplex_of_rightFibration p hp (i ≫ g)
    obtain ⟨s, ⟨H⟩, ⟨J⟩⟩ := h v
    exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_homotopyInverse
      _ s H J
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  intro U V j hj
  let : Mono j := hj
  constructor
  intro a d sq
  let F := (sectionSpaceHomEquiv p b U a).val
  let G := (sectionSpaceHomEquiv p ((i ▷ T) ≫ b) V d).val
  let F' := curry ((α_ B T U).inv ≫ F)
  let G' := curry ((α_ A T V).inv ≫ G)
  have hd : F' ≫ (pre i).app X = (T ◁ j) ≫ G' := by
    have hh := congrArg (fun f ↦ (sectionSpaceHomEquiv p ((i ▷ T) ≫ b) U f).val) sq.w
    rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_parameter] at hh
    change (i ▷ T) ▷ U ≫ F = (A ⊗ T) ◁ j ≫ G at hh
    dsimp only [F', G']
    rw [curry_pre_app, ← curry_natural_left, associator_inv_naturality_left_assoc,
      associator_inv_naturality_right_assoc, hh]
  have hF : F' ≫ (ihom B).map p = fst T U ≫ curry b := by
    dsimp only [F']
    rw [← curry_natural_right, Category.assoc, (sectionSpaceHomEquiv p b U a).property, assocInv_fst_assoc, curry_natural_left]
  have hG : G' ≫ (ihom A).map p = (fst T V ≫ curry b) ≫ (pre i).app Y := by
    dsimp only [G']
    rw [← curry_natural_right, Category.assoc, (sectionSpaceHomEquiv p ((i ▷ T) ≫ b) V d).property, assocInv_fst_assoc, ← curry_natural_left, curry_pre_app,
      whisker_exchange_assoc]
  let v := q.isPullback.lift G' (fst T V ≫ curry b) hG
  let r := pullback.fst q.snd (curry b)
  let d' := pullback.lift v (fst T V) (IsPullback.lift_snd _ _ _ _)
  have hh : F' ≫ q.π = (T ◁ j) ≫ d' ≫ r := by
    have hv : d' ≫ r = v := pullback.lift_fst _ _ _
    rw [hv]
    apply q.hom_ext
    · simp only [Category.assoc, q.π_fst, v, IsPullback.lift_fst]
      exact hd
    · simp only [Category.assoc, q.π_snd, v, IsPullback.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      exact hF
  let a' := pullback.lift F' ((T ◁ j) ≫ d') (by rw [Category.assoc]; exact hh)
  have sq' : CommSq a' (T ◁ j) (pullback.snd q.π r) d' :=
    ⟨by exact pullback.lift_snd _ _ _⟩
  have := hr (T ◁ j) ((tensorLeft T).map_mono j)
  let L' := sq'.lift ≫ pullback.fst q.π r
  have hL' : L' ≫ q.π = v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq'.fac_right]
    exact pullback.lift_fst _ _ _
  have hLp : L' ≫ (ihom B).map p = fst T V ≫ curry b := by
    have he : q.π ≫ q.snd = (ihom B).map p := q.π_snd
    rw [← he, ← Category.assoc, hL']
    exact IsPullback.lift_snd _ _ _ _
  let L := (α_ B T V).hom ≫ uncurry L'
  have hL : L ≫ p = fst (B ⊗ T) V ≫ b := by
    dsimp only [L]
    rw [Category.assoc, ← uncurry_natural_right, hLp, uncurry_natural_left, uncurry_curry,
      ← Category.assoc]
    rw [← assocInv_fst, Iso.hom_inv_id_assoc]
  let l := (sectionSpaceHomEquiv p b V).symm ⟨L, hL⟩
  have hl : (sectionSpaceHomEquiv p b V l).val = L := by simp [l]
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (sectionSpaceHomEquiv p b U).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, hl]
    change (B ⊗ T) ◁ j ≫ L = F
    have he : (T ◁ j) ≫ L' = F' := by
      dsimp only [L']
      rw [← Category.assoc, sq'.fac_left]
      exact pullback.lift_fst _ _ _
    dsimp only [L]
    rw [associator_naturality_right_assoc, ← uncurry_natural_left, he]
    simp [F']
  · apply (sectionSpaceHomEquiv p ((i ▷ T) ≫ b) V).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, hl]
    change (i ▷ T) ▷ V ≫ L = G
    have he : L' ≫ (pre i).app X = G' := by
      have hi : q.π ≫ q.fst = (pre i).app X := q.π_fst
      rw [← hi, ← Category.assoc, hL']
      exact IsPullback.lift_fst _ _ _ _
    dsimp only [L]
    rw [associator_naturality_left_assoc, ← uncurry_pre_app, he]
    simp [G']

private abbrev rightCone (A : SSet.{u}) := simplicialJoin A (Δ[0] : SSet.{u})
private abbrev coneBase (A : SSet.{u}) := simplicialJoinInl A (Δ[0] : SSet.{u})
private abbrev conePoint (A : SSet.{u}) := simplicialJoinInr A (Δ[0] : SSet.{u})

private abbrev atFirst {A : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ A) (T : SSet.{u}) :
    T ⟶ A ⊗ T :=
  lift (stdSimplex.isTerminalObj₀.from T ≫ x) (𝟙 T)

private theorem atFirst_natural {A T T' : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ A)
    (i : T ⟶ T') :
    atFirst x T ≫ (A ◁ i) = i ≫ atFirst x T' := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from T)
      (i ≫ stdSimplex.isTerminalObj₀.from T')
    simpa only [atFirst, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.lift_fst] using congrArg (· ≫ x) h
  · simp

private theorem isCofinal_atFirst {A : SSet.{u}} {x : (Δ[0] : SSet.{u}) ⟶ A}
    (hx : IsCofinal x) (T : SSet.{u}) : IsCofinal (atFirst x T) := by
  let e : T ≅ T ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)
      inv := fst _ _
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have h : e.hom ≫ (T ◁ x) ≫ (β_ T A).hom = atFirst x T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [e, atFirst]
  rw [← h, ← Category.assoc]
  let : IsIso e.hom := e.isIso_hom
  exact ((isCofinal_of_isIso e.hom).comp (hx.whiskerLeft T)).comp
    (isCofinal_of_isIso (β_ T A).hom)

private theorem isCofinal_conePoint (A : SSet.{u}) : IsCofinal (conePoint A) :=
  isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    (rightAnodyneExtensions_simplicialJoinInr_point A))

private def productConeComparison (A B : SSet.{u}) :
    rightCone (A ⊗ B) ⟶ rightCone A ⊗ rightCone B :=
  lift (simplicialJoinBifunctor.map (fst A B ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    (simplicialJoinBifunctor.map (snd A B ×ₘ 𝟙 (Δ[0] : SSet.{u})))

private theorem coneBase_productConeComparison (A B : SSet.{u}) :
    coneBase (A ⊗ B) ≫ productConeComparison A B =
      (coneBase A ▷ B) ≫ (rightCone A ◁ coneBase B) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [productConeComparison, simplicialJoinInl_naturality]

private theorem isCofinal_productConeComparison (A B : SSet.{u}) :
    IsCofinal (productConeComparison A B) := by
  apply (isCofinal_comp_iff (isCofinal_conePoint (A ⊗ B)) _).1
  have h : conePoint (A ⊗ B) ≫ productConeComparison A B =
      conePoint B ≫ atFirst (conePoint A) (rightCone B) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [productConeComparison, atFirst, simplicialJoinInr_naturality, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (conePoint B ≫
          stdSimplex.isTerminalObj₀.from (rightCone B)) (𝟙 _)]
    · simp [productConeComparison, atFirst, simplicialJoinInr_naturality, ← Category.assoc]
  rw [h]
  exact (isCofinal_conePoint B).comp (isCofinal_atFirst (isCofinal_conePoint A) _)

open LeanFormalizations.Quasicategories.KanHomotopyCategory in
private abbrev sectionRestrictionClass {A B X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {b : B ⟶ Y} {a : A ⟶ Y} (i : A ⟶ B) (hi : i ≫ b = a) :
    (⟨_, sectionSpace_kanComplex_of_rightFibration p hp b⟩ : KanHomotopyCategory) ⟶
      ⟨_, sectionSpace_kanComplex_of_rightFibration p hp a⟩ :=
  classOf (sectionSpaceRestrictTo p i hi)

open LeanFormalizations.Quasicategories.KanHomotopyCategory in
private theorem sectionRestrictionClass_comp {A B C X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {c : C ⟶ Y} {b : B ⟶ Y} {a : A ⟶ Y}
    (i : A ⟶ B) (j : B ⟶ C) (hj : j ≫ c = b) (hi : i ≫ b = a) :
    sectionRestrictionClass hp j hj ≫ sectionRestrictionClass hp i hi =
      sectionRestrictionClass hp (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  rw [sectionRestrictionClass, sectionRestrictionClass, ← classOf_comp, sectionSpaceRestrictTo_comp]

open LeanFormalizations.Quasicategories.KanHomotopyCategory in
private theorem isIso_sectionRestrictionClass_iff {A B X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {b : B ⟶ Y} {a : A ⟶ Y} (i : A ⟶ B) (hi : i ≫ b = a) :
    IsIso (sectionRestrictionClass hp i hi) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b) :=
  (isIso_classOf_iff_hasSimplicialHomotopyInverse _).trans
    (hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p i hi)

private theorem isIso_sectionRestrictionClass_of_isCofinal {A B X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {b : B ⟶ Y} {a : A ⟶ Y} (i : A ⟶ B) (hi : i ≫ b = a)
    (hc : IsCofinal i) :
    IsIso (sectionRestrictionClass hp i hi) :=
  (isIso_sectionRestrictionClass_iff hp i hi).2
    (((isCofinal_iff_isRightCofinal _).1 hc).hasSimplicialHomotopyInverse_restriction hp b)

private theorem sectionRestrictionClass_congr {A B X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {b : B ⟶ Y} {a : A ⟶ Y} {i j : A ⟶ B}
    (h : i = j) (hi : i ≫ b = a) (hj : j ≫ b = a) :
    sectionRestrictionClass hp i hi = sectionRestrictionClass hp j hj := by
  subst j
  rfl

/-- Absolute iterated colimits for a coherent map on a product of two right cones.
It suffices to use the columns over the base of the second cone and the row
over the apex of the first. -/
private theorem isColimitDiagram_productCone {A B E : SSet.{u}} [E.Quasicategory]
    (H : rightCone A ⊗ rightCone B ⟶ E)
    (hcol : ∀ y : (Δ[0] : SSet.{u}) ⟶ B,
      IsColimitDiagram (lift (𝟙 (rightCone A))
        (stdSimplex.isTerminalObj₀.from (rightCone A) ≫ y ≫ coneBase B) ≫ H))
    (hrow : IsColimitDiagram (atFirst (conePoint A) (rightCone B) ≫ H)) :
    IsColimitDiagram (productConeComparison A B ≫ H) := by
  apply (isColimitDiagram_iff_representableSectionRestriction _).2
  intro z
  let p := simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ E)
  have hp : rightFibrations p := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  let j := rightCone A ◁ coneBase B
  let i := coneBase A ▷ B
  let a := atFirst (conePoint A) B
  let a' := atFirst (conePoint A) (rightCone B)
  let γ := productConeComparison A B
  have ha : IsCofinal a := isCofinal_atFirst (isCofinal_conePoint A) _
  have ha' : IsCofinal a' := isCofinal_atFirst (isCofinal_conePoint A) _
  let hJ : j ≫ H = j ≫ H := rfl
  let hA : a ≫ (j ≫ H) = (a ≫ j) ≫ H := (Category.assoc _ _ _).symm
  let hA' : a' ≫ H = a' ≫ H := rfl
  let hR : coneBase B ≫ (a' ≫ H) = (a ≫ j) ≫ H := by
    rw [← Category.assoc, atFirst_natural]
  let := isIso_sectionRestrictionClass_of_isCofinal hp a hA ha
  let := isIso_sectionRestrictionClass_of_isCofinal hp a' hA' ha'
  have hRowIso := (isIso_sectionRestrictionClass_iff hp _ hR).2
    ((isColimitDiagram_iff_representableSectionRestriction _).1 hrow z)
  have hsquare : sectionRestrictionClass hp j hJ ≫ sectionRestrictionClass hp a hA =
      sectionRestrictionClass hp a' hA' ≫ sectionRestrictionClass hp (coneBase B) hR := by
    rw [sectionRestrictionClass_comp, sectionRestrictionClass_comp]
    exact sectionRestrictionClass_congr hp (atFirst_natural (conePoint A) (coneBase B)).symm _ _
  let : IsIso (sectionRestrictionClass hp j hJ) := by
    let := hRowIso
    have hs : IsIso (sectionRestrictionClass hp j hJ ≫ sectionRestrictionClass hp a hA) :=
      hsquare.symm ▸ inferInstanceAs (IsIso (sectionRestrictionClass hp a' hA' ≫
        sectionRestrictionClass hp (coneBase B) hR))
    exact (isIso_comp_right_iff _ _).1 hs
  let hI : i ≫ (j ≫ H) = (i ≫ j) ≫ H := (Category.assoc _ _ _).symm
  have hColIso : IsIso (sectionRestrictionClass hp i hI) := by
    let : Mono (coneBase A) := mono_rightConeInclusion A
    apply (isIso_sectionRestrictionClass_iff hp i hI).2
    apply hasSimplicialHomotopyInverse_sectionSpaceRestriction_whiskerRight (coneBase A) p hp (j ≫ H)
    intro y
    have hEq : lift (𝟙 (rightCone A)) (stdSimplex.isTerminalObj₀.from (rightCone A) ≫ y) ≫ (j ≫ H) =
        lift (𝟙 (rightCone A)) (stdSimplex.isTerminalObj₀.from (rightCone A) ≫ y ≫ coneBase B) ≫ H := by
      rw [← Category.assoc]
      congr 1
    rw [hEq]
    exact (isColimitDiagram_iff_representableSectionRestriction _).1 (hcol y) z
  let := hColIso
  let hΓ : γ ≫ H = γ ≫ H := rfl
  let hBase : coneBase (A ⊗ B) ≫ (γ ≫ H) = (i ≫ j) ≫ H := by
    rw [← Category.assoc, coneBase_productConeComparison]
  let := isIso_sectionRestrictionClass_of_isCofinal hp γ hΓ
    (isCofinal_productConeComparison A B)
  apply (isIso_sectionRestrictionClass_iff hp _ hBase).1
  apply (isIso_comp_left_iff (sectionRestrictionClass hp γ hΓ) _).1
  have hComp : sectionRestrictionClass hp γ hΓ ≫ sectionRestrictionClass hp (coneBase (A ⊗ B)) hBase =
      sectionRestrictionClass hp j hJ ≫ sectionRestrictionClass hp i hI := by
    rw [sectionRestrictionClass_comp, sectionRestrictionClass_comp]
    exact sectionRestrictionClass_congr hp (coneBase_productConeComparison A B) _ _
  rw [hComp]
  infer_instance

private theorem isColimitDiagram_postcomp_iso {K C D : SSet.{u}} (e : C ≅ D)
    (c : rightCone K ⟶ C) (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ e.hom) := by
  let p := coneBase K ≫ c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let h : 𝟙 K ≫ (p ≫ e.hom) ≫ e.inv = p := by simp
  let t := simplicialUndercategoryChange (p ≫ e.hom) (𝟙 K) e.inv h
  let e' : simplicialUndercategory p ≅ simplicialUndercategory (p ≫ e.hom) :=
    { hom := simplicialUndercategoryPostcomp p e.hom
      inv := t
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv p _).injective
        apply Subtype.ext
        rw [show t = simplicialUndercategoryChange (p ≫ e.hom) (𝟙 K) e.inv h from rfl,
          simplicialUndercategoryHomEquiv_change, ← Category.id_comp
            (simplicialUndercategoryPostcomp p e.hom), simplicialUndercategoryHomEquiv_postcomp]
        simp [← prod_id]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv (p ≫ e.hom) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_postcomp, ← Category.id_comp t,
          show t = simplicialUndercategoryChange (p ≫ e.hom) (𝟙 K) e.inv h from rfl,
          simplicialUndercategoryHomEquiv_change]
        simp [← prod_id] }
  have hv : IsInfinityColimit p v := hc
  have hv' : IsInfinityColimit (p ≫ e.hom)
      ((simplicialUndercategoryPostcomp p e.hom).app _ v) :=
    LeanFormalizations.Quasicategories.IsFinal.map_iso hv (SSet.opFunctor.mapIso e')
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp] at hv'
  simpa only [v, Equiv.apply_symm_apply] using hv'

private abbrev binaryFamily (C D : SSet.{u}) (i : ULift.{u} Bool) : SSet.{u} :=
  Bool.rec C D i.down

private def binaryProductLeg (C D : SSet.{u}) :
    ∀ i, C ⊗ D ⟶ binaryFamily C D i := by
  rintro ⟨b⟩
  cases b
  · exact fst C D
  · exact snd C D

private def binaryProductIso (C D : SSet.{u}) : C ⊗ D ≅ ∏ᶜ binaryFamily C D where
  hom := Pi.lift (binaryProductLeg C D)
  inv := lift (Pi.π (binaryFamily C D) ⟨false⟩) (Pi.π (binaryFamily C D) ⟨true⟩)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Pi.lift_comp_π, Category.id_comp]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Pi.lift_comp_π, Category.id_comp]
      rfl
  inv_hom_id := by
    apply Pi.hom_ext
    rintro ⟨b⟩
    cases b
    · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact CartesianMonoidalCategory.lift_fst _ _
    · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact CartesianMonoidalCategory.lift_snd _ _

/-- The projections of an actual binary product cocone are colimit cocones. -/
private theorem isColimitDiagram_tensor_projections {K C D : SSet.{u}}
    (c : rightCone K ⟶ C ⊗ D) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ fst C D) ∧ IsColimitDiagram (c ≫ snd C D) := by
  have h := (isColimitDiagram_pi_iff (c ≫ (binaryProductIso C D).hom)).1
    (isColimitDiagram_postcomp_iso (binaryProductIso C D) c hc)
  exact ⟨by simpa [binaryProductIso, binaryProductLeg] using h ⟨false⟩,
    by simpa [binaryProductIso, binaryProductLeg] using h ⟨true⟩⟩

/-- HTT Proposition 5.5.8.6. For a small simplicial shape with a vertex and
cofinal diagonal, separate preservation of colimit cones implies joint
preservation. The conclusion uses the image of the supplied cone.
The proof only needs the colimit cones already supplied to it. -/
theorem isColimitDiagram_postcomp_of_preservesSiftedColimitsSeparately
    {K C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (_hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    (_hC : ∀ p : K ⟶ C, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c)
    (_hD : ∀ p : K ⟶ D, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c)
    (_hE : ∀ p : K ⟶ E, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ E,
      simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c)
    (f : C ⊗ D ⟶ E)
    (hCsep : ∀ y : (Δ[0] : SSet.{u}) ⟶ D, ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram c →
        IsColimitDiagram (c ≫ lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ y) ≫ f))
    (hDsep : ∀ x : (Δ[0] : SSet.{u}) ⟶ C, ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
      IsColimitDiagram c →
        IsColimitDiagram (c ≫ lift (stdSimplex.isTerminalObj₀.from D ≫ x) (𝟙 D) ≫ f))
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C ⊗ D) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ f) := by
  let cC := c ≫ fst C D
  let cD := c ≫ snd C D
  obtain ⟨hcC, hcD⟩ := isColimitDiagram_tensor_projections c hc
  let H := (cC ⊗ₘ cD) ≫ f
  have hcol : ∀ y : (Δ[0] : SSet.{u}) ⟶ K,
      IsColimitDiagram (lift (𝟙 (rightCone K))
        (stdSimplex.isTerminalObj₀.from (rightCone K) ≫ y ≫ coneBase K) ≫ H) := by
    intro y
    have h : lift (𝟙 (rightCone K))
        (stdSimplex.isTerminalObj₀.from (rightCone K) ≫ y ≫ coneBase K) ≫ (cC ⊗ₘ cD) =
        cC ≫ lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ y ≫ coneBase K ≫ cD) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have h := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from (rightCone K))
          (cC ≫ stdSimplex.isTerminalObj₀.from C)
        simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd] using congrArg (· ≫ y ≫ coneBase K ≫ cD) h
    dsimp only [H]
    rw [← Category.assoc, h, Category.assoc]
    exact hCsep (y ≫ coneBase K ≫ cD) cC hcC
  have hrow : IsColimitDiagram (atFirst (conePoint K) (rightCone K) ≫ H) := by
    have h : atFirst (conePoint K) (rightCone K) ≫ (cC ⊗ₘ cD) =
        cD ≫ lift (stdSimplex.isTerminalObj₀.from D ≫ conePoint K ≫ cC) (𝟙 D) := by
      apply CartesianMonoidalCategory.hom_ext
      · have h := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from (rightCone K))
          (cD ≫ stdSimplex.isTerminalObj₀.from D)
        simpa only [atFirst, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst] using congrArg (· ≫ conePoint K ≫ cC) h
      · simp
    dsimp only [H]
    rw [← Category.assoc, h, Category.assoc]
    exact hDsep (conePoint K ≫ cC) cD hcD
  have hprod := isColimitDiagram_productCone H hcol hrow
  have hImage := (isColimitDiagram_restrict_iff hdiag _).1 hprod
  have he : simplicialJoinBifunctor.map (lift (𝟙 K) (𝟙 K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      productConeComparison K K ≫ H = c ≫ f := by
    rw [← Category.assoc]
    have hd : simplicialJoinBifunctor.map (lift (𝟙 K) (𝟙 K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        productConeComparison K K = lift (𝟙 (rightCone K)) (𝟙 (rightCone K)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, productConeComparison, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, ← Functor.map_comp, prod_comp,
          CartesianMonoidalCategory.lift_fst, Category.id_comp, ← prod_id]
        exact CategoryTheory.Functor.map_id _ _
      · rw [Category.assoc, productConeComparison, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, ← Functor.map_comp, prod_comp,
          CartesianMonoidalCategory.lift_snd, Category.id_comp, ← prod_id]
        exact CategoryTheory.Functor.map_id _ _
    rw [hd]
    dsimp only [H]
    rw [← Category.assoc]
    congr 1
  exact he ▸ hImage

end

end HigherToposTheory
