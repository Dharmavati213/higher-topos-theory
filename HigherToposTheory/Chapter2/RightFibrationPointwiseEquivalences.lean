module

public import HigherToposTheory.Chapter2.RightFibrationSimplexFiber
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Pointwise equivalences of right fibrations

[HTT Lemma 2.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=100)
compares equivalence on actual vertex fibers with equivalence in the simplicial
slice and on the actual spaces of maps from arbitrary slice objects.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SSet

noncomputable section

private theorem rightAnodyne_whiskerLeft (A : SSet.{u}) {K L : SSet.{u}} {j : K ⟶ L}
    (hj : rightAnodyneExtensions j) : rightAnodyneExtensions (A ◁ j) :=
  rightAnodyneExtensions_cartesianPushoutProduct hj
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet) (initial.to A) j initialIsInitial)

private theorem rightFibrations_ihom_map (A : SSet.{u}) {X S : SSet.{u}} {p : X ⟶ S}
    (hp : rightFibrations p) : rightFibrations ((ihom A).map p) := by
  rintro _ _ _ @⟨n, k, hk⟩
  apply ((ihom.adjunction A).hasLiftingProperty_iff _ p).1
  exact rightAnodyne_whiskerLeft A
    (fun _ _ r hr ↦ hr _ (rightHornInclusions.intro k hk)) _ hp

/-- The actual simplicial mapping space from an arbitrary slice object into a right fibration is Kan. -/
theorem sectionSpace_kanComplex_of_rightFibration {A X S : SSet.{u}} (p : X ⟶ S)
    (hp : rightFibrations p) (a : A ⟶ S) : (sectionSpace p a).KanComplex := by
  have h : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact kanComplex_pullback_of_rightFibrations _ (rightFibrations_ihom_map A hp) _

private theorem rlp_monomorphisms_ihom_map (A : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (monomorphisms SSet.{u}).rlp f) :
    (monomorphisms SSet.{u}).rlp ((ihom A).map f) := by
  intro K L i hi
  let : Mono i := hi
  apply ((ihom.adjunction A).hasLiftingProperty_iff i f).1
  exact hf _ ((tensorLeft A).map_mono i)

private theorem sectionSpacePostcompose_isPullback {A X Y S : SSet.{u}}
    (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ q = p) (a : A ⟶ S) :
    IsPullback (pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a))
      (sectionSpacePostcompose p q f hf a) ((ihom A).map f)
      (pullback.fst ((ihom A).map q) (functionSpaceDiagramPoint a)) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_snd, ← Functor.map_comp, hf]
  exact IsPullback.of_hasPullback _ _

private theorem rlp_monomorphisms_sectionSpacePostcompose {A X Y S : SSet.{u}}
    (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ q = p) (a : A ⟶ S)
    (h : (monomorphisms SSet.{u}).rlp f) :
    (monomorphisms SSet.{u}).rlp (sectionSpacePostcompose p q f hf a) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (sectionSpacePostcompose_isPullback p q f hf a)
    (rlp_monomorphisms_ihom_map A h)

/-- Two maps in the simplicial slice are homotopic when their simplicial cylinder
has the original constant base projection. -/
def SimplicialHomotopicOver {S : SSet.{u}} {P Q : Over S} (f g : P ⟶ Q) : Prop :=
  ∃ H : SSet.Homotopy f.left g.left, H.h ≫ Q.hom = fst P.left Δ[1] ≫ P.hom

/-- A homotopy inverse in the simplicial slice reverses the original map over the same base. -/
def HasSimplicialHomotopyInverseOver {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) : Prop :=
  ∃ r : Q ⟶ P, SimplicialHomotopicOver (f ≫ r) (𝟙 P) ∧
    SimplicialHomotopicOver (r ≫ f) (𝟙 Q)

private abbrev mapSpace {S : SSet.{u}} (A P : Over S) := sectionSpace P.hom A.hom

private abbrev mapSpacePostcompose {S : SSet.{u}} (A : Over S) {P Q : Over S} (f : P ⟶ Q) :
    mapSpace A P ⟶ mapSpace A Q :=
  sectionSpacePostcompose P.hom Q.hom f.left f.w A.hom

private theorem mapSpacePostcompose_comp {S : SSet.{u}} (A : Over S)
    {P Q R : Over S} (f : P ⟶ Q) (g : Q ⟶ R) :
    mapSpacePostcompose A f ≫ mapSpacePostcompose A g = mapSpacePostcompose A (f ≫ g) := by
  apply pullback.hom_ext <;> simp only [mapSpacePostcompose, sectionSpacePostcompose, Category.assoc,
    pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, Over.comp_left, Functor.map_comp]

private theorem mapSpacePostcompose_id {S : SSet.{u}} (A P : Over S) :
    mapSpacePostcompose A (𝟙 P) = 𝟙 (mapSpace A P) := by
  apply pullback.hom_ext
  · simp only [mapSpacePostcompose, sectionSpacePostcompose, pullback.lift_fst, Over.id_left, Category.id_comp]
    rw [(ihom A.left).map_id, Category.comp_id]
  · simp only [mapSpacePostcompose, sectionSpacePostcompose, pullback.lift_snd, Category.id_comp]

private theorem mapSpacePostcompose_rlp_monos {S : SSet.{u}} (A : Over S)
    {P Q : Over S} (f : P ⟶ Q) (h : (monomorphisms SSet.{u}).rlp f.left) :
    (monomorphisms SSet.{u}).rlp (mapSpacePostcompose A f) :=
  rlp_monomorphisms_sectionSpacePostcompose P.hom Q.hom f.left f.w A.hom h


section VerticalMappingPath

private abbrev endpointComparison {K Y S : SSet.{u}} (i : K ⟶ Δ[1]) (q : Y ⟶ S) :=
  Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q

set_option backward.isDefEq.respectTransparency false in
private def endpointBoundary {K T Y S : SSet.{u}} (i : K ⟶ Δ[1]) (q : Y ⟶ S)
    (g : T ⟶ S) (e : K ⊗ T ⟶ Y) (he : e ≫ q = snd K T ≫ g) :
    T ⟶ (endpointComparison i q).pt :=
  (endpointComparison i q).isPullback.lift (curry e) (curry (snd Δ[1] T ≫ g)) (by
    apply uncurry_injective
    change uncurry (curry e ≫ (ihom K).map q) =
      uncurry (curry (snd Δ[1] T ≫ g) ≫ (MonoidalClosed.pre i).app S)
    rw [uncurry_natural_right, uncurry_curry, he, uncurry_pre_app, uncurry_curry,
      CategoryTheory.CartesianMonoidalCategory.whiskerRight_snd_assoc])

set_option backward.isDefEq.respectTransparency false in
private theorem endpointBoundary_condition {K T U Y S : SSet.{u}} (i : K ⟶ Δ[1]) (q : Y ⟶ S)
    (g : U ⟶ S) (e : K ⊗ U ⟶ Y) (he : e ≫ q = snd K U ≫ g) (a : T ⟶ U)
    (H : Δ[1] ⊗ T ⟶ Y) :
    curry H ≫ (endpointComparison i q).π = a ≫ endpointBoundary i q g e he ↔
      i ▷ T ≫ H = K ◁ a ≫ e ∧ H ≫ q = snd Δ[1] T ≫ a ≫ g := by
  let E := endpointComparison i q
  have h₀ : (curry H ≫ E.π) ≫ E.fst = curry (i ▷ T ≫ H) := by
    apply uncurry_injective
    rw [Category.assoc, E.π_fst]
    change uncurry (curry H ≫ (MonoidalClosed.pre i).app Y) =
      uncurry (curry (i ▷ T ≫ H))
    rw [uncurry_pre_app, uncurry_curry, uncurry_curry]
  have h₁ : (curry H ≫ E.π) ≫ E.snd = curry (H ≫ q) := by
    rw [Category.assoc, E.π_snd, curry_natural_right]
    rfl
  have ha₀ : (a ≫ endpointBoundary i q g e he) ≫ E.fst = curry (K ◁ a ≫ e) := by
    rw [Category.assoc, show endpointBoundary i q g e he ≫ E.fst = curry e from
      E.isPullback.lift_fst _ _ _, curry_natural_left]
  have ha₁ : (a ≫ endpointBoundary i q g e he) ≫ E.snd = curry (snd Δ[1] T ≫ a ≫ g) := by
    rw [Category.assoc, show endpointBoundary i q g e he ≫ E.snd = curry (snd Δ[1] U ≫ g) from
      E.isPullback.lift_snd _ _ _]
    calc
      _ = curry ((Δ[1] : SSet.{u}) ◁ a ≫ snd Δ[1] U ≫ g) := (curry_natural_left _ _).symm
      _ = _ := by rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  constructor
  · intro h
    refine ⟨curry_injective ?_, curry_injective ?_⟩
    · exact h₀.symm.trans ((congrArg (· ≫ E.fst) h).trans ha₀)
    · exact h₁.symm.trans ((congrArg (· ≫ E.snd) h).trans ha₁)
  · rintro ⟨hf, hg⟩
    apply E.hom_ext
    · rw [h₀, ha₀, hf]
    · rw [h₁, ha₁, hg]


private abbrev terminalVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

private theorem terminalVertex_rightAnodyne : rightAnodyneExtensions terminalVertex.{u} := by
  change rightAnodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2))
  rw [← terminalHornIso_hom_ι]
  apply (rightFibrations.llp).comp_mem _ _ (MorphismProperty.of_isIso _ _)
  exact fun _ _ q hq ↦ hq _ (rightHornInclusions.intro (1 : Fin 2) (by decide))

@[reassoc]
private theorem terminalVertex_whisker (T : SSet.{u}) :
    terminalVertex.{u} ▷ T = snd Δ[0] T ≫ leftCylinderEndpoint 1 T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [leftCylinderEndpoint, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst, terminalVertex, stdSimplex.δ_zero_eq_const,
      SSet.comp_const]
  · simp only [leftCylinderEndpoint, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd, Category.comp_id]

variable {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)

private abbrev terminalBoundary :=
  endpointBoundary terminalVertex Q.hom P.hom (snd Δ[0] P.left ≫ f.left)
    (by rw [Category.assoc, f.w])

private abbrev mappingPath := pullback (endpointComparison terminalVertex Q.hom).π (terminalBoundary f)

private abbrev pathToSource : mappingPath f ⟶ P.left :=
  pullback.snd (endpointComparison terminalVertex Q.hom).π (terminalBoundary f)

private abbrev pathFamily : mappingPath f ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.left :=
  pullback.fst (endpointComparison terminalVertex Q.hom).π (terminalBoundary f)

private abbrev pathToTarget : mappingPath f ⟶ Q.left :=
  pathFamily f ≫ arrowEndpoint Q.left 0

private theorem pathToSource_rlp_monos (hq : rightFibrations Q.hom) :
    (monomorphisms SSet.{u}).rlp (pathToSource f) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_monomorphisms_internalHomComparison_of_rightAnodyne terminalVertex_rightAnodyne hq _)

private theorem terminalBoundary_condition {T : SSet.{u}} (a : T ⟶ P.left)
    (H : (Δ[1] : SSet.{u}) ⊗ T ⟶ Q.left) :
    curry H ≫ (endpointComparison terminalVertex Q.hom).π = a ≫ terminalBoundary f ↔
      leftCylinderEndpoint 1 T ≫ H = a ≫ f.left ∧ H ≫ Q.hom = snd Δ[1] T ≫ a ≫ P.hom := by
  rw [endpointBoundary_condition, terminalVertex_whisker_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  let e : T ⟶ (Δ[0] : SSet.{u}) ⊗ T :=
    CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from T) (𝟙 T)
  have hs : e ≫ snd Δ[0] T = 𝟙 T := CartesianMonoidalCategory.lift_snd _ _
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨by simpa only [← Category.assoc, hs, Category.id_comp] using congrArg (e ≫ ·) h, hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨congrArg (snd Δ[0] T ≫ ·) h, hb⟩

private theorem mappingPath_condition {T : SSet.{u}} (a : T ⟶ mappingPath f) :
    leftCylinderEndpoint 1 T ≫ uncurry (a ≫ pathFamily f) = a ≫ pathToSource f ≫ f.left ∧
      uncurry (a ≫ pathFamily f) ≫ Q.hom = snd Δ[1] T ≫ a ≫ pathToSource f ≫ P.hom := by
  apply (terminalBoundary_condition f (a ≫ pathToSource f) (uncurry (a ≫ pathFamily f))).1
  rw [curry_uncurry]
  exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) pullback.condition)

private theorem pathToTarget_w : pathToTarget f ≫ Q.hom = pathToSource f ≫ P.hom := by
  have h := (mappingPath_condition f (𝟙 (mappingPath f))).2
  simp only [Category.id_comp] at h
  rw [pathToTarget, ← curry_uncurry (pathFamily f), curry_arrowEndpoint, Category.assoc, h]
  simp [leftCylinderEndpoint]

private def mappingPathConstant : P.left ⟶ mappingPath f :=
  pullback.lift (curry (snd Δ[1] P.left ≫ f.left)) (𝟙 P.left)
    ((terminalBoundary_condition f (𝟙 P.left) _).2
      ⟨by simp [leftCylinderEndpoint], by rw [Category.assoc, f.w, Category.id_comp]⟩)

private theorem mappingPathConstant_toSource : mappingPathConstant f ≫ pathToSource f = 𝟙 P.left :=
  pullback.lift_snd _ _ _

private theorem mappingPathConstant_toTarget : mappingPathConstant f ≫ pathToTarget f = f.left := by
  have h : mappingPathConstant f ≫ pathFamily f = curry (snd Δ[1] P.left ≫ f.left) :=
    pullback.lift_fst _ _ _
  rw [pathToTarget, ← Category.assoc, h, curry_arrowEndpoint]
  simp [leftCylinderEndpoint]


private def discreteBoundary {T Y : SSet.{u}} (l r : T ⟶ Y) : endpointPair.{u} ⊗ T ⟶ Y where
  app d := ↾fun x ↦ if x.1.down then r.app d x.2 else l.app d x.2
  naturality {d e} k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨b⟩, t⟩
    cases b
    · exact ConcreteCategory.congr_hom (l.naturality k) t
    · exact ConcreteCategory.congr_hom (r.naturality k) t

private theorem discreteBoundary_precomp {T U Y : SSet.{u}} (a : T ⟶ U) (l r : U ⟶ Y) :
    endpointPair.{u} ◁ a ≫ discreteBoundary l r = discreteBoundary (a ≫ l) (a ≫ r) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨b⟩, t⟩
  cases b <;> rfl

private theorem discreteEndpoint_boundary {T Y : SSet.{u}} (b : Bool) (l r : T ⟶ Y) :
    discreteEndpoint b T ≫ discreteBoundary l r = if b then r else l := by
  cases b <;> rfl

private abbrev pathPair (P Q : Over S) := pullback P.hom Q.hom

private def pathToPair : mappingPath f ⟶ pathPair P Q :=
  pullback.lift (pathToSource f) (pathToTarget f) (pathToTarget_w f).symm

private def pairBoundaryFamily :
    endpointPair.{u} ⊗ pathPair P Q ⟶ Q.left :=
  discreteBoundary (pullback.snd P.hom Q.hom) (pullback.fst P.hom Q.hom ≫ f.left)

private theorem pairBoundaryFamily_base :
    pairBoundaryFamily f ≫ Q.hom = snd endpointPair (pathPair P Q) ≫ pullback.fst P.hom Q.hom ≫ P.hom := by
  apply discreteEndpoint_hom_ext
  · simp only [← Category.assoc, pairBoundaryFamily, discreteEndpoint_boundary, Bool.false_eq_true, ↓reduceIte,
      discreteEndpoint_snd, Category.id_comp]
    exact pullback.condition.symm
  · simp only [← Category.assoc, pairBoundaryFamily, discreteEndpoint_boundary, ↓reduceIte, discreteEndpoint_snd,
      Category.id_comp]
    rw [Category.assoc, f.w]

private abbrev pairBoundary :=
  endpointBoundary endpointInclusion Q.hom (pullback.fst P.hom Q.hom ≫ P.hom)
    (pairBoundaryFamily f) (pairBoundaryFamily_base f)

private theorem pairBoundary_condition {T : SSet.{u}} (a : T ⟶ pathPair P Q)
    (H : Δ[1] ⊗ T ⟶ Q.left) :
    curry H ≫ (endpointComparison endpointInclusion Q.hom).π = a ≫ pairBoundary f ↔
      leftCylinderEndpoint 0 T ≫ H = a ≫ pullback.snd P.hom Q.hom ∧
      leftCylinderEndpoint 1 T ≫ H = a ≫ pullback.fst P.hom Q.hom ≫ f.left ∧
      H ≫ Q.hom = snd Δ[1] T ≫ a ≫ pullback.fst P.hom Q.hom ≫ P.hom := by
  rw [endpointBoundary_condition]
  simp only [pairBoundaryFamily, discreteBoundary_precomp]
  have h (b : Bool) :
      discreteEndpoint b T ≫ (endpointInclusion.{u} ▷ T ≫ H) =
        leftCylinderEndpoint (if b then 1 else 0) T ≫ H := by
    rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion]
  constructor
  · rintro ⟨hEnds, hBase⟩
    refine ⟨?_, ?_, hBase⟩
    · simpa only [h, discreteEndpoint_boundary, Bool.false_eq_true, ↓reduceIte] using
        congrArg (discreteEndpoint false T ≫ ·) hEnds
    · simpa only [h, discreteEndpoint_boundary, ↓reduceIte] using
        congrArg (discreteEndpoint true T ≫ ·) hEnds
  · rintro ⟨h₀, h₁, hb⟩
    refine ⟨discreteEndpoint_hom_ext ?_ ?_, hb⟩
    · simpa only [h, discreteEndpoint_boundary, Bool.false_eq_true, ↓reduceIte] using h₀
    · simpa only [h, discreteEndpoint_boundary, ↓reduceIte] using h₁

private theorem pathPair_fst : pathToPair f ≫ pullback.fst P.hom Q.hom = pathToSource f :=
  pullback.lift_fst _ _ _

private theorem pathPair_snd : pathToPair f ≫ pullback.snd P.hom Q.hom = pathToTarget f :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pathToPair_isPullback :
    IsPullback (pathFamily f) (pathToPair f) (endpointComparison endpointInclusion Q.hom).π
      (pairBoundary f) := by
  let E := endpointComparison endpointInclusion Q.hom
  have hw : pathFamily f ≫ E.π = pathToPair f ≫ pairBoundary f := by
    rw [← curry_uncurry (pathFamily f)]
    apply (pairBoundary_condition f _ _).2
    have hc := mappingPath_condition f (𝟙 (mappingPath f))
    rw [Category.id_comp] at hc
    simp only [pathPair_snd, ← Category.assoc, pathPair_fst, pathToTarget]
    exact ⟨(curry_uncurry (pathFamily f) ▸ curry_arrowEndpoint 0 (uncurry (pathFamily f))).symm,
      hc.1, hc.2⟩
  apply IsPullback.of_isLimit' ⟨hw⟩
  apply PullbackCone.isLimitAux'
  intro c
  have h := (pairBoundary_condition f c.snd (uncurry c.fst)).1
    ((congrArg (· ≫ E.π) (curry_uncurry c.fst)).trans c.condition)
  have hl : c.fst ≫ (endpointComparison terminalVertex Q.hom).π =
      (c.snd ≫ pullback.fst P.hom Q.hom) ≫ terminalBoundary f := by
    rw [← curry_uncurry c.fst]
    apply (terminalBoundary_condition f _ _).2
    exact ⟨h.2.1.trans (Category.assoc _ _ _).symm, h.2.2.trans (Category.assoc _ _ _).symm⟩
  let l : c.pt ⟶ mappingPath f := pullback.lift c.fst (c.snd ≫ pullback.fst P.hom Q.hom) hl
  have hlF : l ≫ pathFamily f = c.fst := pullback.lift_fst _ _ _
  have hlS : l ≫ pathToSource f = c.snd ≫ pullback.fst P.hom Q.hom := pullback.lift_snd _ _ _
  have hlW : l ≫ pathToPair f = c.snd := by
    apply pullback.hom_ext
    · rw [Category.assoc, pathPair_fst, hlS]
    · rw [Category.assoc, pathPair_snd, pathToTarget, ← Category.assoc, hlF]
      exact ((congrArg (· ≫ arrowEndpoint Q.left 0) (curry_uncurry c.fst)).symm.trans
        (curry_arrowEndpoint 0 (uncurry c.fst))).trans h.1
  refine ⟨l, hlF, hlW, ?_⟩
  intro m hm₁ hm₂
  change m ≫ pathFamily f = c.fst at hm₁
  change m ≫ pathToPair f = c.snd at hm₂
  refine pullback.hom_ext (f := (endpointComparison terminalVertex Q.hom).π)
    (g := terminalBoundary f) (hm₁.trans hlF.symm) ?_
  change m ≫ pathToSource f = l ≫ pathToSource f
  calc
    _ = (m ≫ pathToPair f) ≫ pullback.fst P.hom Q.hom := by rw [Category.assoc, pathPair_fst]
    _ = c.snd ≫ pullback.fst P.hom Q.hom := congrArg (· ≫ pullback.fst P.hom Q.hom) hm₂
    _ = _ := hlS.symm

private theorem pathToTarget_rightFibration (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) :
    rightFibrations (pathToTarget f) := by
  rw [← pathPair_snd]
  exact rightFibrations.comp_mem _ _
    (rightFibrations.of_isPullback (pathToPair_isPullback f)
      (rightFibrations_internalHomComparison hq _)) (rightFibrations.pullback_snd P.hom Q.hom hp)


private abbrev mappingPathOver : Over S := Over.mk (pathToSource f ≫ P.hom)

private abbrev mapToSource : mappingPathOver f ⟶ P := Over.homMk (pathToSource f) rfl

private abbrev mapToTarget : mappingPathOver f ⟶ Q :=
  Over.homMk (pathToTarget f) (pathToTarget_w f)

private abbrev constantOver : P ⟶ mappingPathOver f :=
  Over.homMk (mappingPathConstant f) (by
    change mappingPathConstant f ≫ pathToSource f ≫ P.hom = _
    rw [← Category.assoc, mappingPathConstant_toSource, Category.id_comp])

private theorem constantOver_comp_toSource : constantOver f ≫ mapToSource f = 𝟙 P :=
  Over.OverMorphism.ext (mappingPathConstant_toSource f)

private theorem constantOver_comp_toTarget : constantOver f ≫ mapToTarget f = f :=
  Over.OverMorphism.ext (mappingPathConstant_toTarget f)

end VerticalMappingPath

private abbrev strictFiber {S : SSet.{u}} (P : Over S) (v : (Δ[0] : SSet.{u}) ⟶ S) :=
  pullback P.hom v

private abbrev strictFiberMap {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    strictFiber P v ⟶ strictFiber Q v :=
  vertexFiberMap P.hom Q.hom f.left f.w v

private theorem strictFiberMap_comp {S : SSet.{u}} {P Q R : Over S} (f : P ⟶ Q) (g : Q ⟶ R)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    strictFiberMap f v ≫ strictFiberMap g v = strictFiberMap (f ≫ g) v :=
  vertexFiberMap_comp _ _ _ _ _ f.w g.w v

private theorem strictFiberMap_id {S : SSet.{u}} (P : Over S) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    strictFiberMap (𝟙 P) v = 𝟙 (strictFiber P v) :=
  vertexFiberMap_id P.hom v

private theorem strictFiberMap_isPullback {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (pullback.fst P.hom v) (strictFiberMap f v) f.left (pullback.fst Q.hom v) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  change IsPullback (pullback.fst P.hom v)
    (vertexFiberMap P.hom Q.hom f.left f.w v ≫ pullback.snd Q.hom v) (f.left ≫ Q.hom) v
  rw [vertexFiberMap, pullback.lift_snd, f.w]
  exact IsPullback.of_hasPullback _ _

/-- A pointwise equivalence in the sense of HTT Definition 2.2.3.2 has a simplicial
homotopy inverse on every actual strict vertex fiber. -/
def RightFibrationPointwiseEquivalence {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) : Prop :=
  ∀ v : (Δ[0] : SSet.{u}) ⟶ S, HasSimplicialHomotopyInverse (strictFiberMap f v)

private theorem strictPathTarget_rlp_monos {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : RightFibrationPointwiseEquivalence f) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    (monomorphisms SSet.{u}).rlp (strictFiberMap (mapToTarget f) v) := by
  let R := mappingPathOver f
  let p := strictFiberMap (mapToSource f) v
  let q := strictFiberMap (mapToTarget f) v
  let a := strictFiberMap (constantOver f) v
  have hP := (monomorphisms SSet.{u}).rlp.of_isPullback (strictFiberMap_isPullback (mapToSource f) v)
    (pathToSource_rlp_monos f hq)
  have hQ := rightFibrations.of_isPullback (strictFiberMap_isPullback (mapToTarget f) v)
    (pathToTarget_rightFibration f hp hq)
  have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hR : rightFibrations R.hom := by
    change rightFibrations (pathToSource f ≫ P.hom)
    rw [← pathToTarget_w f]
    exact rightFibrations.comp_mem _ _ (pathToTarget_rightFibration f hp hq) hq
  let A : KanHomotopyCategory.{u} := ⟨strictFiber P v, kanComplex_pullback_of_rightFibrations _ hp _⟩
  let B : KanHomotopyCategory.{u} := ⟨strictFiber Q v, kanComplex_pullback_of_rightFibrations _ hq _⟩
  let D : KanHomotopyCategory.{u} := ⟨strictFiber R v, kanComplex_pullback_of_rightFibrations _ hR _⟩
  let pa : D ⟶ A := KanHomotopyCategory.classOf p
  let qa : D ⟶ B := KanHomotopyCategory.classOf q
  let aa : A ⟶ D := KanHomotopyCategory.classOf a
  have haP : aa ≫ pa = 𝟙 A := by
    change KanHomotopyCategory.classOf (X := A) (Y := A) (a ≫ p) = 𝟙 A
    dsimp only [a, p]
    rw [strictFiberMap_comp, constantOver_comp_toSource, strictFiberMap_id]
    rfl
  have haQ : aa ≫ qa = KanHomotopyCategory.classOf (X := A) (Y := B) (strictFiberMap f v) := by
    change KanHomotopyCategory.classOf (X := A) (Y := B) (a ≫ q) = _
    dsimp only [a, q]
    rw [strictFiberMap_comp, constantOver_comp_toTarget]
  have hpa : IsIso pa := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := D) (Y := A) p).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms p hP)
  have haPiso : IsIso (aa ≫ pa) := haP.symm ▸ inferInstanceAs (IsIso (𝟙 A))
  have haa : IsIso aa := IsIso.of_isIso_comp_right aa pa
  have hc : IsIso (aa ≫ qa) := haQ.symm ▸
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) (strictFiberMap f v)).2 (hf v)
  have hqa : IsIso qa := IsIso.of_isIso_comp_left aa qa
  obtain ⟨t, ⟨H⟩, ⟨K⟩⟩ := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := D) (Y := B) q).1 hqa
  have hDomain : (strictFiber R v).KanComplex := D.isKan
  have hCodomain : (strictFiber Q v).KanComplex := B.isKan
  have hFib : Fibration q := fibration_of_rightFibrations_of_kanComplex q hQ
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse q t H K



set_option backward.isDefEq.respectTransparency false in
private theorem pathToTarget_rlp_monos {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : RightFibrationPointwiseEquivalence f) :
    (monomorphisms SSet.{u}).rlp (pathToTarget f) := by
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _ (pathToTarget_rightFibration f hp hq)
  intro v
  let w := v ≫ Q.hom
  let t := pathToTarget f
  let R := mappingPathOver f
  let k : (Δ[0] : SSet.{u}) ⟶ strictFiber Q w :=
    pullback.lift v (𝟙 _) (Category.id_comp _).symm
  have hk : k ≫ pullback.fst Q.hom w = v := pullback.lift_fst _ _ _
  have hkS : k ≫ pullback.snd Q.hom w = 𝟙 _ := pullback.lift_snd _ _ _
  have hcond : pullback.fst t v ≫ R.hom = pullback.snd t v ≫ w := by
    change pullback.fst t v ≫ pathToSource f ≫ P.hom = _
    rw [← pathToTarget_w f, ← Category.assoc, pullback.condition, Category.assoc]
  let l : pullback t v ⟶ strictFiber R w :=
    pullback.lift (pullback.fst t v) (pullback.snd t v) hcond
  have hl : l ≫ pullback.fst R.hom w = pullback.fst t v := pullback.lift_fst _ _ _
  have hlS : l ≫ pullback.snd R.hom w = pullback.snd t v := pullback.lift_snd _ _ _
  let j := strictFiberMap (mapToTarget f) w
  have hJ : j ≫ pullback.fst Q.hom w = pullback.fst R.hom w ≫ t := pullback.lift_fst _ _ _
  have hJS : j ≫ pullback.snd Q.hom w = pullback.snd R.hom w := pullback.lift_snd _ _ _
  have he : l ≫ j = pullback.snd t v ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hJ, hk, ← Category.assoc, hl, pullback.condition]
    · rw [Category.assoc, Category.assoc, hJS, hkS, hlS, Category.comp_id]
  have h : IsPullback l (pullback.snd t v) j k := by
    apply IsPullback.of_right _ he (strictFiberMap_isPullback (mapToTarget f) w)
    rw [hl, hk]
    exact IsPullback.of_hasPullback _ _
  have hS := (monomorphisms SSet.{u}).rlp.of_isPullback h (strictPathTarget_rlp_monos f hp hq hf w)
  have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (pullback t v) = pullback.snd t v ≫ terminal.from _ from
    terminalIsTerminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hS (MorphismProperty.of_isIso _ _)

end

end HigherToposTheory
