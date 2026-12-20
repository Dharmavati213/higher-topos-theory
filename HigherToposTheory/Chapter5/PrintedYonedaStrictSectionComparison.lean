module

public import HigherToposTheory.Chapter5.PrintedYonedaSections
public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.PrintedYonedaSections
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import all LeanFormalizations.Quasicategories.CofinalComposition
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences

/-!
# Strict section comparison for the printed Yoneda map

The parameter of the universal lift is the right mapping space of the
literal presheaves. Restricting its initial lift to the strict identity
gives a fixed point of the classifier fibre. The prism it lifts is the
original transformation prism evaluated at the original indexing vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A : SSet.{u}} (x y : A _⦋0⦌)

local notation "p" => pointedSpacesProjection
local notation "v(" a ")" => printedYonedaEvaluationVertex a
local notation "M(" a ", " b ")" => rightMappingSpace (printedYonedaVertex a) (printedYonedaVertex b)
local notation "i(" a ")" => printedYonedaStrictIdentity a
local notation "d(" a ", " b ")" => printedYonedaStrictProjection a ≫ printedYonedaPresheaf b
local notation "e(" a ")" => printedYonedaStrictIdentity a ≫ printedYonedaStrictToPullback a

/-- The actual strict fibre of the target classifier pullback at the
original source vertex, written as the pointed fibre of its value. -/
abbrev printedYonedaValueFiber : SSet.{u + 1} :=
  pullback p (SSet.const (X := Δ[0]) ((printedYonedaPresheaf y).app (op ⦋0⦌) v(x)))

/-- Evaluation of the chosen sections at the original identity, with its
target identified with the strict fibre of the actual target presheaf. -/
def printedYonedaSectionIdentityEvaluation :
    sectionSpace p d(x, y) ⟶ printedYonedaValueFiber x y :=
  pointSectionEvaluation p d(x, y) i(x) ≫
    eqToHom (congrArg (fun a : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} ↦ pullback p a) (printedYonedaStrictIdentity_target x y))

/-- The actual strict target representable fibre maps to the same value
fibre by the classifier comparison over the original index. -/
def printedYonedaStrictTargetFiberComparison :
    pullback (printedYonedaStrictProjection y) (SSet.const (X := Δ[0]) v(x)) ⟶ printedYonedaValueFiber x y :=
  let k := pullback.fst (printedYonedaStrictProjection y) (SSet.const (X := Δ[0]) v(x)) ≫
    printedYonedaStrictToPullback y ≫ pullback.fst p (printedYonedaPresheaf y)
  pullback.lift k (pullback.snd _ _) (by
    dsimp only [k]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc
      (printedYonedaStrictToPullback y), printedYonedaStrictToPullback_projection,
      ← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp])

/-- Identity evaluation on the original strict representable has
all-monomorphism lifting. -/
theorem rlp_monomorphisms_printedYonedaSectionIdentityEvaluation [A.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (printedYonedaSectionIdentityEvaluation x y) :=
  (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
    (rlp_monomorphisms_printedYonedaIdentityEvaluation x y)
    (MorphismProperty.rlp_of_isIso _ _)

private abbrev extendAt (T : SSet.{u+1}) :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[0]) (𝟙 T) ≫ e(x) ▷ T

/-- Restrict the existing universal prism lift to the original identity,
keeping the full right mapping parameter and the interval. -/
def printedYonedaPrismAtIdentity :
    M(x, y) ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
  extendAt x _ ≫ uncurry (printedYonedaRightMappingPrismLift x y)

private theorem extendAt_eq (T : SSet.{u+1}) :
    extendAt x T = lift (SSet.const (SSet.yonedaEquiv e(x))) (𝟙 T) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, SSet.const_comp, CartesianMonoidalCategory.lift_fst]
    have hz : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u+1})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    rw [← hz, ← SSet.yonedaEquiv_comp, Category.id_comp]
  · simp [extendAt]

private theorem extendAt_natural {T U : SSet.{u+1}} (f : T ⟶ U) :
    f ≫ extendAt x U = extendAt x T ≫ (pullback p (printedYonedaPresheaf x) ◁ f) := by
  rw [extendAt_eq, extendAt_eq]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [SSet.comp_const]

/-- The terminal end of this very lift is the first leg of section
evaluation on the original identity. -/
theorem printedYonedaPrismAtIdentity_terminal :
    SSet.ι₁ ≫ printedYonedaPrismAtIdentity x y =
      printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y ≫
        pullback.fst _ _ := by
  symm
  simp only [printedYonedaSectionIdentityEvaluation, Category.assoc]
  rw [pullback_fst_after_point_cast p (printedYonedaStrictIdentity_target x y)]
  have h := printedYonedaRightMappingToSections_atIdentity x y (𝟙 M(x, y))
  simp only [Category.id_comp, id_whiskerRight] at h
  rw [h, printedYonedaPrismAtIdentity, ← Category.assoc SSet.ι₁, extendAt_natural,
    Category.assoc, ← uncurry_natural_left]
  simp only [extendAt, Category.assoc]

private theorem prism_cast {S T : SSet.{u + 1}} {a b a' b' : S _⦋0⦌}
    (ha : a = a') (hb : b = b') (f : T ⟶ rightMappingSpace a b) :
    cylinderFamilyPrism
      (f ≫ (eqToHom (by rw [ha, hb]) : rightMappingSpace a b ⟶ rightMappingSpace a' b') ≫
        rightMappingSpaceCylinderInclusion a' b') =
      cylinderFamilyPrism (f ≫ rightMappingSpaceCylinderInclusion a b) := by
  subst a' b'
  simp

/-- After restricting the universal lift at the literal identity, its
projection is the actual presheaf cylinder evaluated at the original
vertex of the index. -/
theorem printedYonedaPrismAtIdentity_projection :
    printedYonedaPrismAtIdentity x y ≫ p =
      cylinderFamilyPrism
        (rightMappingSpaceCylinderInclusion (printedYonedaVertex x) (printedYonedaVertex y)) ≫
        evalAtVertex v(x) spaces.{u} := by
  let c := printedYonedaDiagramMappingCast x y
  rw [printedYonedaPrismAtIdentity, Category.assoc, ← uncurry_natural_right,
    printedYonedaRightMappingPrismLift, Category.assoc
      (printedYonedaDiagramMappingCast x y ▷ Δ[1]), diagramRightMappingPrismLift_projection,
    sourcePrism, ← Category.assoc (printedYonedaDiagramMappingCast x y ▷ Δ[1]),
    ← cylinderFamilyPrism_precomp, overSource, uncurry_pre_app]
  have hc : cylinderFamilyPrism
      (c ≫ rightMappingSpaceCylinderInclusion _ _) =
      cylinderFamilyPrism
        (rightMappingSpaceCylinderInclusion (printedYonedaVertex x) (printedYonedaVertex y)) := by
    simpa only [c, printedYonedaDiagramMappingCast, Category.id_comp] using
      prism_cast (printedYonedaPresheaf_asVertex x) (printedYonedaPresheaf_asVertex y) (𝟙 _)
  rw [hc, comp_evalAtVertex, ← Category.assoc (extendAt x _)]
  apply congrArg (· ≫ uncurry _)
  rw [extendAt_eq]
  have hπ : diagramSourceProjection p (printedYonedaPresheaf x) =
      pullback.snd p (printedYonedaPresheaf x) := rfl
  apply CartesianMonoidalCategory.hom_ext
  · change (lift (SSet.const (SSet.yonedaEquiv e(x))) (𝟙 _)) ≫
        ((diagramSourceProjection p (printedYonedaPresheaf x)) ▷ _) ≫ fst _ _ =
      lift (SSet.const v(x)) (𝟙 _) ≫ fst _ _
    rw [CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.lift_fst, SSet.const_comp, ← SSet.yonedaEquiv_comp,
      hπ, Category.assoc, printedYonedaStrictToPullback_projection,
      printedYonedaStrictIdentity_projection, SSet.yonedaEquiv_const]
  · change (lift (SSet.const (SSet.yonedaEquiv e(x))) (𝟙 _)) ≫
        ((diagramSourceProjection p (printedYonedaPresheaf x)) ▷ _) ≫
          CartesianMonoidalCategory.snd _ _ = lift (SSet.const v(x)) (𝟙 _) ≫
            CartesianMonoidalCategory.snd _ _
    rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]

/-- At the initial end, the restricted lift is the classifier image of
the literal identity of the strict source representable. -/
theorem printedYonedaPrismAtIdentity_initial :
    SSet.ι₀ ≫ printedYonedaPrismAtIdentity x y =
      SSet.const (SSet.yonedaEquiv (e(x) ≫ pullback.fst p (printedYonedaPresheaf x))) := by
  rw [printedYonedaPrismAtIdentity, ← Category.assoc, extendAt_natural, Category.assoc, ← uncurry_natural_left,
    printedYonedaRightMappingPrismLift, SSet.ι₀_comp_assoc, diagramRightMappingPrismLift_initial,
    SSet.comp_const]
  have h := uncurry_functionSpaceDiagramPoint (pullback.fst p (printedYonedaPresheaf x)) M(x, y)
  simp only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] at h
  rw [h, extendAt_eq, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
    Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem presentation_categorical :
    SSet.categoricalEquivalences (printedYonedaPresheafPresentation A) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map
      ((categoricalEquivalences_op_iff (topologicalCoherentRealizationAdjunction.unit.app A)).2
        (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences))
    (MorphismProperty.of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical classifier comparison is a geometric weak equivalence
on the strict fibre of the original representable at the original vertex. -/
theorem printedYonedaStrictTargetFiberComparison_geometric [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (printedYonedaStrictTargetFiberComparison x y) := by
  let j := printedYonedaPresheafPresentation A
  let X := SSet.uliftFunctor.{u+1,u}.obj A.op
  let N := simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory A))
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : X.Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let : N.Quasicategory := nerve_quasicategory_of_locallyKan _
    (fun a b ↦ (kanComplex_ulift_iff _).2 (rsKan A a.down b.down))
  let : N.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let v₀ : (Δ[0] : SSet.{u+1}) ⟶ X := SSet.const v(x)
  let v₁ : (Δ[0] : SSet.{u+1}) ⟶ N.op := SSet.const (j.app (op ⦋0⦌) v(x))
  let r := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (j.app (op ⦋0⦌) v(y)))
  let P := pullback.snd r j
  let Q := pullback.snd p (printedYonedaPresheaf y)
  let E := printedYonedaPresheafPullbackIso y
  let w := (SSet.const (X := Δ[0]) ((printedYonedaPresheaf y).app (op ⦋0⦌) v(x)))
  let a : pullback (printedYonedaStrictProjection y) v₀ ⟶ pullback r v₁ :=
    simplicialUndercategoryFiberChange (SSet.const (X := Δ[0]) v(y)) (𝟙 _) j
      (by rw [Category.id_comp, SSet.const_comp]) v₀ (SSet.const_comp _ _)
  have ha : simplicialGeometricWeakEquivalences a :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
        j v(y) v(x)).2
        ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp j).1
          (fullyFaithful_of_categorical j (presentation_categorical (A := A))) _ _))
  let sq₁ : IsPullback (pullback.fst P v₀ ≫ pullback.fst r j) (pullback.snd P v₀) r v₁ := by
    have h := (IsPullback.of_hasPullback P v₀).paste_horiz (IsPullback.of_hasPullback r j)
    simpa only [Category.assoc, v₀, v₁, SSet.const_comp] using h
  let sq₂ : IsPullback (pullback.fst Q v₀ ≫ pullback.fst p (printedYonedaPresheaf y))
      (pullback.snd Q v₀) p w := by
    have h := (IsPullback.of_hasPullback Q v₀).paste_horiz
      (IsPullback.of_hasPullback p (printedYonedaPresheaf y))
    simpa only [Category.assoc, v₀, w, SSet.const_comp] using h
  let F := Over.pullback v₀
  let b : pullback r v₁ ≅ printedYonedaValueFiber x y :=
    sq₁.isoPullback.symm ≪≫ ((Over.forget Δ[0]).mapIso (F.mapIso E)) ≪≫ sq₂.isoPullback
  have hb : a ≫ b.hom = printedYonedaStrictTargetFiberComparison x y := by
    apply pullback.hom_ext
    · dsimp only [b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [Category.assoc, Category.assoc, Category.assoc, sq₂.isoPullback_hom_fst]
      change a ≫ sq₁.isoPullback.inv ≫ (F.map E.hom).left ≫
        pullback.fst Q v₀ ≫ pullback.fst p (printedYonedaPresheaf y) = _
      have hE : (F.map E.hom).left ≫ pullback.fst Q v₀ = pullback.fst P v₀ ≫ E.hom.left := by
        exact pullback.lift_fst _ _ _
      rw [reassoc_of% hE]
      let q : printedYonedaStrictSlice y ⟶ pullback r j :=
        pullback.lift (strictPresentationMap y) (printedYonedaStrictProjection y)
          (simplicialUndercategoryChange_projection _ _ _ _)
      let s := pullback.fst (printedYonedaStrictProjection y) v₀
      let b₀ : pullback (printedYonedaStrictProjection y) v₀ ⟶ pullback P v₀ :=
        pullback.lift (s ≫ q) (pullback.snd (printedYonedaStrictProjection y) v₀)
          (by rw [Category.assoc, show q ≫ P = printedYonedaStrictProjection y from pullback.lift_snd _ _ _,
            pullback.condition])
      have he : a ≫ sq₁.isoPullback.inv = b₀ := by
        apply sq₁.hom_ext
        · rw [Category.assoc, sq₁.isoPullback_inv_fst]
          have ha_fst : a ≫ pullback.fst r v₁ = s ≫ strictPresentationMap y :=
            simplicialUndercategoryFiberChange_fst _ _ _ _ _ _
          have hb₀ : b₀ ≫ pullback.fst P v₀ = s ≫ q := pullback.lift_fst _ _ _
          rw [ha_fst, ← Category.assoc b₀, hb₀, Category.assoc]
          exact congrArg (s ≫ ·) (pullback.lift_fst _ _ _).symm
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hb₀ : b₀ ≫ pullback.fst P v₀ = s ≫ q := pullback.lift_fst _ _ _
      rw [← Category.assoc a, he, reassoc_of% hb₀]
      simp only [printedYonedaStrictTargetFiberComparison, pullback.lift_fst,
        printedYonedaStrictToPullback, Category.assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hb]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ ha (MorphismProperty.of_isIso _ _)

private def prismFiberEndpoint {T E S : SSet.{u}} {q : E ⟶ S} {z : S _⦋0⦌}
    (l : T ⊗ Δ[1] ⟶ E) (h : SSet.ι₁ ≫ l ≫ q = SSet.const z) :
    T ⟶ pullback q (SSet.const (X := Δ[0]) z) :=
  pullback.lift (SSet.ι₁ ≫ l) (stdSimplex.isTerminalObj₀.from T)
    (by simpa only [Category.assoc, SSet.comp_const] using h)

private theorem prismFiberEndpoint_homotopic {T E S : SSet.{u}} {q : E ⟶ S}
    (hq : leftFibrations q) {z : S _⦋0⦌} {g : T ⊗ Δ[1] ⟶ S}
    {l m : T ⊗ Δ[1] ⟶ E} (hl : l ≫ q = g) (hm : m ≫ q = g)
    (h₀ : SSet.ι₀ ≫ l = SSet.ι₀ ≫ m) (h₁ : SSet.ι₁ ≫ g = SSet.const z) :
    Nonempty (SSet.Homotopy (prismFiberEndpoint l (by rw [hl, h₁]))
      (prismFiberEndpoint m (by rw [hm, h₁]))) := by
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const z
  let _ := kanComplex_standardPoint.{u}
  let _ : (pullback q t).KanComplex := kanComplex_pullback_of_leftFibrations q hq t
  let k : pullback (SSet.ι₁ ≫ g) q ⟶ pullback q t :=
    pullback.lift (pullback.snd (SSet.ι₁ ≫ g) q) (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [SSet.comp_const, ← pullback.condition]
        exact (congrArg (pullback.fst (SSet.ι₁ ≫ g) q ≫ ·) h₁).trans (SSet.comp_const _ _))
  let H₀ := simplicialHomotopyOfCylinder (fst T Δ[1] ≫ SSet.ι₀ ≫ l)
    (by rw [SSet.ι₀_fst_assoc]) (by rw [SSet.ι₁_fst_assoc, h₀])
  have hH : H₀.h ≫ q = fst T Δ[1] ≫ SSet.ι₀ ≫ g := by
    simp only [H₀, simplicialHomotopyOfCylinder, Category.assoc, hl]
  have H := endpointOfLift_homotopy hq hl hm H₀ hH k
  have hk (n : T ⊗ Δ[1] ⟶ E) (hn : n ≫ q = g) :
      endpointOfLift n hn SSet.ι₁ ≫ k = prismFiberEndpoint n (by rw [hn, h₁]) := by
    apply pullback.hom_ext
    · simp [k, endpointOfLift, prismFiberEndpoint, Category.assoc, t]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [hk] using H

/-- Every other lift of the same evaluated prism starting at the same
literal identity has homotopic terminal evaluation in the actual value
fibre, on each parameter. -/
theorem printedYonedaPrismAtIdentity_homotopic {T : SSet.{u+1}} (f : T ⟶ M(x, y))
    (l : T ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u})
    (hl : l ≫ p = (f ▷ Δ[1]) ≫ printedYonedaPrismAtIdentity x y ≫ p)
    (h₀ : SSet.ι₀ ≫ l = f ≫ SSet.ι₀ ≫ printedYonedaPrismAtIdentity x y)
    (t : T ⟶ printedYonedaValueFiber x y)
    (h₁ : SSet.ι₁ ≫ l = t ≫ pullback.fst _ _) :
    Nonempty (SSet.Homotopy t
      (f ≫ printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y)) := by
  let m := (f ▷ Δ[1]) ≫ printedYonedaPrismAtIdentity x y
  have hm : SSet.ι₁ ≫ m =
      f ≫ printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y ≫
        pullback.fst _ _ := by
    rw [show m = _ from rfl, SSet.ι₁_comp_assoc, printedYonedaPrismAtIdentity_terminal]
  have hn : SSet.ι₀ ≫ l = SSet.ι₀ ≫ m := by rw [show m = _ from rfl, SSet.ι₀_comp_assoc, h₀]
  have h₁' : SSet.ι₁ ≫ m ≫ p =
      SSet.const ((printedYonedaPresheaf y).app (op ⦋0⦌) v(x)) := by
    rw [← Category.assoc, hm, Category.assoc, Category.assoc, Category.assoc,
      pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hl' : l ≫ p = m ≫ p := hl
  have H := prismFiberEndpoint_homotopic leftFibrations_pointedSpacesProjection hl' rfl hn h₁'
  have he : prismFiberEndpoint l (by rw [hl', h₁']) = t := by
    apply pullback.hom_ext
    · rw [prismFiberEndpoint, pullback.lift_fst, h₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have he' : prismFiberEndpoint m h₁' =
      f ≫ printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y := by
    apply pullback.hom_ext
    · rw [prismFiberEndpoint, pullback.lift_fst, hm]
      simp only [Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [he, he'] using H

local notation "a(" k ")" => ULift.up k

set_option backward.isDefEq.respectTransparency false in
/-- For every parameter of the original right mapping space, the chosen
lift above the strict identity projects to the original cylinder followed
by the fixed-source realization–singular Hom label. -/
theorem printedYonedaPrismAtIdentity_originalMap {T : SSet.{u+1}}
    (f : T ⟶ rightMappingSpace (C := SSet.uliftFunctor.{u+1,u}.obj A) a(x) a(y)) :
    ((f ≫ rightMappingSpaceMap (printedYonedaEmbedding A) a(x) a(y)) ▷ Δ[1]) ≫
      printedYonedaPrismAtIdentity x y ≫ p =
    cylinderFamilyPrism (f ≫
      rightMappingSpaceCylinderInclusion (C := SSet.uliftFunctor.{u+1,u}.obj A) a(x) a(y)) ≫
      SSet.uliftFunctor.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel x) := by
  rw [printedYonedaPrismAtIdentity_projection, ← Category.assoc,
    ← cylinderFamilyPrism_precomp]
  have h := cylinderFamilyPrism_rightMappingMapTo f (printedYonedaEmbedding A)
    (rfl : (printedYonedaEmbedding A).app (op ⦋0⦌) a(x) = printedYonedaVertex x)
    (rfl : (printedYonedaEmbedding A).app (op ⦋0⦌) a(y) = printedYonedaVertex y)
  simp only [eqToHom_refl, Category.id_comp] at h
  rw [Category.assoc f, h, Category.assoc, printedYonedaEmbedding_evaluation]

/-- If the evaluated original mapping family agrees in the geometric
localization with a comparison through the original strict target fibre,
then the chosen presheaf-to-sections map is a geometric weak equivalence. -/
theorem printedYonedaRightMappingToSections_geometric_of_identity_comparison [A.Quasicategory]
    (c : rightMappingSpace (C := SSet.uliftFunctor.{u+1,u}.obj A) a(x) a(y) ⟶ pullback (printedYonedaStrictProjection y) (SSet.const (X := Δ[0]) v(x)))
    (hc : simplicialGeometricWeakEquivalences c)
    (h : toKanHomotopyCategory.map
          (rightMappingSpaceMap (printedYonedaEmbedding A) a(x) a(y) ≫
            printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) =
        toKanHomotopyCategory.map (c ≫ printedYonedaStrictTargetFiberComparison x y)) :
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x y) := by
  have he := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_printedYonedaSectionIdentityEvaluation x y))
  have hg : simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap (printedYonedaEmbedding A) a(x) a(y) ≫
        printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) := by
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    rw [h]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hc
        (printedYonedaStrictTargetFiberComparison_geometric x y))
  apply simplicialGeometricWeakEquivalences.of_postcomp _ _ he
  exact simplicialGeometricWeakEquivalences.of_precomp _ _
    (printedYonedaRightMappingSpaceMap_geometric A a(x) a(y)) hg

private abbrev strictCover {A : SSet.{u}} (y : A _⦋0⦌) :
    Over.mk (printedYonedaStrictProjection y) ⟶
      Over.mk (pullback.snd p (printedYonedaPresheaf y)) :=
  Over.homMk (printedYonedaStrictToPullback y) (printedYonedaStrictToPullback_projection y)

/-- Apply the actual target classifier comparison to maps of the original
strict representables over the original index. -/
def printedYonedaStrictSectionsToClassifier :
    sectionSpace (printedYonedaStrictProjection y) (printedYonedaStrictProjection x) ⟶
      sectionSpace p d(x, y) :=
  sectionSpacePostcompose (printedYonedaStrictProjection y)
      (pullback.snd p (printedYonedaPresheaf y)) (printedYonedaStrictToPullback y)
      (printedYonedaStrictToPullback_projection y) (printedYonedaStrictProjection x) ≫
    (asIso (sectionSpaceBaseChange p (printedYonedaPresheaf y)
      (printedYonedaStrictProjection x) d(x, y) rfl)).inv

/-- On each simplicial test, postcomposition uses the actual strict
representable map, followed by the classifier projection. -/
theorem printedYonedaStrictSectionsToClassifier_family {T : SSet.{u+1}}
    (f : T ⟶ sectionSpace (printedYonedaStrictProjection y) (printedYonedaStrictProjection x)) :
    (sectionSpaceHomEquiv p d(x, y) T (f ≫ printedYonedaStrictSectionsToClassifier x y)).val =
      (sectionSpaceHomEquiv (printedYonedaStrictProjection y) (printedYonedaStrictProjection x) T f).val ≫
        printedYonedaStrictToPullback y ≫ pullback.fst p (printedYonedaPresheaf y) := by
  let e := sectionSpaceBaseChange p (printedYonedaPresheaf y)
    (printedYonedaStrictProjection x) d(x, y) rfl
  have he : (asIso e).inv =
      sectionSpaceBaseChangeInv p (printedYonedaPresheaf y)
        (printedYonedaStrictProjection x) d(x, y) rfl := by
    apply (cancel_epi e).1
    refine (IsIso.hom_inv_id e).trans ?_
    symm
    apply sectionSpace_hom_ext
    rw [sectionSpaceBaseChangeInv_val, sectionSpaceBaseChange_unit, pullback.lift_fst]
  rw [printedYonedaStrictSectionsToClassifier, show (asIso e).inv = _ from he,
    ← Category.assoc f, sectionSpaceBaseChangeInv_val, sectionSpaceHomEquiv_comp_postcompose,
    Category.assoc]

/-- The strict representable section map is a geometric weak equivalence,
by the strict target fibre comparisons over the original index. -/
theorem printedYonedaStrictSectionsToClassifier_geometric [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (printedYonedaStrictSectionsToClassifier x y) := by
  let X := (SSet.uliftFunctor.{u+1,u}).obj A.op
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : X.Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let P := Over.mk (printedYonedaStrictProjection y)
  let Q := Over.mk (pullback.snd p (printedYonedaPresheaf y))
  have hp : leftFibrations P.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hf (v : (Δ[0] : SSet.{u+1}) ⟶ X) :
      HasSimplicialHomotopyInverse (vertexFiberMap P.hom Q.hom (strictCover y).left (strictCover y).w v) := by
    let z : A _⦋0⦌ := SSet.opObjEquiv (SSet.yonedaEquiv v).down
    have hv : v = SSet.const v(z) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hv]
    let t : (Δ[0] : SSet.{u+1}) ⟶ X := SSet.const v(z)
    let k := vertexFiberMap P.hom Q.hom (strictCover y).left (strictCover y).w t
    let w : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} :=
      SSet.const ((printedYonedaPresheaf y).app (op ⦋0⦌) v(z))
    let H : IsPullback (pullback.fst Q.hom t ≫ pullback.fst p (printedYonedaPresheaf y))
        (pullback.snd Q.hom t) p w := by
      have h := (IsPullback.of_hasPullback Q.hom t).paste_horiz
        (IsPullback.of_hasPullback p (printedYonedaPresheaf y))
      simpa only [Q, Over.mk_hom, t, w, SSet.const_comp] using h
    have h : k ≫ H.isoPullback.hom = printedYonedaStrictTargetFiberComparison z y := by
      apply pullback.hom_ext
      · simp only [Category.assoc, H.isoPullback_hom_fst, printedYonedaStrictTargetFiberComparison,
          vertexFiberMap, k, strictCover, Over.homMk_left, pullback.lift_fst_assoc]
        exact (pullback.lift_fst _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hk : simplicialGeometricWeakEquivalences k := by
      rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso k H.isoPullback.hom, h]
      exact printedYonedaStrictTargetFiberComparison_geometric z y
    let _ := kanComplex_standardPoint.{u+1}
    let _ : (pullback P.hom t).KanComplex := kanComplex_pullback_of_leftFibrations P.hom hp t
    let _ : (pullback Q.hom t).KanComplex := kanComplex_pullback_of_leftFibrations Q.hom hq t
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan k).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map k).1 hk)
  obtain ⟨_, _, h⟩ :=
    sectionEquivalence_of_leftFibrationVertexFibres (strictCover y) hp hq hf
      (Over.mk (printedYonedaStrictProjection x))
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse h) (MorphismProperty.of_isIso _ _)

/-- Evaluate a map of the original strict representables at the literal
identity in the source slice. -/
def printedYonedaStrictSectionEvaluation :
    sectionSpace (printedYonedaStrictProjection y) (printedYonedaStrictProjection x) ⟶
      pullback (printedYonedaStrictProjection y) (SSet.const (X := Δ[0]) v(x)) :=
  pointSectionEvaluation (printedYonedaStrictProjection y) (printedYonedaStrictProjection x) i(x) ≫
    eqToHom (congrArg (fun v : (Δ[0] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.obj A.op) ↦
      pullback (printedYonedaStrictProjection y) v) (printedYonedaStrictIdentity_projection x))

/-- The identity evaluations commute with the actual target classifier
comparison, before any passage to homotopy. -/
theorem printedYonedaStrictSectionEvaluation_comparison :
    printedYonedaStrictSectionsToClassifier x y ≫ printedYonedaSectionIdentityEvaluation x y =
      printedYonedaStrictSectionEvaluation x y ≫ printedYonedaStrictTargetFiberComparison x y := by
  apply pullback.hom_ext
  · rw [Category.assoc, printedYonedaSectionIdentityEvaluation, Category.assoc,
      pullback_fst_after_point_cast p (printedYonedaStrictIdentity_target x y),
      pointSectionEvaluation_fst_eq_family]
    have h := printedYonedaStrictSectionsToClassifier_family x y (𝟙 _)
    simp only [Category.id_comp] at h
    rw [h]
    have ht : printedYonedaStrictTargetFiberComparison x y ≫ pullback.fst _ _ =
        pullback.fst (printedYonedaStrictProjection y) (SSet.const (X := Δ[0]) v(x)) ≫
          printedYonedaStrictToPullback y ≫ pullback.fst p (printedYonedaPresheaf y) :=
      pullback.lift_fst _ _ _
    rw [Category.assoc (printedYonedaStrictSectionEvaluation x y), ht, printedYonedaStrictSectionEvaluation]
    simp only [Category.assoc]
    rw [reassoc_of% (pullback_fst_after_point_cast (printedYonedaStrictProjection y)
      (printedYonedaStrictIdentity_projection x))]
    have H := pointSectionEvaluation_fst_eq_family (printedYonedaStrictProjection y)
      (printedYonedaStrictProjection x) i(x) (𝟙 _)
    simp only [Category.id_comp] at H
    rw [reassoc_of% H]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Evaluation in the strict target representable is a trivial Kan
fibration at the literal source identity. -/
theorem rlp_monomorphisms_printedYonedaStrictSectionEvaluation [A.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u+1}).rlp (printedYonedaStrictSectionEvaluation x y) := by
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : ((SSet.uliftFunctor.{u+1,u}).obj A.op).Quasicategory :=
    (quasicategory_ulift_iff A.op).2 inferInstance
  have hp : leftFibrations (printedYonedaStrictProjection y) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  exact (MorphismProperty.monomorphisms SSet.{u+1}).rlp.comp_mem _ _
    (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _ hp _ _
      (printedYonedaStrictIdentity_leftAnodyne x)) (MorphismProperty.rlp_of_isIso _ _)

end

end HigherToposTheory
