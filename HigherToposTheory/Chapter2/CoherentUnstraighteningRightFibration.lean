module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
public import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import Mathlib.CategoryTheory.Adjunction.Limits
import LeanFormalizations.Quasicategories.OvercategoryRelativeFiber

/-!
# Pointwise Kan unstraightening is a right fibration

Use the map of one-apex correspondences to the terminal diagram, together
with relative lifting for coherent nerve slices. The source is the actual
unstraightening right adjoint of
[HTT §2.2.1, printed p. 73](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=91).
The strict fiber and its canonical homotopy equivalence use the same
right adjoint and the original diagram value as in Remark 2.2.2.11.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence (asSCat inclusion apex old)

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

namespace SimplicialPresheafDiagram

variable {B : SmallSimplicialCategory.{u}}

private abbrev unitSSet := 𝟙_ SSet.{u}

private def unitIsTerminal : IsTerminal (unitSSet.{u}) := CartesianMonoidalCategory.isTerminalTensorUnit

private def unitHomIsTerminal : IsTerminal ((ihom unitSSet.{u}).obj unitSSet.{u}) :=
  IsTerminal.isTerminalObj (ihom unitSSet.{u}) _ unitIsTerminal

/-- The enriched diagram constant at the terminal simplicial set. -/
def terminalDiagram (B : SmallSimplicialCategory.{u}) : SimplicialPresheafDiagram B :=
  ⟨{ obj := fun _ ↦ unitSSet.{u}
     map := fun _ _ ↦ unitHomIsTerminal.from _
     map_id := fun _ ↦ unitHomIsTerminal.hom_ext _ _
     map_comp := fun _ _ _ ↦ unitHomIsTerminal.hom_ext _ _ }⟩

/-- The degreewise terminal map is an enriched transformation of diagrams. -/
def toTerminalDiagram (F : SimplicialPresheafDiagram B) : F ⟶ terminalDiagram B :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ unitIsTerminal.from (F.presheaf.value x))
    (fun _ _ ↦ unitIsTerminal.hom_ext _ _)

/-- The actual category of enriched diagrams has the indicated terminal object. -/
def terminalDiagramIsTerminal (B : SmallSimplicialCategory.{u}) : IsTerminal (terminalDiagram B) :=
  IsTerminal.ofUniqueHom toTerminalDiagram fun _ _ ↦ hom_ext fun _ ↦ unitIsTerminal.hom_ext _ _

end SimplicialPresheafDiagram

variable {B : SmallSimplicialCategory.{u}} {S : SSet.{u}} (φ : coherentRealization.obj S ⟶ B)
  (F : SimplicialPresheafDiagram B)

private abbrev terminalDiagram := SimplicialPresheafDiagram.terminalDiagram B

/-- The map of the actual one-apex correspondence into the terminal diagram correspondence. -/
abbrev toTerminalCorrespondence : asSCat F.presheaf ⟶
    asSCat (SimplicialPresheafDiagram.terminalDiagram B).presheaf :=
  SimplicialPresheaf.Correspondence.map (SimplicialPresheafDiagram.toTerminalDiagram F)

/-- The map of correspondences into the terminal diagram is a Kan fibration on every Hom
when the original values of the diagram are Kan. -/
theorem toTerminalCorrespondence_homFibration [∀ b : B, (F.presheaf.value b).KanComplex]
    (x y : asSCat F.presheaf) : Fibration ((toTerminalCorrespondence F).map x y) := by
  cases x <;> cases y
  case some.none b =>
    exact (isFibrant_iff_of_isTerminal _ SimplicialPresheafDiagram.unitIsTerminal).1
      (inferInstance : (F.presheaf.value b).KanComplex)
  all_goals
    change Fibration (𝟙 _)
    infer_instance

private abbrev toTerminalNerve := simplicialNerveFunctor.map (toTerminalCorrespondence F)

/-- The actual coherent nerve map of the terminal-diagram correspondence is an inner fibration. -/
theorem toTerminalCorrespondence_nerveInnerFibration [∀ b : B, (F.presheaf.value b).KanComplex] :
    SSet.InnerFibration (simplicialNerveFunctor.map (toTerminalCorrespondence F)) :=
  simplicialNerveMap_innerFibration (toTerminalCorrespondence F) (toTerminalCorrespondence_homFibration F)


open LeanFormalizations.Quasicategories (leftJoinExtensionsProjection leftJoinExtensionsPostcomp
  leftJoinExtensionsRelativeProjection leftJoinExtensionsRelativeProjection_fst
  leftJoinExtensionsRelativeProjection_snd leftJoinExtensionsPostcomp_projection rightFibrations
  rightFibrations_leftJoinExtensionsRelativeProjection)

private abbrev fiberPoint (F : SimplicialPresheafDiagram B) :=
  coherentUnstraighteningNervePoint (D := asSCat F.presheaf) (apex F.presheaf)

private abbrev nerveLabel (F : SimplicialPresheafDiagram B) :=
  (coherentRealizationAdjunction.homEquiv S _)
    (φ ≫ inclusion F.presheaf)

set_option backward.isDefEq.respectTransparency false in
private theorem toTerminalNerve_label :
    nerveLabel φ F ≫ toTerminalNerve F = nerveLabel φ terminalDiagram := by
  dsimp only [nerveLabel, toTerminalNerve]
  rw [← coherentRealizationAdjunction.homEquiv_naturality_right, Category.assoc,
    SimplicialPresheaf.Correspondence.inclusion_map]

set_option backward.isDefEq.respectTransparency false in
private theorem toTerminalNerve_point :
    fiberPoint F ≫ toTerminalNerve F = fiberPoint (SimplicialPresheafDiagram.terminalDiagram B) := by
  change SSet.const ((coherentNerveVertexEquiv (asSCat F.presheaf)).symm (apex F.presheaf)) ≫
      toTerminalNerve F = SSet.const _
  rw [SSet.const_comp]
  congr 1
  apply (coherentNerveVertexEquiv _).injective
  let e := coherentNerveVertexEquiv (asSCat F.presheaf)
  let E := coherentNerveVertexEquiv (asSCat (SimplicialPresheafDiagram.terminalDiagram B).presheaf)
  exact (coherentNerveVertexEquiv_naturality (toTerminalCorrespondence F) (e.symm (apex F.presheaf))).trans
    ((congrArg (toTerminalCorrespondence F).obj (e.apply_symm_apply _)).trans
      ((SimplicialPresheaf.Correspondence.map_apex _).trans (E.apply_symm_apply _).symm))

private abbrev terminalUnstraightening :=
  (coherentUnstraighteningFunctor φ).obj (SimplicialPresheafDiagram.terminalDiagram B)

/-- The actual unstraightening of the terminal diagram is terminal in the original slice. -/
def terminalUnstraighteningIsTerminal :
    IsTerminal ((coherentUnstraighteningFunctor φ).obj (SimplicialPresheafDiagram.terminalDiagram B)) :=
  letI := (coherentStraighteningAdjunction φ).rightAdjoint_preservesLimits
  IsTerminal.isTerminalObj (coherentUnstraighteningFunctor φ) _ (SimplicialPresheafDiagram.terminalDiagramIsTerminal B)

private abbrev sharedUnstraightening (F : SimplicialPresheafDiagram B) : Over S :=
  Over.mk (pullback.snd (leftJoinExtensionsProjection (fiberPoint F)) (nerveLabel φ F))

set_option backward.isDefEq.respectTransparency false in
private def unstraighteningIsoShared (F : SimplicialPresheafDiagram B) :
    (coherentUnstraighteningFunctor φ).obj F ≅ sharedUnstraightening φ F :=
  Over.isoMk (simplicialOvercategoryPullbackIsoShared (fiberPoint F) (nerveLabel φ F))
    (simplicialOvercategoryPullbackIsoShared_hom_snd _ _)

private abbrev sharedTerminalObject :=
  sharedUnstraightening φ (SimplicialPresheafDiagram.terminalDiagram B)

private def sharedTerminalIsTerminal : IsTerminal (sharedTerminalObject φ) :=
  (terminalUnstraighteningIsTerminal φ).ofIso (unstraighteningIsoShared φ terminalDiagram)

private abbrev terminalImagePoint := fiberPoint F ≫ toTerminalNerve F
private abbrev terminalImageLabel := nerveLabel φ F ≫ toTerminalNerve F
private abbrev relativeTerminalObject : Over S :=
  Over.mk (pullback.snd (leftJoinExtensionsProjection (terminalImagePoint F)) (terminalImageLabel φ F))

private def sharedSliceIsoOfEq {K T X : SSet.{u}} {p p' : K ⟶ X} {q q' : T ⟶ X}
    (hp : p = p') (hq : q = q') :
    Over.mk (pullback.snd (leftJoinExtensionsProjection p) q) ≅
      Over.mk (pullback.snd (leftJoinExtensionsProjection p') q') := by
  subst p' q'
  exact Iso.refl _

private def relativeTerminalIsTerminal : IsTerminal (relativeTerminalObject φ F) :=
  (sharedTerminalIsTerminal φ).ofIso
    (sharedSliceIsoOfEq (toTerminalNerve_point F) (toTerminalNerve_label φ F)).symm

private abbrev terminalSection : S ⟶ (relativeTerminalObject φ F).left :=
  ((relativeTerminalIsTerminal φ F).from (Over.mk (𝟙 S))).left

private theorem terminalSection_hom :
    terminalSection φ F ≫ (relativeTerminalObject φ F).hom = 𝟙 S :=
  Over.w ((relativeTerminalIsTerminal φ F).from (Over.mk (𝟙 S)))

private abbrev terminalSliceSection :=
  terminalSection φ F ≫ pullback.fst (leftJoinExtensionsProjection (terminalImagePoint F))
    (terminalImageLabel φ F)

private theorem terminalSliceSection_projection :
    terminalSliceSection φ F ≫ leftJoinExtensionsProjection (terminalImagePoint F) = terminalImageLabel φ F := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact (congrArg (· ≫ terminalImageLabel φ F) (terminalSection_hom φ F)).trans (Category.id_comp _)

private abbrev relativeNerveTarget :=
  pullback (toTerminalNerve F) (leftJoinExtensionsProjection (terminalImagePoint F))

private abbrev relativeProjection :=
  leftJoinExtensionsRelativeProjection (fiberPoint F) (toTerminalNerve F)

private def baseToRelativeNerveTarget : S ⟶ relativeNerveTarget F :=
  pullback.lift (nerveLabel φ F) (terminalSliceSection φ F) (terminalSliceSection_projection φ F).symm

private abbrev sharedFiberProjection : (sharedUnstraightening φ F).left ⟶ S :=
  (sharedUnstraightening φ F).hom

set_option backward.isDefEq.respectTransparency false in
private theorem terminalPostcomp_eq :
    pullback.fst (leftJoinExtensionsProjection (fiberPoint F)) (nerveLabel φ F) ≫
        leftJoinExtensionsPostcomp (fiberPoint F) (toTerminalNerve F) =
      sharedFiberProjection φ F ≫ terminalSliceSection φ F := by
  let h := pullback.fst (leftJoinExtensionsProjection (fiberPoint F)) (nerveLabel φ F)
  let u := sharedFiberProjection φ F
  let k := leftJoinExtensionsPostcomp (fiberPoint F) (toTerminalNerve F)
  have w : (h ≫ k) ≫ leftJoinExtensionsProjection (terminalImagePoint F) =
      u ≫ terminalImageLabel φ F := by
    rw [Category.assoc, leftJoinExtensionsPostcomp_projection, ← Category.assoc]
    exact congrArg (· ≫ toTerminalNerve F)
      (pullback.condition (f := leftJoinExtensionsProjection (fiberPoint F)) (g := nerveLabel φ F))
  let g : sharedUnstraightening φ F ⟶ relativeTerminalObject φ F := Over.homMk
    (pullback.lift (h ≫ k) u w) (pullback.lift_snd _ _ _)
  let j : sharedUnstraightening φ F ⟶ relativeTerminalObject φ F := Over.homMk
    (u ≫ terminalSection φ F) (by rw [Category.assoc, terminalSection_hom, Category.comp_id])
  have eq : g = j := (relativeTerminalIsTerminal φ F).hom_ext _ _
  have e := congrArg (fun k : sharedUnstraightening φ F ⟶ relativeTerminalObject φ F ↦
    k.left ≫ pullback.fst (leftJoinExtensionsProjection (terminalImagePoint F)) (terminalImageLabel φ F)) eq
  change pullback.lift (h ≫ k) u w ≫ _ = (u ≫ terminalSection φ F) ≫ _ at e
  rw [pullback.lift_fst, Category.assoc] at e
  exact e

private theorem rightFibrations_pullback_of_factor {A X T P : SSet.{u}} {f : A ⟶ X} {g : T ⟶ X}
    (r : A ⟶ P) (s : T ⟶ P) (k : P ⟶ X) (hr : r ≫ k = f) (hs : s ≫ k = g)
    (hw : pullback.fst f g ≫ r = pullback.snd f g ≫ s) (hR : rightFibrations r) :
    rightFibrations (pullback.snd f g) := by
  let w : CommSq (pullback.fst f g) (pullback.snd f g) r s := ⟨hw⟩
  apply rightFibrations.of_isPullback (IsPullback.of_isLimit' w ?_) hR
  apply PullbackCone.isLimitAux'
  intro c
  have hc : c.fst ≫ f = c.snd ≫ g := by
    rw [← hr, ← hs, ← Category.assoc, ← Category.assoc, c.condition]
  refine ⟨pullback.lift c.fst c.snd hc, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  intro m hm hm'
  exact pullback.hom_ext (f := f) (g := g)
    (hm.trans (pullback.lift_fst _ _ _).symm) (hm'.trans (pullback.lift_snd _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem sharedUnstraightening_rightFibrations [∀ b : B, (F.presheaf.value b).KanComplex] :
    rightFibrations (sharedFiberProjection φ F) := by
  let := toTerminalCorrespondence_nerveInnerFibration F
  let k := pullback.fst (toTerminalNerve F) (leftJoinExtensionsProjection (terminalImagePoint F))
  have hr : relativeProjection F ≫ k = leftJoinExtensionsProjection (fiberPoint F) :=
    leftJoinExtensionsRelativeProjection_fst _ _
  have hs : baseToRelativeNerveTarget φ F ≫ k = nerveLabel φ F := pullback.lift_fst _ _ _
  apply rightFibrations_pullback_of_factor (relativeProjection F) (baseToRelativeNerveTarget φ F) k hr hs _
    (rightFibrations_leftJoinExtensionsRelativeProjection _ _)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hr, hs, pullback.condition]
  · rw [Category.assoc, Category.assoc, leftJoinExtensionsRelativeProjection_snd, baseToRelativeNerveTarget,
      pullback.lift_snd]
    exact terminalPostcomp_eq φ F

/-- The projection of the actual coherent unstraightening is a right fibration
when each original diagram value is Kan. -/
theorem coherentUnstraighteningFunctor_isRightFibration [∀ b : B, (F.presheaf.value b).KanComplex] :
    IsRightFibration ((coherentUnstraighteningFunctor φ).obj F).hom := by
  apply (isRightFibration_iff_rightFibrations _).2
  let e : Arrow.mk ((coherentUnstraighteningFunctor φ).obj F).hom ≅ Arrow.mk (sharedFiberProjection φ F) :=
    Arrow.isoMk (simplicialOvercategoryPullbackIsoShared (fiberPoint F) (nerveLabel φ F)) (Iso.refl S) (by
      exact (simplicialOvercategoryPullbackIsoShared_hom_snd (fiberPoint F) (nerveLabel φ F)).trans
        (Category.comp_id ((coherentUnstraighteningFunctor φ).obj F).hom).symm)
  exact (rightFibrations.arrow_mk_iso_iff e).2 (sharedUnstraightening_rightFibrations φ F)

/-- In the printed orientation of HTT §2.2.1, the projection of the actual
unstraightening of a pointwise Kan covariant diagram is a right fibration. -/
theorem coherentUnstraighteningFromOpposite_isRightFibration
    {C : SmallSimplicialCategory.{u}}
    (ψ : EnrichedFunctor SSet.{u} (coherentRealization.obj S)ᵒᵖ C)
    (J : EnrichedFunctor SSet.{u} C SSet.{u}) [∀ c : C, (J.obj c).KanComplex] :
    IsRightFibration (coherentUnstraighteningFromOpposite ψ J).hom := by
  let h (c : EnrichedCat.of SSet.{u} Cᵒᵖ) :
      ((SimplicialPresheafDiagram.ofCovariant J).presheaf.value c).KanComplex :=
    (inferInstance : (J.obj c.unop).KanComplex)
  exact coherentUnstraighteningFunctor_isRightFibration
    (coherentBaseFromOpposite ψ) (SimplicialPresheafDiagram.ofCovariant J)

end
end HigherToposTheory
