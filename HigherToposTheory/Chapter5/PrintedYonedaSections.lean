module

public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Transport from presheaf mapping families to sections

The right mapping space in the actual functor quasicategory parameterizes
cylinders between the presheaves. Pulling each cylinder back to the total
space classified by the source presheaf gives a family of diagrams with a
specified initial lift. A lift of this entire family gives a section of the
target fibration over the source, with the parameter unchanged.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Transport

variable {B E C : SSet.{u}} (p : E ⟶ C) (F G : B ⟶ C)

local notation "Fv" => SSet.functionSpaceVertexEquiv B C F
local notation "Gv" => SSet.functionSpaceVertexEquiv B C G

/-- The right mapping probes between the actual diagram vertices. -/
abbrev diagramRightMappingSpace := rightMappingSpace Fv Gv

/-- The source projection on the indexing shape. -/
abbrev diagramSourceProjection := pullback.snd p F

private abbrev diagramSourceObject := pullback p F

private abbrev overSource : (ihom B).obj C ⟶ (ihom (diagramSourceObject p F)).obj C :=
  (pre (diagramSourceProjection p F)).app C

private def sourcePrism :
    (diagramRightMappingSpace F G) ⊗ Δ[1] ⟶ (ihom (diagramSourceObject p F)).obj C :=
  cylinderFamilyPrism (rightMappingSpaceCylinderInclusion Fv Gv) ≫ overSource p F

private abbrev initialLift :
    diagramRightMappingSpace F G ⟶ (ihom (diagramSourceObject p F)).obj E :=
  SSet.const (SSet.functionSpaceVertexEquiv _ _ (pullback.fst p F))

private theorem sourcePrism_initial :
    SSet.ι₀ ≫ sourcePrism p F G = initialLift p F G ≫ (ihom _).map p := by
  rw [sourcePrism, ← Category.assoc, cylinderFamilyPrism_zero, SSet.const_comp,
    overSource, SSet.functionSpaceVertexEquiv_pre, SSet.const_comp, SSet.functionSpaceVertexEquiv_post,
    pullback.condition]

private theorem sourcePrism_terminal :
    SSet.ι₁ ≫ sourcePrism p F G =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (diagramSourceProjection p F ≫ G)) := by
  rw [sourcePrism, ← Category.assoc, cylinderFamilyPrism_one, SSet.const_comp, overSource,
    SSet.functionSpaceVertexEquiv_pre]

private theorem exists_lift_sourcePrism (hp : leftFibrations p) :
    ∃ l : diagramRightMappingSpace F G ⊗ Δ[1] ⟶ (ihom (diagramSourceObject p F)).obj E,
      SSet.ι₀ ≫ l = initialLift p F G ∧ l ≫ (ihom _).map p = sourcePrism p F G := by
  let h := leftAnodyneExtensions_initialCylinderEndpoint (diagramRightMappingSpace F G) _
    (leftFibrations_ihom_map (diagramSourceObject p F) hp)
  let sq : CommSq (initialLift p F G) SSet.ι₀ ((ihom _).map p) (sourcePrism p F G) :=
    ⟨(sourcePrism_initial p F G).symm⟩
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

/-- The specified initial lift extends over the entire right mapping
parameter, so its restrictions can be used over any simplicial parameter. -/
def diagramRightMappingPrismLift (hp : leftFibrations p) :
    diagramRightMappingSpace F G ⊗ Δ[1] ⟶ (ihom (pullback p F)).obj E :=
  (exists_lift_sourcePrism p F G hp).choose

/-- The chosen universal lift starts at the given projection to the
source value, including on every parameter simplex. -/
theorem diagramRightMappingPrismLift_initial (hp : leftFibrations p) :
    SSet.ι₀ ≫ diagramRightMappingPrismLift p F G hp =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (pullback.fst p F)) :=
  (exists_lift_sourcePrism p F G hp).choose_spec.1

private theorem diagramRightMappingPrismLift_projection (hp : leftFibrations p) :
    diagramRightMappingPrismLift p F G hp ≫ (ihom _).map p = sourcePrism p F G :=
  (exists_lift_sourcePrism p F G hp).choose_spec.2

private def terminalLift (hp : leftFibrations p) :
    (diagramSourceObject p F) ⊗ (diagramRightMappingSpace F G) ⟶ E :=
  uncurry (SSet.ι₁ ≫ diagramRightMappingPrismLift p F G hp)

private theorem terminalLift_projection (hp : leftFibrations p) :
    terminalLift p F G hp ≫ p = fst _ _ ≫ diagramSourceProjection p F ≫ G := by
  rw [terminalLift, ← uncurry_natural_right, Category.assoc, diagramRightMappingPrismLift_projection,
    sourcePrism_terminal]
  simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
    (uncurry_functionSpaceDiagramPoint (diagramSourceProjection p F ≫ G) (diagramRightMappingSpace F G))

/-- Transport a mapping family to a section of the target over the total
space of the source. The section space is written using its equivalent
description as lifts of the composite diagram into the base. -/
def diagramRightMappingToSections (hp : leftFibrations p) :
    diagramRightMappingSpace F G ⟶ sectionSpace p (diagramSourceProjection p F ≫ G) :=
  (sectionSpaceHomEquiv p (diagramSourceProjection p F ≫ G) _).symm
    ⟨terminalLift p F G hp, terminalLift_projection p F G hp⟩

/-- The section attached to any parameter is the terminal endpoint of the
same lift, restricted along that parameter. -/
theorem diagramRightMappingToSections_family (hp : leftFibrations p) {T : SSet.{u}}
    (f : T ⟶ diagramRightMappingSpace F G) :
    (sectionSpaceHomEquiv p (diagramSourceProjection p F ≫ G) T
      (f ≫ diagramRightMappingToSections p F G hp)).val =
      (pullback p F ◁ f) ≫ uncurry (SSet.ι₁ ≫ diagramRightMappingPrismLift p F G hp) := by
  rw [sectionSpaceHomEquiv_comp_parameter, diagramRightMappingToSections, Equiv.apply_symm_apply]
  rfl

/-- Evaluation of the actual section family at a specified point of the
source total space is restriction of the terminal lift to that point. -/
theorem diagramRightMappingToSections_atPoint (hp : leftFibrations p) {T : SSet.{u}}
    (f : T ⟶ diagramRightMappingSpace F G) (v : (Δ[0] : SSet.{u}) ⟶ pullback p F) :
    f ≫ diagramRightMappingToSections p F G hp ≫
        pointSectionEvaluation p (diagramSourceProjection p F ≫ G) v ≫
        pullback.fst p (v ≫ diagramSourceProjection p F ≫ G) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
        v ▷ T ≫ (pullback p F ◁ f) ≫ uncurry (SSet.ι₁ ≫ diagramRightMappingPrismLift p F G hp) := by
  rw [← Category.assoc f, pointSectionEvaluation_fst_eq_family, diagramRightMappingToSections_family]

end Transport

/-- The induced transport map from the actual presheaf right mapping
space to sections of the target presheaf over the strict representable at
the source. This uses the original indexing shape and its strict slice. -/
def printedYonedaRightMappingToSections {A : SSet.{u}} (x y : A _⦋0⦌) :
    rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y) ⟶
      sectionSpace pointedSpacesProjection (printedYonedaStrictProjection x ≫ printedYonedaPresheaf y) :=
  eqToHom (by rw [printedYonedaPresheaf_asVertex x, printedYonedaPresheaf_asVertex y]) ≫
    diagramRightMappingToSections pointedSpacesProjection
      (printedYonedaPresheaf x) (printedYonedaPresheaf y) leftFibrations_pointedSpacesProjection ≫
    sectionSpaceRestriction (printedYonedaStrictToPullback x) pointedSpacesProjection
      (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫ printedYonedaPresheaf y) ≫
    eqToHom (by rw [← Category.assoc, printedYonedaStrictToPullback_projection])

private def printedYonedaDiagramMappingCast {A : SSet.{u}} (x y : A _⦋0⦌) :
    rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y) ⟶
      diagramRightMappingSpace (printedYonedaPresheaf x) (printedYonedaPresheaf y) :=
  eqToHom (by rw [printedYonedaPresheaf_asVertex x, printedYonedaPresheaf_asVertex y])

/-- The lift of the transformation prism on the actual Book right mapping
space, pulled back to the total space of the literal source presheaf. -/
def printedYonedaRightMappingPrismLift {A : SSet.{u}} (x y : A _⦋0⦌) :
    rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y) ⊗ Δ[1] ⟶
      (ihom (pullback pointedSpacesProjection (printedYonedaPresheaf x))).obj
        (simplicialUndercategory onePointSpaceVertex.{u}) :=
  (printedYonedaDiagramMappingCast x y ▷ Δ[1]) ≫
    diagramRightMappingPrismLift pointedSpacesProjection
      (printedYonedaPresheaf x) (printedYonedaPresheaf y) leftFibrations_pointedSpacesProjection

private theorem sectionFamily_cast {B E C T : SSet.{u}} (p : E ⟶ C) {s t : B ⟶ C} (h : s = t)
    (f : T ⟶ sectionSpace p s) :
    (sectionSpaceHomEquiv p t T (f ≫ eqToHom (congrArg (sectionSpace p) h))).val =
      (sectionSpaceHomEquiv p s T f).val := by
  subst t
  simp

set_option backward.isDefEq.respectTransparency false in
/-- On any right mapping parameter, the associated section is the
terminal lift restricted to the original strict source slice. -/
theorem printedYonedaRightMappingToSections_family {A : SSet.{u}} (x y : A _⦋0⦌)
    {T : SSet.{u + 1}} (f : T ⟶ rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y)) :
    (sectionSpaceHomEquiv pointedSpacesProjection
      (printedYonedaStrictProjection x ≫ printedYonedaPresheaf y) T
      (f ≫ printedYonedaRightMappingToSections x y)).val =
      (printedYonedaStrictToPullback x ▷ T) ≫
        uncurry (SSet.ι₁ ≫ (f ▷ Δ[1]) ≫ printedYonedaRightMappingPrismLift x y) := by
  let p := pointedSpacesProjection.{u}
  let F := printedYonedaPresheaf x
  let G := printedYonedaPresheaf y
  let s := printedYonedaStrictToPullback x
  let v := diagramSourceProjection p F ≫ G
  let w := printedYonedaStrictProjection x ≫ G
  let d := diagramRightMappingToSections p F G leftFibrations_pointedSpacesProjection
  let c := printedYonedaDiagramMappingCast x y
  have h : s ≫ v = w := by
    change printedYonedaStrictToPullback x ≫ pullback.snd p F ≫ G = w
    rw [← Category.assoc, printedYonedaStrictToPullback_projection]
  have hEq : f ≫ printedYonedaRightMappingToSections x y =
      (((f ≫ c) ≫ d) ≫ sectionSpaceRestriction s p v) ≫ eqToHom (congrArg (sectionSpace p) h) := by
    simp only [printedYonedaRightMappingToSections, c, printedYonedaDiagramMappingCast,
      d, p, F, G, s, v, w, Category.assoc]
  rw [hEq, sectionFamily_cast p h, sectionSpaceHomEquiv_comp_restriction,
    diagramRightMappingToSections_family, printedYonedaRightMappingPrismLift]
  congr 1

/-- On an arbitrary right mapping parameter, evaluation of the resulting
section at the literal strict identity is restriction of the terminal lift
to the image of that same identity. -/
theorem printedYonedaRightMappingToSections_atIdentity {A : SSet.{u}} (x y : A _⦋0⦌)
    {T : SSet.{u + 1}} (f : T ⟶ rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y)) :
    f ≫ printedYonedaRightMappingToSections x y ≫
        pointSectionEvaluation pointedSpacesProjection (printedYonedaStrictProjection x ≫ printedYonedaPresheaf y)
          (printedYonedaStrictIdentity x) ≫
        pullback.fst pointedSpacesProjection
          (printedYonedaStrictIdentity x ≫ printedYonedaStrictProjection x ≫ printedYonedaPresheaf y) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
        ((printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x) ▷ T) ≫
        uncurry (SSet.ι₁ ≫ (f ▷ Δ[1]) ≫ printedYonedaRightMappingPrismLift x y) := by
  rw [← Category.assoc f, pointSectionEvaluation_fst_eq_family, printedYonedaRightMappingToSections_family,
    comp_whiskerRight_assoc]

/-- The target of identity evaluation is the value of the literal target
presheaf at the original source vertex. -/
theorem printedYonedaStrictIdentity_target {A : SSet.{u}} (x y : A _⦋0⦌) :
    printedYonedaStrictIdentity x ≫ printedYonedaStrictProjection x ≫ printedYonedaPresheaf y =
      SSet.const ((printedYonedaPresheaf y).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)) := by
  rw [← Category.assoc, printedYonedaStrictIdentity_projection, SSet.const_comp]

/-- Restricting sections of the target presheaf to the literal original
identity in the strict source slice is a trivial Kan fibration. -/
theorem rlp_monomorphisms_printedYonedaIdentityEvaluation {A : SSet.{u}} [A.Quasicategory]
    (x y : A _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pointSectionEvaluation pointedSpacesProjection (printedYonedaStrictProjection x ≫ printedYonedaPresheaf y)
        (printedYonedaStrictIdentity x)) :=
  rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne pointedSpacesProjection
    leftFibrations_pointedSpacesProjection _ _ (printedYonedaStrictIdentity_leftAnodyne x)

end

end HigherToposTheory
