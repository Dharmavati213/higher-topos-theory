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


end
end HigherToposTheory
