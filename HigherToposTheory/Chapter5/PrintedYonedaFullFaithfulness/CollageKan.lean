module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.PointKanCriterion
import all HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter2.RightMappingSpaces
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev S₀ := discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 1)))

private def pointIso : (Δ[0] : SSet.{u}) ≅ N.obj S₀ :=
  (stdSimplex.isoNerve 0) ≪≫ (discreteOrdinalNerveIso (ULift.{u} (Fin 1))).symm

private def liftedPointIso : (Δ[0] : SSet.{u+1}) ≅ L.obj (N.obj S₀) :=
  (stdSimplexULiftIso.{u,u+1}.app ⦋0⦌).symm ≪≫ L.mapIso pointIso

private def isTerminal_pointHom (a b : S₀.{u}) : IsTerminal (a ⟶[SSet.{u}] b) :=
  discreteOrdinalHomTerminal (J := ULift.{u} (Fin 1)) (x := a) (y := b)
    (le_of_eq (Subsingleton.elim (show ULift.{u} (Fin 1) from a) b))

private theorem pointLocallyKan (a b : S₀.{u}) : (a ⟶[SSet.{u}] b).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let T := isTerminal_pointHom a b
  exact ⟨T.from _, T.hom_ext _ _⟩

private instance : PreservesLimitsOfSize.{0,0} L.{u} where
  preservesLimitsOfShape {J} _ := by
    change PreservesLimitsOfShape J SSet.uliftFunctor.{u+1,u}
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance

variable {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)

private def intervalLiftIso : L.obj (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u+1}) :=
  stdSimplexULiftIso.{u,u+1}.app ⦋1⦌

private def pointLiftIso : L.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u+1}) :=
  stdSimplexULiftIso.{u,u+1}.app ⦋0⦌

private abbrev p₀ := coherentCollageProjection F
private abbrev p := L.map (p₀ F) ≫ intervalLiftIso.hom

set_option backward.isDefEq.respectTransparency false in
private theorem liftedFiber_comm (i : Fin 2) :
    L.map (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ intervalLiftIso.hom =
      pointLiftIso.hom ≫ (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u+1}) ⟶ Δ[1]) := by
  fin_cases i
  · change L.map (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ intervalLiftIso.hom =
      pointLiftIso.hom ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
    rw [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_one_eq_const]
    exact stdSimplexULiftIso.{u,u+1}.hom.naturality (SimplexCategory.δ (1 : Fin 2))
  · change L.map (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ intervalLiftIso.hom =
      pointLiftIso.hom ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
    rw [← stdSimplex.δ_zero_eq_const, ← stdSimplex.δ_zero_eq_const]
    exact stdSimplexULiftIso.{u,u+1}.hom.naturality (SimplexCategory.δ (0 : Fin 2))

/-- The endpoint fibers of the lifted collage identify with the lifts
of the specified strict endpoint fibers of the original collage. -/
def liftedCollageFiberIso (i : Fin 2) :
    L.obj (correspondenceFiber (p₀ F) i) ≅ correspondenceFiber (p F) i :=
  PreservesPullback.iso _ _ _ ≪≫
    pullbackMapIso (Iso.refl _) pointLiftIso intervalLiftIso (Category.id_comp _).symm (liftedFiber_comm i)

set_option backward.isDefEq.respectTransparency false in
theorem liftedCollageFiberIso_fst (i : Fin 2) :
    (liftedCollageFiberIso F i).hom ≫
      pullback.fst (p F) ((SSet.const (stdSimplex.obj₀Equiv.symm i)) : Δ[0] ⟶ Δ[1]) =
      L.map (pullback.fst (p₀ F) ((SSet.const (stdSimplex.obj₀Equiv.symm i)) : Δ[0] ⟶ Δ[1])) := by
  simp only [liftedCollageFiberIso, Iso.trans_hom, Category.assoc, pullbackMapIso, pullback.lift_fst,
    Iso.refl_hom, Category.comp_id, PreservesPullback.iso_hom_fst]

variable (x : D) (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev pointLabel := constantLabel S₀ D x
private abbrev Q := L.obj (N.obj (simplicialCollage (pointLabel x)))

/-- The strict zero fiber of the lifted collage is the one-point simplicial set. -/
def liftedCollageZeroIso : (Δ[0] : SSet.{u+1}) ≅ LeftKanExtension.zeroFiber (p (pointLabel x)) :=
  liftedPointIso ≪≫ L.mapIso (asIso (coherentCollageCorrespondence (pointLabel x)).source) ≪≫
    liftedCollageFiberIso (pointLabel x) 0

set_option backward.isDefEq.respectTransparency false in
theorem liftedCollageZeroIso_inclusion :
    (liftedCollageZeroIso x).hom ≫ LeftKanExtension.zeroFiberInclusion (p (pointLabel x)) =
      liftedPointIso.hom ≫ L.map (N.map (collageSource (pointLabel x))) := by
  rw [liftedCollageZeroIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    liftedCollageFiberIso_fst]
  let F := pointLabel x
  change liftedPointIso.hom ≫ L.map (coherentCollageSourceFiberMap F) ≫
    L.map (pullback.fst (p₀ F) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) =
    liftedPointIso.hom ≫ L.map (N.map (SimplicialEnrichedCollage.sourceInclusion F))
  rw [← Functor.map_comp]
  exact congrArg (fun k ↦ liftedPointIso.hom ≫ L.map k) (coherentCollageCorrespondence_sourceInclusion _)

/-- The actual diagram on the lifted collage. -/
def liftedCollageCover : Q x ⟶ spaces.{u} :=
  liftedSimplicialNerveMap (covariantHomCollageLabel (C := S₀) x hD)

include hD in
private theorem liftedCollageQuasicategory : (Q x).Quasicategory :=
  (quasicategory_ulift_iff _).2 (nerve_quasicategory_of_locallyKan _
    (collage_kan (pointLabel x) pointLocallyKan hD))


private abbrev collageSourceVertex := sourcePoint (p (pointLabel x)) (liftedCollageZeroIso x)

private abbrev sourceObj : S₀.{u} :=
  coherentNerveVertexEquiv S₀ (yonedaEquiv liftedPointIso.hom).down

set_option backward.isDefEq.respectTransparency false in
private theorem sourceObj_eq :
    coherentNerveVertexEquiv (simplicialCollage (pointLabel x)) (collageSourceVertex x).down =
      SimplicialEnrichedCollage.source (pointLabel x) sourceObj := by
  have h := congrArg (fun f : (Δ[0] : SSet.{u+1}) ⟶ Q x ↦ (yonedaEquiv f).down)
    (liftedCollageZeroIso_inclusion x)
  change (collageSourceVertex x).down = _ at h
  rw [yonedaEquiv_comp] at h
  change _ = (N.map (collageSource (pointLabel x))).app (op ⦋0⦌)
    (yonedaEquiv liftedPointIso.hom).down at h
  rw [h, coherentNerveVertexEquiv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCollageCover_point :
    (liftedCollageCover x hD).app (op ⦋0⦌) (collageSourceVertex x) = spaces.ofKan onePointSpace.{u} := by
  apply spaces.vertexEquiv.injective
  change _ = spaces.vertexEquiv (spaces.vertexEquiv.symm onePointSpace.{u})
  rw [Equiv.apply_symm_apply]
  have h := sourceObj_eq x
  rw [coherentNerveVertexEquiv_eval] at h
  change (covariantHomCollageLabel x hD).obj ((collageSourceVertex x).down.obj ⟨⟨0⟩⟩) = _
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCollageCover_isIso_rightMap (z : Q x _⦋0⦌) :
    IsIso (rightMappingSpaceMap (liftedCollageCover x hD) (collageSourceVertex x) z) := by
  apply isIso_rightMappingSpaceMap_liftedSimplicialNerveMap
  rw [sourceObj_eq]
  generalize coherentNerveVertexEquiv (simplicialCollage (pointLabel x)) z.down = c
  rcases c with a | y
  · let T : IsTerminal onePointSpace.{u}.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
    let T' := T.isTerminalObj (ihom onePointSpace.{u}.obj) onePointSpace.{u}.obj
    exact isIso_of_isTerminal (isTerminal_pointHom sourceObj a) T' _
  · exact covariantHomCollageLabel_mixed_isIso x hD sourceObj y

/-- The lifted collage label is pointwise left Kan from its added point.
The proof uses the literal cone whose mixed maps act on the original identity. -/
theorem liftedCollageCover_isLeftKan :
    LeftKanExtension.IsLeftKanFromZeroFiber (p (pointLabel x)) (liftedCollageCover x hD) :=
  fun z ↦ by
    let : IsIso (rightMappingSpaceMap (liftedCollageCover x hD) (collageSourceVertex x) z) :=
      liftedCollageCover_isIso_rightMap x hD z
    exact isColimit_zeroFiberCone_of_geometric_rightMappingSpaceMap
      (p (pointLabel x)) (liftedCollageZeroIso x) (liftedCollageCover x hD)
      (liftedCollageCover_point x hD) z (MorphismProperty.of_isIso _ _)

end
end HigherToposTheory
