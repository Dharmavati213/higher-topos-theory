module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Opposites of interval correspondences

The standard interval isomorphism identifies the opposite of the walking
arrow with the walking arrow by reversing its vertices. For an interval
correspondence this exchanges the actual endpoint fibers and identifies its
coCartesian associated cylinders with Cartesian associated cylinders in the
opposite (HTT Definition 5.2.1.1 and its dual, and Definition 5.2.2.1,
April 2017, printed pp. 335 and 340,
[PDF p. 353](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=353) and
[PDF p. 358](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp
  opFunctor_map_const_vertex stdSimplex_opIso_inv_naturality)
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

private abbrev I : SSet.{u} := Δ[1]

private abbrev vertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private theorem op_vertex (i : Fin 2) :
    opFunctor.map (vertex.{u} i) ≫ (stdSimplex.opIso ⦋1⦌).hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ vertex i.rev := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋1⦌).inv =
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) at h
  have hi : stdSimplex.δ.{u} i = vertex i.rev := by
    simpa only [Fin.rev_rev] using (stdSimplex_δ_rev.{u} i.rev)
  have hi' : stdSimplex.δ.{u} i.rev = vertex i := stdSimplex_δ_rev i
  rw [hi, hi'] at h
  apply (cancel_epi (stdSimplex.opIso ⦋0⦌).inv).1
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The opposite of the projection to the interval, with the base
identified by the standard interval isomorphism. -/
abbrev oppositeProjection {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) : X.op ⟶ Δ[1] :=
  opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom

private theorem isPullback_oppositeFiber {X : SSet.{u}} (p : X ⟶ I) (i : Fin 2) :
    IsPullback (opFunctor.map (pullback.fst p (vertex i)))
      (opFunctor.map (pullback.snd p (vertex i)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (oppositeProjection p) (vertex i.rev) := by
  let : opFunctor.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  refine ((IsPullback.of_hasPullback p (vertex i)).map opFunctor).of_iso
    (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (stdSimplex.opIso ⦋1⦌)
    (by simp) (by simp) (by simp [oppositeProjection]) ?_
  exact op_vertex i

/-- Reversing the original fiber at vertex `i` gives the actual
fiber of the opposite projection at the other vertex of the interval. -/
def oppositeFiberIso {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    (correspondenceFiber p i).op ≅ correspondenceFiber (oppositeProjection p) i.rev :=
  (isPullback_oppositeFiber p i).isoPullback

@[reassoc]
theorem oppositeFiberIso_hom_fst {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    (oppositeFiberIso p i).hom ≫ pullback.fst _ _ =
      opFunctor.map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i))) :=
  by
    unfold oppositeFiberIso
    exact (isPullback_oppositeFiber p i).isoPullback_hom_fst

variable {C D : SSet.{u}}

/-- Opposite duality of an interval correspondence, including the specified
categorical equivalences identifying the actual endpoint fibers. -/
@[expose] def opposite (M : IntervalCorrespondence C D) : IntervalCorrespondence D.op C.op where
  total := M.total.op
  projection := oppositeProjection M.projection
  source := opFunctor.map M.target ≫ (oppositeFiberIso M.projection 1).hom
  target := opFunctor.map M.source ≫ (oppositeFiberIso M.projection 0).hom
  sourceEquivalence := categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 M.targetEquivalence) (MorphismProperty.of_isIso _ _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 M.sourceEquivalence) (MorphismProperty.of_isIso _ _)

@[simp]
theorem opposite_sourceInclusion (M : IntervalCorrespondence C D) :
    M.opposite.sourceInclusion = opFunctor.map M.targetInclusion := by
  change (opFunctor.map M.target ≫ (oppositeFiberIso M.projection 1).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, oppositeFiberIso_hom_fst, ← Functor.map_comp]

@[simp]
theorem opposite_targetInclusion (M : IntervalCorrespondence C D) :
    M.opposite.targetInclusion = opFunctor.map M.sourceInclusion := by
  change (opFunctor.map M.source ≫ (oppositeFiberIso M.projection 0).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, oppositeFiberIso_hom_fst, ← Functor.map_comp]

/-- The reversed projection is Cartesian exactly when the original
correspondence is coCartesian. -/
theorem isCartesianFibration_opposite_iff (M : IntervalCorrespondence C D) :
    IsCartesianFibration M.opposite.projection ↔ IsCocartesianFibration M.projection := by
  change IsCartesianFibration (oppositeProjection M.projection) ↔
    IsCartesianFibration (opFunctor.map M.projection)
  constructor
  · intro hp
    have h := isCartesianFibration_comp hp
      (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).inv)
    simpa only [oppositeProjection, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  · intro hp
    exact isCartesianFibration_comp hp (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)

private def oppositePrismIso (K : SSet.{u}) : K.op ⊗ I ≅ (K ⊗ I).op :=
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  whiskerLeftIso K.op (stdSimplex.opIso ⦋1⦌).symm ≪≫ (prodComparisonIso opFunctor K I).symm

@[reassoc]
private theorem oppositePrismIso_hom_fst (K : SSet.{u}) :
    (oppositePrismIso K).hom ≫ opFunctor.map (fst K I) = fst K.op I := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have h : (prodComparisonIso opFunctor K I).inv ≫ opFunctor.map (fst K I) = fst K.op (I : SSet.{u}).op :=
    ((prodComparisonIso opFunctor K I).inv_comp_eq).2 (CartesianMonoidalCategory.prodComparison_fst opFunctor K I).symm
  change K.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ (prodComparisonIso opFunctor K I).inv ≫
    opFunctor.map (fst K I) = _
  rw [h, whiskerLeft_fst]

@[reassoc]
private theorem oppositePrismIso_hom_snd (K : SSet.{u}) :
    (oppositePrismIso K).hom ≫ opFunctor.map (snd K I) =
      snd K.op I ≫ (stdSimplex.opIso ⦋1⦌).inv := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have h : (prodComparisonIso opFunctor K I).inv ≫ opFunctor.map (snd K I) = snd K.op (I : SSet.{u}).op :=
    ((prodComparisonIso opFunctor K I).inv_comp_eq).2 (CartesianMonoidalCategory.prodComparison_snd opFunctor K I).symm
  change K.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ (prodComparisonIso opFunctor K I).inv ≫
    opFunctor.map (snd K I) = _
  rw [h, whiskerLeft_snd]

private theorem map_const (K : SSet.{u}) {X : SSet.{u}} (x : X _⦋0⦌) :
    opFunctor.map (SSet.const x : K ⟶ X) = SSet.const (SSet.opObjEquiv.symm x) := by
  let u := SSet.stdSimplex.isTerminalObj₀.from K
  rw [← SSet.comp_const u x, Functor.map_comp, opFunctor_map_const_vertex,
    ← Category.assoc, SSet.comp_const]

private theorem oppositePrismIso_face (K : SSet.{u}) (i : Fin 2) :
    intervalFace K.op i ≫ (oppositePrismIso K).hom =
      opFunctor.map (intervalFace K i.rev) := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  apply BinaryFan.IsLimit.hom_ext (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor K I)
  · change (intervalFace K.op i ≫ (oppositePrismIso K).hom) ≫ opFunctor.map (fst K I) =
      opFunctor.map (intervalFace K i.rev) ≫ opFunctor.map (fst K I)
    rw [Category.assoc, oppositePrismIso_hom_fst, ← Functor.map_comp]
    simp only [intervalFace, lift_fst]
    rfl
  · change (intervalFace K.op i ≫ (oppositePrismIso K).hom) ≫ opFunctor.map (snd K I) =
      opFunctor.map (intervalFace K i.rev) ≫ opFunctor.map (snd K I)
    rw [Category.assoc, oppositePrismIso_hom_snd, ← Category.assoc, ← Functor.map_comp]
    simp only [intervalFace, lift_snd]
    apply (cancel_mono (stdSimplex.opIso ⦋1⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let u := SSet.stdSimplex.isTerminalObj₀.from K
    change (SSet.const (stdSimplex.obj₀Equiv.symm i) : K.op ⟶ I) =
      opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : K ⟶ I) ≫ _
    rw [← SSet.comp_const u (stdSimplex.obj₀Equiv.symm i.rev), Functor.map_comp,
      Category.assoc, op_vertex i.rev, Fin.rev_rev, ← Category.assoc, SSet.comp_const]

private theorem oppositePrismIso_edge {K : SSet.{u}} (x : K.op _⦋0⦌) :
    intervalEdge x ≫ (oppositePrismIso K).hom = opEdgeMap (intervalEdge (SSet.opObjEquiv x)) := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  apply BinaryFan.IsLimit.hom_ext (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor K I)
  · change (intervalEdge x ≫ (oppositePrismIso K).hom) ≫ opFunctor.map (fst K I) =
      opEdgeMap (intervalEdge (SSet.opObjEquiv x)) ≫ opFunctor.map (fst K I)
    rw [Category.assoc, oppositePrismIso_hom_fst, ← opEdgeMap_comp]
    simp only [intervalEdge, lift_fst, opEdgeMap, map_const, Equiv.symm_apply_apply, SSet.comp_const]
  · change (intervalEdge x ≫ (oppositePrismIso K).hom) ≫ opFunctor.map (snd K I) =
      opEdgeMap (intervalEdge (SSet.opObjEquiv x)) ≫ opFunctor.map (snd K I)
    rw [Category.assoc, oppositePrismIso_hom_snd, ← Category.assoc, ← opEdgeMap_comp]
    simp only [intervalEdge, lift_snd, Category.id_comp, opEdgeMap]
    rfl

variable {M : IntervalCorrespondence C D} {K : SSet.{u}} {left right : K ⟶ M.total}

set_option backward.isDefEq.respectTransparency false in
/-- Reverse the cylinder while retaining its prescribed endpoint diagrams
in the exchanged order. -/
def Cylinder.opposite (F : M.Cylinder left right) :
    M.opposite.Cylinder (opFunctor.map right) (opFunctor.map left) where
  hom := (oppositePrismIso K).hom ≫ opFunctor.map F.hom
  over := by
    change ((oppositePrismIso K).hom ≫ opFunctor.map F.hom) ≫
      (opFunctor.map M.projection ≫ (stdSimplex.opIso ⦋1⦌).hom) = _
    rw [Category.assoc, ← Functor.map_comp_assoc, F.over,
      oppositePrismIso_hom_snd_assoc, Iso.inv_hom_id, Category.comp_id]
  atSource := by
    change intervalFace K.op 0 ≫ (oppositePrismIso K).hom ≫ opFunctor.map F.hom =
      opFunctor.map right
    rw [← Category.assoc, oppositePrismIso_face, ← Functor.map_comp]
    exact congrArg opFunctor.map F.atTarget
  atTarget := by
    change intervalFace K.op 1 ≫ (oppositePrismIso K).hom ≫ opFunctor.map F.hom =
      opFunctor.map left
    rw [← Category.assoc, oppositePrismIso_face, ← Functor.map_comp]
    exact congrArg opFunctor.map F.atSource

set_option backward.isDefEq.respectTransparency false in
/-- Recover a cylinder over the original interval from a cylinder with the
opposite endpoint diagrams. -/
def Cylinder.ofOpposite (F : M.opposite.Cylinder (opFunctor.map right) (opFunctor.map left)) :
    M.Cylinder left right := by
  let ff : opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let G := ff.preimage ((oppositePrismIso K).inv ≫ F.hom)
  have hG : opFunctor.map G = (oppositePrismIso K).inv ≫ F.hom :=
    ff.map_preimage _
  refine ⟨G, ?_, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, hG]
    apply (cancel_epi (oppositePrismIso K).hom).1
    apply (cancel_mono (stdSimplex.opIso ⦋1⦌).hom).1
    have hOver := F.over
    change F.hom ≫ (opFunctor.map M.projection ≫ (stdSimplex.opIso ⦋1⦌).hom) =
      snd K.op I at hOver
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, oppositePrismIso_hom_snd_assoc,
      Iso.inv_hom_id, Category.comp_id] using hOver
  · apply ff.map_injective
    have hFace : intervalFace K.op 1 ≫ (oppositePrismIso K).hom =
        opFunctor.map (intervalFace K 0) := oppositePrismIso_face K 1
    rw [Functor.map_comp, hG, ← hFace, Category.assoc, Iso.hom_inv_id_assoc]
    exact F.atTarget
  · apply ff.map_injective
    have hFace : intervalFace K.op 0 ≫ (oppositePrismIso K).hom =
        opFunctor.map (intervalFace K 1) := oppositePrismIso_face K 0
    rw [Functor.map_comp, hG, ← hFace, Category.assoc, Iso.hom_inv_id_assoc]
    exact F.atSource

private theorem Cylinder.opposite_ofOpposite
    (F : M.opposite.Cylinder (opFunctor.map right) (opFunctor.map left)) :
    F.ofOpposite.opposite.hom = F.hom := by
  let ff : opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  change (oppositePrismIso K).hom ≫
    opFunctor.map (ff.preimage ((oppositePrismIso K).inv ≫ F.hom)) = F.hom
  rw [ff.map_preimage]
  exact (oppositePrismIso K).hom_inv_id_assoc F.hom

set_option backward.isDefEq.respectTransparency false in
/-- On an interval component, the reversed cylinder gives the represented
opposite of the original edge. -/
theorem Cylinder.opposite_edge (F : M.Cylinder left right) (x : K.op _⦋0⦌) :
    intervalEdge x ≫ F.opposite.hom =
      opEdgeMap (intervalEdge (SSet.opObjEquiv x) ≫ F.hom) := by
  change intervalEdge x ≫ (oppositePrismIso K).hom ≫ opFunctor.map F.hom = _
  rw [← Category.assoc, oppositePrismIso_edge, opEdgeMap_comp]

private theorem isCartesianEdge_oppositeProjection_iff {X : SSet.{u}} (p : X ⟶ I)
    (e : I ⟶ X) :
    IsCartesianEdge (oppositeProjection p) (opEdgeMap e) ↔ IsCocartesianEdge p e := by
  change IsCartesianEdge (oppositeProjection p) (opEdgeMap e) ↔
    IsCartesianEdge (opFunctor.map p) (opEdgeMap e)
  constructor
  · intro h
    have h' := isCartesianEdge_comp (oppositeProjection p) (stdSimplex.opIso ⦋1⦌).inv
      (opEdgeMap e) h (isCartesianEdge_of_isIso _ _)
    simpa only [oppositeProjection, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  · intro h
    exact isCartesianEdge_comp (opFunctor.map p) (stdSimplex.opIso ⦋1⦌).hom
      (opEdgeMap e) h (isCartesianEdge_of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
/-- A left-associated functor is exactly a right-associated functor after
reversing the interval correspondence and the functor. -/
theorem isAssociatedRight_opposite_iff (M : IntervalCorrespondence C D) (f : C ⟶ D) :
    M.opposite.IsAssociatedRight (opFunctor.map f) ↔ M.IsAssociatedLeft f := by
  constructor
  · rintro ⟨G, hG⟩
    let G' : M.opposite.Cylinder (opFunctor.map (f ≫ M.targetInclusion))
        (opFunctor.map M.sourceInclusion) :=
      ⟨G.hom, G.over, by simpa only [Functor.map_comp, opposite_sourceInclusion] using G.atSource,
        by simpa only [opposite_targetInclusion] using G.atTarget⟩
    let F := G'.ofOpposite
    refine ⟨F, fun x ↦ ?_⟩
    apply (isCartesianEdge_oppositeProjection_iff M.projection _).1
    have h := F.opposite_edge (SSet.opObjEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    change IsCartesianEdge M.opposite.projection
      (intervalEdge (SSet.opObjEquiv.symm x) ≫ G'.ofOpposite.opposite.hom)
    rw [Cylinder.opposite_ofOpposite]
    exact hG _
  · rintro ⟨F, hF⟩
    refine ⟨⟨F.opposite.hom, F.opposite.over, ?_, ?_⟩, fun x ↦ ?_⟩
    · simpa only [Functor.map_comp, opposite_sourceInclusion] using F.opposite.atSource
    · simpa only [opposite_targetInclusion] using F.opposite.atTarget
    change IsCartesianEdge (oppositeProjection M.projection) (intervalEdge x ≫ F.opposite.hom)
    rw [F.opposite_edge]
    exact (isCartesianEdge_oppositeProjection_iff M.projection _).2 (hF _)

end

end HigherToposTheory.IntervalCorrespondence
