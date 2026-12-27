module

import HigherToposTheory.Chapter7.WielandOuterSieveCounitLimit
import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf
import HigherToposTheory.Chapter4.SpacesLimitExistence

/-! The loop-space diagram on a sieve containing the level-one projection
and the identity at level zero. -/

open CategoryTheory HigherToposTheory SSet
open HigherToposTheory.SieveFactorization HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.PointwiseKanExtension (coLinkProjection)
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandOuterSieveRightKan

noncomputable section

private abbrev I := orbitInclusion 2
private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev V : WielandObj 2 := ⟨0⟩
private abbrev π₀ : U ⟶ V := proj (Nat.zero_le 1)
private abbrev R : Sieve (I.obj V) := ⊤
private abbrev s := R.arrows.categoryMk (𝟙 (I.obj V)) trivial
private abbrev t := R.arrows.categoryMk (I.map π₀) trivial

private def triangle : CostructuredArrow (outerProjection I R) s :=
  CostructuredArrow.mk (Y := (⟨t, CostructuredArrow.mk (𝟙 (I.obj U))⟩ : Total I R))
    (ObjectProperty.homMk (Over.homMk (I.map π₀) (Category.comp_id _)))

private abbrev loops :=
  orbitFactorizationDiagram R (circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2)))

example :
    ∃ H : LeftExtensionCylinder (opFunctor.map (orbitOuterIndexMap R)) ⟶ spaces.{0}.op,
      LeftExtensionCylinder.sourceIn _ ≫ H = opFunctor.map loops := by
  obtain ⟨_, _, hE⟩ := exists_orbitOuterRightExtension R
  obtain ⟨H, hSource, _, _⟩ := hE loops
  exact ⟨H, hSource⟩

example :
    let f := (CostructuredArrow.proj (outerProjection I R) s ⋙ outerProjection I R).map
      ((pushProbeAdj I R s).unit.app triangle)
    f.hom.left = I.map π₀ ∧ ¬ IsIso f := by
  dsimp only [Functor.comp_map]
  change ((pushProbeAdj I R s).unit.app triangle).left.base.hom.left = I.map π₀ ∧
    ¬ IsIso ((pushProbeAdj I R s).unit.app triangle).left.base
  rw [unit_outer]
  refine ⟨rfl, fun h ↦ ?_⟩
  let : IsIso triangle.hom := h
  have hπ : IsIso (I.map π₀) := R.arrows.diagram.map_isIso triangle.hom
  have : IsIso π₀ := isIso_of_reflects_iso π₀ I
  exact Nat.not_succ_le_zero 0 (le_of_hom (inv π₀))

-- The native comma retains the actual moving morphism of factorizations.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let f := (pushProbeAdj I R s).unit.app triangle
    let edge := ULift.up (opObjEquiv.symm (nerve.edgeMk f).edge)
    (coLinkProjection (orbitOuterIndexMap R)
      (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _)).app (Opposite.op ⦋1⦌)
        ((orbitOuterCommaIso R s).hom.app (Opposite.op ⦋1⦌) edge) =
      ULift.up (opObjEquiv.symm (nerve.edgeMk f.left).edge) := by
  dsimp only
  let f := (pushProbeAdj I R s).unit.app triangle
  have h := congrArg (fun k ↦ k.app (Opposite.op ⦋1⦌)
      (ULift.up (opObjEquiv.symm (nerve.edgeMk f).edge)))
    (orbitOuterCommaIso_projection R s)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  refine h.trans ?_
  apply ULift.ext
  apply opObjEquiv.injective
  change ((nerve.edgeMk f).map (nerveMap (CostructuredArrow.proj (outerProjection I R) s))).edge =
    (nerve.edgeMk f.left).edge
  congr 1
  apply nerve.homEquiv.injective
  exact (nerve.homEquiv_edgeMk_map_nerveMap f
    (CostructuredArrow.proj (outerProjection I R) s)).trans (nerve.homEquiv_edgeMk f.left).symm

example :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app _ ≫ c = loops ∧ IsLimitDiagram c := by
  let F := circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2))
  let probe := ObjectProperty.ι (fun a : CostructuredArrow I (I.obj V) ↦ R a.hom) ⋙
    CostructuredArrow.proj I (I.obj V)
  let diagram := (SSet.uliftFunctor.{1,0}).map (opFunctor.map (nerveMap probe)) ≫ F
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj
    (nerve (ObjectProperty.FullSubcategory (fun a : CostructuredArrow I (I.obj V) ↦ R a.hom))).op) :=
      fun _ ↦ small_ulift _
  obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces diagram
  obtain ⟨_, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨_, _, _, hTotal, _⟩ := exists_orbitOuterIteratedLimit_of_eligibleCone R F hE c hc hLim
  refine ⟨liftedConeMap (totalCompose I R) ≫ c, ?_, hTotal⟩
  change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map
    ((SSet.uliftFunctor.{1,0}).map (opFunctor.map (nerveMap (totalCompose I R)))) ≫ c = _
  rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc, Functor.id_map, hc]
  exact lifted_probeDiagram I R F

-- The leg from the level-zero identity is the opposite of the actual projection.
example :
    orbitOuterCommaTriangle R s triangle =
      (nerve.edgeMk (ObjectProperty.homMk
        (Over.homMk (I.map π₀) (Category.comp_id _)) : t ⟶ s).op).edge :=
  orbitOuterCommaTriangle_eq R s triangle

example :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj
        (nerve (CostructuredArrow (outerProjection I R) s)).op) ⟶ spaces.{0},
      IsLimitDiagram c ∧ IsLimitDiagram (liftedConeMap (includeProbe I R s) ≫ c) := by
  obtain ⟨_, _, hE⟩ := exists_orbitOuterRightExtension R
  obtain ⟨c, _, _, hLim, hFiber, _⟩ := exists_orbitOuterPointwiseLimit R
    (circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2))) hE s
  exact ⟨c, hLim, hFiber⟩

-- The canonical counit cone and the supplied period-four loop cone compare
-- in the strict slice over the total factorization diagram.
set_option backward.isDefEq.respectTransparency false in
example :
    ∃ (q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0})
      (hq : simplicialLeftConeDiagram.app _ ≫ q = loops),
      IsLimitDiagram q ∧
      ∃ (d : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0})
        (hd : simplicialLeftConeDiagram.app _ ≫ d = loops)
        (e : (simplicialOvercategory loops).Edge
          ((simplicialOvercategoryVertexEquiv loops).symm ⟨q, hq⟩)
          ((simplicialOvercategoryVertexEquiv loops).symm ⟨d, hd⟩)),
        IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection loops))) := by
  let F := circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2))
  obtain ⟨_, hE, _⟩ := exists_orbitOuterRightExtension R
  obtain ⟨q, d, hq, hd, hqLim, hdLim, _⟩ := exists_orbitOuterIteratedLimit R F hE
  obtain ⟨_, _, c, hcLim, e, he⟩ := exists_orbitOuterCounitLimitComparison R F hE q hq hqLim d hd hdLim
  exact ⟨c.target, c.target_base, hcLim, d, hd, e, he⟩

end
end HigherToposTheoryExamples.WielandOuterSieveRightKan
