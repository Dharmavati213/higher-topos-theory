module

public import HigherToposTheory.Chapter1.LabeledSimplicialResolution
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.Topology.Homotopy.HomotopyGroup
import HigherToposTheory.Chapter1.LabeledResolutionLatchingLifts
import HigherToposTheory.Chapter1.LabeledResolutionRepresentables

/-!
# A realized section of the labeled counit up to based homotopy

The actual labeled counit has a section on realization up to a homotopy
fixed at the selected vertex. This gives a lift of a based cube up to a
homotopy relative to its whole boundary for the geometric comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial unitInterval

universe u v

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

private abbrev V := (Δ[0] : SSet.{u})

private def point : (V.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private def zeroLift : |functor.obj V.{u}| := realizedVertex (vertex point)

private def collapsePrism : |resolutionPrism.obj V.{u}| ⟶ |functor.obj V.{u}| :=
  let e := RealizedPrism.homeo (functor.obj V.{u})
  TopCat.ofHom ((representableContraction 0).toContinuousMap.comp ⟨e, e.continuous⟩)

private def collapseTop : |V.{u}| ⟶ |functor.obj V.{u}| := TopCat.const zeroLift

private theorem collapsePrism_face (a : |functor.obj V.{u}|) :
    collapsePrism (toTop.map (RealizedPrism.face (functor.obj V) true) a) = zeroLift := by
  change representableContraction 0 (RealizedPrism.homeo (functor.obj V)
    (toTop.map (RealizedPrism.face (functor.obj V) true) a)) = zeroLift
  rw [RealizedPrism.homeo_face]
  exact (representableContraction 0).map_one_left a

private theorem collapse_compatible :
    toTop.map (RealizedPrism.face (functor.obj V.{u}) true) ≫ collapsePrism =
      toTop.map (counit.app V) ≫ collapseTop := by
  apply ConcreteCategory.hom_ext
  exact collapsePrism_face

private def collapsePointCylinder : |mappingCylinder.obj V.{u}| ⟶ |functor.obj V.{u}| :=
  ((mappingCylinder_isPushout V).map toTop).desc collapsePrism collapseTop collapse_compatible

private theorem collapsePointCylinder_bottom (a : |functor.obj V.{u}|) :
    collapsePointCylinder (toTop.map (mappingCylinderBottom.app V) a) = a := by
  rw [mappingCylinderBottom_app, CategoryTheory.Functor.map_comp]
  change collapsePointCylinder (toTop.map (mappingCylinderPrism.app V)
    (toTop.map (RealizedPrism.face (functor.obj V) false) a)) = a
  have h := ConcreteCategory.congr_hom (((mappingCylinder_isPushout V).map toTop).inl_desc
    collapsePrism collapseTop collapse_compatible) (toTop.map (RealizedPrism.face (functor.obj V) false) a)
  change collapsePointCylinder (toTop.map (mappingCylinderPrism.app V)
    (toTop.map (RealizedPrism.face (functor.obj V) false) a)) =
    collapsePrism (toTop.map (RealizedPrism.face (functor.obj V) false) a) at h
  rw [h]
  change representableContraction 0 (RealizedPrism.homeo (functor.obj V)
    (toTop.map (RealizedPrism.face (functor.obj V) false) a)) = a
  rw [RealizedPrism.homeo_face]
  exact (representableContraction 0).map_zero_left a

private theorem collapsePointCylinder_top (a : |V.{u}|) :
    collapsePointCylinder (toTop.map (mappingCylinderTop.app V) a) = zeroLift :=
  ConcreteCategory.congr_hom (((mappingCylinder_isPushout V).map toTop).inr_desc
    collapsePrism collapseTop collapse_compatible) a

private def vertexInclusion {K : SSet.{u}} (v : K _⦋0⦌) : V ⟶ K := SSet.const v

private theorem vertexInclusion_point {K : SSet.{u}} (v : K _⦋0⦌) :
    (vertexInclusion v).app (op ⦋0⦌) point = v := by
  change K.map (⦋0⦌.const ⦋0⦌ 0).op v = v
  simp [SimplexCategory.const_eq_id]

private theorem vertexInclusion_realizedPoint {K : SSet.{u}} (v : K _⦋0⦌) :
    toTop.map (vertexInclusion v) (realizedVertex point) = realizedVertex v := by
  rw [realizedVertex_naturality, vertexInclusion_point]

private theorem vertexInclusion_realizedLift {K : SSet.{u}} (v : K _⦋0⦌) :
    toTop.map (functor.map (vertexInclusion v)) zeroLift = realizedVertex (vertex v) := by
  rw [zeroLift, realizedVertex_naturality, map_vertex, vertexInclusion_point]

section LatchingSource

variable {K : SSet.{u}} (v : K _⦋0⦌)

private def attachPointCylinder : |mappingCylinder.obj V| ⟶ |functor.obj K| :=
  collapsePointCylinder ≫ toTop.map (functor.map (vertexInclusion v))

private theorem attachPointCylinder_compatible :
    toTop.map (mappingCylinderBottom.app V) ≫ attachPointCylinder v =
      toTop.map (functor.map (vertexInclusion v)) ≫ 𝟙 |functor.obj K| := by
  apply ConcreteCategory.hom_ext
  intro a
  change toTop.map (functor.map (vertexInclusion v))
    (collapsePointCylinder (toTop.map (mappingCylinderBottom.app V) a)) = _
  rw [collapsePointCylinder_bottom]
  rfl

private def latchingSourceLift
    (s : latchingDiagram.{u}.PushoutObjObj latchingEdge (vertexInclusion v)) : |s.pt| ⟶ |functor.obj K| :=
  (IsPushout.map toTop s.isPushout).desc (attachPointCylinder v) (𝟙 _) (attachPointCylinder_compatible v)

private theorem latchingSourceLift_inl
    (s : latchingDiagram.{u}.PushoutObjObj latchingEdge (vertexInclusion v)) :
    toTop.map s.inl ≫ latchingSourceLift v s = attachPointCylinder v :=
  (IsPushout.map toTop s.isPushout).inl_desc (attachPointCylinder v) (𝟙 _) (attachPointCylinder_compatible v)

private theorem latchingSourceLift_inr
    (s : latchingDiagram.{u}.PushoutObjObj latchingEdge (vertexInclusion v)) :
    toTop.map s.inr ≫ latchingSourceLift v s = 𝟙 |functor.obj K| :=
  (IsPushout.map toTop s.isPushout).inr_desc (attachPointCylinder v) (𝟙 _) (attachPointCylinder_compatible v)

private theorem latchingSourceLift_projection
    (s : latchingDiagram.{u}.PushoutObjObj latchingEdge (vertexInclusion v)) :
    toTop.map s.ι ≫ toTop.map (mappingCylinderProjection.app K) =
      latchingSourceLift v s ≫ toTop.map (counit.app K) := by
  apply (IsPushout.map toTop s.isPushout).hom_ext
  · rw [← Category.assoc, ← Category.assoc, latchingSourceLift_inl,
      ← CategoryTheory.Functor.map_comp, s.inl_ι]
    change toTop.map (mappingCylinder.map (vertexInclusion v)) ≫
      toTop.map (mappingCylinderProjection.app K) =
      (collapsePointCylinder ≫ toTop.map (functor.map (vertexInclusion v))) ≫ toTop.map (counit.app K)
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      mappingCylinderProjection.naturality, counit.naturality, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg (toTop.map (vertexInclusion v)) (@Subsingleton.elim |V.{u}| inferInstance
      (toTop.map (mappingCylinderProjection.app V) a)
      (toTop.map (counit.app V) (collapsePointCylinder a)))
  · rw [← Category.assoc, ← Category.assoc, latchingSourceLift_inr,
      ← CategoryTheory.Functor.map_comp, s.inr_ι]
    change toTop.map (mappingCylinderBottom.app K) ≫ toTop.map (mappingCylinderProjection.app K) = _
    rw [← CategoryTheory.Functor.map_comp, mappingCylinderBottom_projection]
    exact (Category.id_comp (toTop.map (counit.app K))).symm

end LatchingSource

/-- The realized labeled counit admits a section up to a homotopy fixing the
selected realized vertex. The section takes that vertex to its zero-labeled lift. -/
theorem exists_basedSection {K : SSet.{u}} (v : K _⦋0⦌) :
    ∃ s : C(|K|, |functor.obj K|), s (realizedVertex v) = realizedVertex (vertex v) ∧
      Nonempty (ContinuousMap.HomotopyRel ((toTop.map (counit.app K)).hom.comp s)
        (ContinuousMap.id |K|) {realizedVertex v}) := by
  let : Mono (vertexInclusion v) := stdSimplex.isTerminalObj₀.mono_from _
  let s := Functor.PushoutObjObj.ofHasPushout latchingDiagram.{u} latchingEdge (vertexInclusion v)
  obtain ⟨r⟩ := mappingCylinder_latching_deformationRetract s
  let a := toTop.map s.inl (toTop.map (mappingCylinderTop.app V) (realizedVertex point))
  have htop : vertexInclusion v ≫ mappingCylinderTop.app K =
      mappingCylinderTop.app V ≫ s.inl ≫ s.ι := by
    rw [s.inl_ι]
    exact mappingCylinderTop.naturality (vertexInclusion v)
  have hVertex : toTop.map (mappingCylinderTop.app K) (realizedVertex v) = toTop.map s.ι a := by
    have h := congrArg toTop.map htop
    simp only [CategoryTheory.Functor.map_comp] at h
    rw [← vertexInclusion_realizedPoint v]
    exact ConcreteCategory.congr_hom h (realizedVertex point)
  let lift : C(|K|, |functor.obj K|) :=
    (latchingSourceLift v s).hom.comp (r.retraction.comp (toTop.map (mappingCylinderTop.app K)).hom)
  let h : C(I × |K|, |K|) := (toTop.map (mappingCylinderProjection.app K)).hom.comp
    (r.homotopy.comp (ContinuousMap.fst.prodMk
      ((toTop.map (mappingCylinderTop.app K)).hom.comp ContinuousMap.snd)))
  have hZero (x : |K|) : h (0, x) = (toTop.map (counit.app K)).hom (lift x) := by
    change toTop.map (mappingCylinderProjection.app K)
      (r.homotopy (0, toTop.map (mappingCylinderTop.app K) x)) = _
    rw [r.homotopy_zero]
    exact ConcreteCategory.congr_hom (latchingSourceLift_projection v s) _
  refine ⟨lift, ?_, ⟨{ toHomotopy := ⟨h, hZero, ?_⟩, prop' := ?_ }⟩⟩
  · change latchingSourceLift v s (r.retraction (toTop.map (mappingCylinderTop.app K) (realizedVertex v))) = _
    rw [hVertex, r.retraction_apply]
    have ha := ConcreteCategory.congr_hom (latchingSourceLift_inl v s)
      (toTop.map (mappingCylinderTop.app V) (realizedVertex point))
    change latchingSourceLift v s a = toTop.map (functor.map (vertexInclusion v))
      (collapsePointCylinder (toTop.map (mappingCylinderTop.app V) (realizedVertex point))) at ha
    rw [ha, collapsePointCylinder_top, vertexInclusion_realizedLift]
  · intro x
    change toTop.map (mappingCylinderProjection.app K)
      (r.homotopy (1, toTop.map (mappingCylinderTop.app K) x)) = x
    rw [r.homotopy_one]
    have ht := congrArg toTop.map (mappingCylinderTop_projection K)
    rw [CategoryTheory.Functor.map_comp] at ht
    exact (ConcreteCategory.congr_hom ht x).trans (ConcreteCategory.congr_hom (toTop.map_id K) x)
  · intro t x hx
    have hx' : x = realizedVertex v := hx
    subst x
    change toTop.map (mappingCylinderProjection.app K)
      (r.homotopy (t, toTop.map (mappingCylinderTop.app K) (realizedVertex v))) =
      toTop.map (counit.app K) (latchingSourceLift v s
        (r.retraction (toTop.map (mappingCylinderTop.app K) (realizedVertex v))))
    rw [hVertex, r.homotopy_fixed, r.retraction_apply]
    exact ConcreteCategory.congr_hom (latchingSourceLift_projection v s) a

/-- A based cube lifts along the realized labeled counit up to a homotopy
relative to the whole boundary, with the actual zero-labeled base vertex. -/
theorem exists_basedCubeLift {N : Type v} {K : SSet.{u}} (v : K _⦋0⦌)
    (q : GenLoop N |K| (realizedVertex v)) :
    ∃ p : GenLoop N |functor.obj K| (realizedVertex (vertex v)),
      ((toTop.map (counit.app K)).hom.comp p.val).HomotopicRel q.val (Cube.boundary N) := by
  obtain ⟨s, hs, ⟨H⟩⟩ := exists_basedSection v
  let p : GenLoop N |functor.obj K| (realizedVertex (vertex v)) :=
    ⟨s.comp q.val, fun x hx => (congrArg s (GenLoop.boundary q x hx)).trans hs⟩
  refine ⟨p, ⟨{ toHomotopy := H.toHomotopy.compContinuousMap q.val, prop' := ?_ }⟩⟩
  intro t x hx
  exact H.eq_fst t (Set.mem_singleton_iff.mpr (GenLoop.boundary q x hx))

end

end HigherToposTheory.LabeledSimplicialResolution
