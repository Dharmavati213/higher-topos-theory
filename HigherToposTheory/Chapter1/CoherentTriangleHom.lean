module

public import HigherToposTheory.Chapter1.CoherentRealization
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# The long mapping edge of a coherent triangle

The path from the first vertex to the last using only its endpoints is contained in the
path passing through the middle vertex. This inclusion gives the edge from the direct
arrow to the composite in [HTT Notation 3.2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=188).
The construction uses the actual path poset of HTT Definition 1.1.5.1.
-/

@[expose] public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialThickening

variable {J K : Type u} [LinearOrder J] [LinearOrder K]

/-- For the native ordinal thickening, the union of the two chosen endpoint paths equals
the direct endpoint path exactly when the middle object is an endpoint (HTT Remark 1.1.5.2). -/
theorem thickeningEndpointPath_comp_eq_iff {x y z : SimplicialThickening J}
    (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) :
    let first : x ⟶ y := thickeningEndpointPath x.as y.as hxy
    let second : y ⟶ z := thickeningEndpointPath y.as z.as hyz
    let direct : x ⟶ z := thickeningEndpointPath x.as z.as (hxy.trans hyz)
    first ≫ second = direct ↔ x.as = y.as ∨ y.as = z.as := by
  intro first second direct
  constructor
  · intro h
    have hm : y.as ∈ direct.I := by
      rw [← h]
      exact Or.inl first.right
    exact (Set.mem_insert_iff.mp hm).imp Eq.symm Set.mem_singleton_iff.mp
  · intro h
    apply Path.ext
    change ({x.as, y.as} : Set J) ∪ {y.as, z.as} = {x.as, z.as}
    ext t
    rcases h with h | h <;> simp [h]

/-- The vertex of a thickening Hom given by a path. -/
def thickeningVertexOfPath {x z : SimplicialThickening J} (p : x ⟶ z) :
    (Δ[0] : SSet.{u}) ⟶ nerve (x ⟶ z) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ p)

set_option backward.isDefEq.respectTransparency false in
/-- Path composition gives the enriched composite of the corresponding vertices. -/
theorem thickeningVertexOfPath_comp {x y z : SimplicialThickening J}
    (p : x ⟶ y) (q : y ⟶ z) :
    lift (thickeningVertexOfPath p) (thickeningVertexOfPath q) ≫ eComp SSet.{u} x y z =
      thickeningVertexOfPath (p ≫ q) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change _ = SSet.yonedaEquiv (thickeningVertexOfPath (p ≫ q))
  rw [show thickeningVertexOfPath (p ≫ q) = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (p ≫ q)) from rfl, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

/-- In the actual enriched Hom of the thickening, composing the two endpoint vertices gives
the direct endpoint vertex exactly in the two degenerate cases (HTT Remark 1.1.5.2). -/
theorem thickeningEndpointVertices_comp_eq_iff {x y z : SimplicialThickening J}
    (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) :
    lift (thickeningVertexOfPath (thickeningEndpointPath x.as y.as hxy : x ⟶ y))
      (thickeningVertexOfPath (thickeningEndpointPath y.as z.as hyz : y ⟶ z)) ≫
      eComp SSet.{u} x y z =
      thickeningVertexOfPath (thickeningEndpointPath x.as z.as (hxy.trans hyz) : x ⟶ z) ↔
        x.as = y.as ∨ y.as = z.as := by
  have injective : Function.Injective (thickeningVertexOfPath (x := x) (z := z)) := by
    intro p q h
    exact congrArg (fun k : ComposableArrows (x ⟶ z) 0 ↦ k.obj 0)
      (SSet.yonedaEquiv.symm.injective h)
  rw [thickeningVertexOfPath_comp, injective.eq_iff]
  exact thickeningEndpointPath_comp_eq_iff hxy hyz

/-- The long-Hom edge given by the inclusion of the direct path into the composite path. -/
def thickeningTriangleEdge {x y z : SimplicialThickening J} (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) :
    (Δ[1] : SSet.{u}) ⟶ nerve (x ⟶ z) :=
  let direct := thickeningEndpointPath x.as z.as (hxy.trans hyz)
  let first : x ⟶ y := thickeningEndpointPath x.as y.as hxy
  let second : y ⟶ z := thickeningEndpointPath y.as z.as hyz
  let inclusion : direct ⟶ (first ≫ second) :=
    InducedCategory.homMk (homOfLE (show direct.I ⊆ (first ≫ second).I from by
      intro t ht
      change t ∈ first.I ∪ second.I
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact Or.inl first.left
      · rw [Set.mem_singleton_iff] at ht
        subst t
        exact Or.inr second.right))
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ inclusion)

set_option backward.isDefEq.respectTransparency false in
/-- The source of the triangle edge is the direct path. -/
@[reassoc]
theorem thickeningTriangleEdge_source {x y z : SimplicialThickening J}
    (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) :
    stdSimplex.δ (1 : Fin 2) ≫ thickeningTriangleEdge hxy hyz =
      thickeningVertexOfPath (thickeningEndpointPath x.as z.as (hxy.trans hyz) : x ⟶ z) := by
  rw [thickeningTriangleEdge, thickeningVertexOfPath, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The target of the triangle edge is the composite through the middle vertex. -/
@[reassoc]
theorem thickeningTriangleEdge_target {x y z : SimplicialThickening J}
    (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) :
    stdSimplex.δ (0 : Fin 2) ≫ thickeningTriangleEdge hxy hyz =
      thickeningVertexOfPath ((thickeningEndpointPath x.as y.as hxy : x ⟶ y) ≫
        (thickeningEndpointPath y.as z.as hyz : y ⟶ z)) := by
  rw [thickeningTriangleEdge, thickeningVertexOfPath, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Hom map of a monotone map sends the triangle edge to the triangle edge
of the image vertices. -/
@[reassoc]
theorem thickeningTriangleEdge_naturality {x y z : SimplicialThickening J} (g : J →o K)
    (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) :
    thickeningTriangleEdge hxy hyz ≫ (SimplicialThickening.functor g).map x z =
      thickeningTriangleEdge (x := ⟨g x.as⟩) (y := ⟨g y.as⟩) (z := ⟨g z.as⟩)
        (g.monotone hxy) (g.monotone hyz) := by
  change thickeningTriangleEdge hxy hyz ≫ nerveMap (functorMap g x z) =
    thickeningTriangleEdge (x := ⟨g x.as⟩) (y := ⟨g y.as⟩) (z := ⟨g z.as⟩)
      (g.monotone hxy) (g.monotone hyz)
  rw [thickeningTriangleEdge, SSet.yonedaEquiv_symm_comp, thickeningTriangleEdge]
  congr 1
  let : Quiver.IsThin ((⟨g x.as⟩ : SimplicialThickening K) ⟶ ⟨g z.as⟩) :=
    inferInstanceAs (Quiver.IsThin (Path (g x.as) (g z.as)))
  apply nerve.ext_of_isThin (C := (⟨g x.as⟩ : SimplicialThickening K) ⟶ ⟨g z.as⟩)
    (n := op ⦋1⦌)
  funext i
  apply SimplicialThickening.Path.ext
  fin_cases i <;>
    simp [CategoryTheory.nerveMap, thickeningEndpointPath, SimplicialThickening.comp_I,
      Set.image_insert_eq]

set_option backward.isDefEq.respectTransparency false in
/-- The edge is degenerate when the middle vertex equals either endpoint. -/
theorem thickeningTriangleEdge_degenerate {x y z : SimplicialThickening J}
    (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as) (h : x.as = y.as ∨ y.as = z.as) :
    thickeningTriangleEdge hxy hyz = stdSimplex.σ (0 : Fin 1) ≫
      thickeningVertexOfPath (thickeningEndpointPath x.as z.as (hxy.trans hyz) : x ⟶ z) := by
  rw [thickeningTriangleEdge, thickeningVertexOfPath, stdSimplex.σ_comp_yonedaEquiv_symm]
  congr 1
  rw [nerve.σ₀_mk₀_eq]
  let : Quiver.IsThin (x ⟶ z) := inferInstanceAs (Quiver.IsThin (Path x.as z.as))
  apply nerve.ext_of_isThin (C := x ⟶ z) (n := op ⦋1⦌)
  funext i
  fin_cases i
  · rfl
  · apply SimplicialThickening.Path.ext
    change ({x.as, y.as} : Set J) ∪ {y.as, z.as} = {x.as, z.as}
    rcases h with h | h <;> ext t <;> simp [h]

/-- A vertex of the thickening of the standard triangle. -/
abbrev triangleOrdinalVertex (i : Fin 3) : SimplicialThickening (ULift.{u} (Fin 3)) :=
  ⟨⟨i⟩⟩

/-- The vertices in the coherent realization of the standard triangle, read through its
standard-simplex comparison with the ordinal thickening. -/
noncomputable def coherentTriangleVertex (i : Fin 3) :
    coherentRealization.{u}.obj (Δ[2] : SSet.{u}) :=
  (coherentRealizationStdSimplexIso.inv.app ⦋2⦌).obj (triangleOrdinalVertex i)

set_option backward.isDefEq.respectTransparency false in
/-- Under the natural object comparison, each realized triangle vertex has the expected
ordinal label. -/
theorem coherentTriangleVertex_label (i : Fin 3) :
    coherentRealizationObjectsIso.{u}.hom.app (Δ[2] : SSet.{u}) (coherentTriangleVertex i) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) := by
  rw [coherentRealizationObjectsIso_stdSimplex]
  have hi := congrArg
    (fun g : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
      g.obj (triangleOrdinalVertex i))
    (coherentRealizationStdSimplexIso.{u}.app ⦋2⦌).inv_hom_id
  change (coherentRealizationStdSimplexIso.hom.app ⦋2⦌).obj (coherentTriangleVertex i) =
    triangleOrdinalVertex i at hi
  rw [hi]

/-- The actual long-Hom edge in the coherent realization of the triangle. Its image under the
joined diagram in HTT Notation 3.2.1.1 gives the presheaf edge used in marked straightening. -/
noncomputable def coherentTriangleHomEdge :
    (Δ[1] : SSet.{u}) ⟶
      (coherentTriangleVertex 0 ⟶[SSet.{u}] coherentTriangleVertex 2) :=
  thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
      (z := triangleOrdinalVertex 2) (by decide) (by decide) ≫
    (coherentRealizationStdSimplexIso.inv.app ⦋2⦌).map
      (triangleOrdinalVertex 0) (triangleOrdinalVertex 2)

set_option backward.isDefEq.respectTransparency false in
/-- The first face of the realized triangle edge is the transported direct path. -/
@[reassoc]
theorem coherentTriangleHomEdge_source :
    stdSimplex.δ (1 : Fin 2) ≫ coherentTriangleHomEdge.{u} =
      thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
        triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 2) ≫
      (coherentRealizationStdSimplexIso.inv.app ⦋2⦌).map
        (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) := by
  rw [coherentTriangleHomEdge, ← Category.assoc, thickeningTriangleEdge_source]

set_option backward.isDefEq.respectTransparency false in
/-- The last face of the realized triangle edge is the transported composite path. -/
@[reassoc]
theorem coherentTriangleHomEdge_target :
    stdSimplex.δ (0 : Fin 2) ≫ coherentTriangleHomEdge.{u} =
      thickeningVertexOfPath
        ((thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide) :
            triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1) ≫
          (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
            triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2)) ≫
      (coherentRealizationStdSimplexIso.inv.app ⦋2⦌).map
        (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) := by
  rw [coherentTriangleHomEdge, ← Category.assoc, thickeningTriangleEdge_target]

end HigherToposTheory
