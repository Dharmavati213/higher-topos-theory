module

public import HigherToposTheory.Chapter2.TopologicalNerveCounit
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# A simplex boundary with its initial face collapsed

The forward direction of [HTT Proposition 5.3.1.15, p. 384](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402)
uses the pushout of the inclusion Δ[n+1] ⟶ ∂Δ[n+2] along the map to a point.
We construct this finite simplicial set, identify its two vertices, and exhibit the
pushout square after coherent topological realization.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CollapsedInitialBoundary

noncomputable section

/-- The initial face, included into the boundary by the last coface. -/
abbrev initialFace (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ ∂Δ[n + 2] :=
  boundary.ι (Fin.last (n + 2))

/-- The terminal map that collapses the initial face. -/
abbrev collapse (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

/-- The boundary with its initial face collapsed to a point. -/
abbrev simplicialSet (n : ℕ) : SSet.{u} :=
  pushout (initialFace n) (collapse n)

/-- The map from the original boundary. -/
abbrev boundaryMap (n : ℕ) : (∂Δ[n + 2] : SSet.{u}) ⟶ simplicialSet n :=
  pushout.inl _ _

/-- The map from the point replacing the initial face. -/
abbrev pointMap (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ simplicialSet n :=
  pushout.inr _ _

/-- The two maps from the boundary and the point form the simplicial pushout. -/
theorem isPushout (n : ℕ) :
    IsPushout (initialFace.{u} n) (collapse n) (boundaryMap n) (pointMap n) :=
  IsPushout.of_hasPushout _ _

private instance collapse_epi (n : ℕ) : Epi (collapse.{u} n) := by
  rw [NatTrans.epi_iff_epi_app]
  intro d
  apply (epi_iff_surjective _).2
  intro y
  refine ⟨stdSimplex.const (n + 1) 0 d, ?_⟩
  apply stdSimplex.objEquiv.injective
  ext j : 3
  exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm

instance (n : ℕ) : (simplicialSet.{u} n).Finite :=
  SSet.finite_of_epi (boundaryMap n)

/-- The vertices of this boundary are the vertices of the enclosing simplex. -/
@[expose]
def boundaryVertexEquiv (n : ℕ) : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ ≃ Fin (n + 3) where
  toFun x := stdSimplex.obj₀Equiv x.1
  invFun i := ⟨stdSimplex.obj₀Equiv.symm i, by
    rw [boundary_obj_eq_univ 0 (n + 2)]
    exact Set.mem_univ _⟩
  left_inv x := Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.1)
  right_inv i := stdSimplex.obj₀Equiv.apply_symm_apply i

@[simp]
theorem boundaryVertexEquiv_symm_val (n : ℕ) (i : Fin (n + 3)) :
    ((boundaryVertexEquiv.{u} n).symm i).val = stdSimplex.obj₀Equiv.symm i :=
  rfl

/-- In degree zero the initial face inserts the initial segment of the ordinal. -/
theorem initialFace_app_vertex (n : ℕ) (i : Fin (n + 2)) :
    (initialFace.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (boundaryVertexEquiv.{u} n).symm i.castSucc := by
  apply (boundaryVertexEquiv.{u} n).injective
  rw [Equiv.apply_symm_apply]
  change Fin.succAbove (Fin.last (n + 2)) i = i.castSucc
  simp

/-- The image of the point replacing the initial face. -/
def collapsedVertex (n : ℕ) : (simplicialSet.{u} n) _⦋0⦌ :=
  (pointMap n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

/-- The image of the last vertex of the boundary. -/
def lastVertex (n : ℕ) : (simplicialSet.{u} n) _⦋0⦌ :=
  (boundaryMap n).app (op ⦋0⦌) ((boundaryVertexEquiv.{u} n).symm (Fin.last (n + 2)))

/-- The map from the point returns the collapsed vertex. -/
@[simp]
theorem pointMap_app_vertex (n : ℕ) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (pointMap n).app (op ⦋0⦌) x = collapsedVertex n := by
  congr 1
  exact stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)

/-- The original boundary map sends every initial vertex to the collapsed point. -/
theorem boundaryMap_app_initialVertex (n : ℕ) (i : Fin (n + 2)) :
    (boundaryMap.{u} n).app (op ⦋0⦌) ((boundaryVertexEquiv.{u} n).symm i.castSucc) =
      collapsedVertex n := by
  rw [← initialFace_app_vertex]
  have h := NatTrans.congr_app (isPushout.{u} n).w (op ⦋0⦌)
  exact (ConcreteCategory.congr_hom h
    (stdSimplex.obj₀Equiv.symm i)).trans (pointMap_app_vertex _ _)

private abbrev degreeZero : SSet.{u} ⥤ Type u :=
  (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

private def vertexLabel (n : ℕ) (i : Fin (n + 3)) : Fin 2 :=
  if i = Fin.last (n + 2) then 1 else 0

private def labelBoundary (n : ℕ) :
    degreeZero.obj (∂Δ[n + 2] : SSet.{u}) ⟶ ULift.{u} (Fin 2) :=
  ↾fun x => ULift.up (vertexLabel n (boundaryVertexEquiv.{u} n x))

private def labelPoint : degreeZero.obj (Δ[0] : SSet.{u}) ⟶ ULift.{u} (Fin 2) :=
  ↾fun _ => ULift.up 0

private theorem label_compatible (n : ℕ) :
    degreeZero.map (initialFace.{u} n) ≫ labelBoundary n =
      degreeZero.map (collapse n) ≫ labelPoint := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  change ULift.up (vertexLabel n (boundaryVertexEquiv.{u} n
    ((initialFace n).app _ (stdSimplex.obj₀Equiv.symm i)))) = ULift.up 0
  rw [initialFace_app_vertex, Equiv.apply_symm_apply]
  simp [vertexLabel, Fin.castSucc_ne_last]

private def labelVertices (n : ℕ) : degreeZero.obj (simplicialSet.{u} n) ⟶ ULift.{u} (Fin 2) :=
  ((isPushout.{u} n).map degreeZero).desc (labelBoundary n) labelPoint (label_compatible n)

private theorem labelVertices_boundary (n : ℕ) (i : Fin (n + 3)) :
    (labelVertices n ((boundaryMap.{u} n).app _ ((boundaryVertexEquiv.{u} n).symm i))).down =
      vertexLabel n i := by
  have h := ((isPushout.{u} n).map degreeZero).inl_desc
    (labelBoundary n) labelPoint (label_compatible n)
  have hi := congrArg ULift.down (ConcreteCategory.congr_hom h ((boundaryVertexEquiv.{u} n).symm i))
  change (labelVertices n ((boundaryMap n).app _ ((boundaryVertexEquiv.{u} n).symm i))).down =
    vertexLabel n (boundaryVertexEquiv.{u} n ((boundaryVertexEquiv.{u} n).symm i)) at hi
  simpa only [Equiv.apply_symm_apply] using hi

/-- The two vertices of the actual simplicial pushout, labeled by 0 for the
collapsed point and 1 for the last vertex. -/
def vertexEquiv (n : ℕ) : (simplicialSet.{u} n) _⦋0⦌ ≃ Fin 2 := by
  let incl := (boundaryMap.{u} n).app (op ⦋0⦌)
  have hs : Function.Surjective incl :=
    (epi_iff_surjective incl).1 ((NatTrans.epi_iff_epi_app (boundaryMap.{u} n)).1 inferInstance _)
  refine
    { toFun := fun x => (labelVertices n x).down
      invFun := fun i => if i = 0 then collapsedVertex n else lastVertex n
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    obtain ⟨v, rfl⟩ := hs x
    obtain ⟨i, rfl⟩ := (boundaryVertexEquiv.{u} n).symm.surjective v
    change (if (labelVertices n (incl _)).down = 0 then collapsedVertex n else lastVertex n) =
      incl _
    rw [labelVertices_boundary]
    by_cases h : i = Fin.last (n + 2)
    · subst i
      simp [vertexLabel, lastVertex, incl]
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h
      simp [vertexLabel, h, incl]
      exact (boundaryMap_app_initialVertex.{u} n j).symm
  · intro i
    fin_cases i
    · change (labelVertices n (collapsedVertex n)).down = 0
      rw [← boundaryMap_app_initialVertex n 0, labelVertices_boundary]
      simp [vertexLabel]
    · change (labelVertices n (lastVertex n)).down = 1
      rw [lastVertex, labelVertices_boundary]
      simp [vertexLabel]

/-- The degree-zero equation for the map from the original boundary. -/
theorem vertexEquiv_boundaryMap (n : ℕ) (i : Fin (n + 3)) :
    vertexEquiv.{u} n ((boundaryMap n).app _ ((boundaryVertexEquiv.{u} n).symm i)) =
      (if i = Fin.last (n + 2) then 1 else 0) :=
  labelVertices_boundary n i

/-- The degree-zero equation for the map from the replacement point. -/
@[simp]
theorem vertexEquiv_pointMap (n : ℕ) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    vertexEquiv n ((pointMap n).app _ x) = 0 := by
  rw [pointMap_app_vertex, ← boundaryMap_app_initialVertex n 0, vertexEquiv_boundaryMap]
  simp

/-- The actual coherent topological realization of the collapsed boundary
is the pushout of the realized face inclusion and the realized terminal map. -/
theorem realization_isPushout (n : ℕ) :
    IsPushout (topologicalCoherentRealization.map (initialFace.{u} n))
      (topologicalCoherentRealization.map (collapse n))
      (topologicalCoherentRealization.map (boundaryMap n))
      (topologicalCoherentRealization.map (pointMap n)) := by
  let : PreservesColimits topologicalCoherentRealization.{u} :=
    topologicalCoherentRealizationAdjunction.leftAdjoint_preservesColimits
  exact (isPushout n).map topologicalCoherentRealization

end

end HigherToposTheory.CollapsedInitialBoundary
