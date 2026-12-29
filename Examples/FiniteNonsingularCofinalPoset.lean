module

import HigherToposTheory.Chapter4.FiniteNonsingularCofinalPoset

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.FiniteNonsingularCofinalPoset

noncomputable section

private abbrev triangle := (Δ[2] : SSet.{0})

private abbrev face {n : ℕ} (d : ⦋n⦌ ⟶ ⦋2⦌) [Mono d] : triangle.N :=
  SSet.N.mk (SSet.stdSimplex.objEquiv.symm d)
    ((SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono d).2 inferInstance)

private theorem face_map_eq {n m : ℕ} {d : ⦋n⦌ ⟶ ⦋2⦌} {e : ⦋m⦌ ⟶ ⦋2⦌}
    [Mono d] [Mono e] {g : ⦋n⦌ ⟶ ⦋m⦌} (h : g ≫ e = d) :
    triangle.map g.op (face e).simplex = (face d).simplex := by
  change SSet.stdSimplex.objEquiv.symm (g ≫ e) = SSet.stdSimplex.objEquiv.symm d
  rw [h]

private abbrev leftFace : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (2 : Fin 3)
private abbrev leftVertex : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)

private instance monoLeftFace : Mono leftFace := inferInstanceAs (Mono (SimplexCategory.δ (2 : Fin 3)))
private instance monoLeftVertex : Mono leftVertex :=
  inferInstanceAs (Mono (SimplexCategory.δ (1 : Fin 2)))

private def firstFace : face (leftVertex ≫ leftFace) ⟶ face leftFace :=
  homOfLE (SSet.N.le_iff_exists_mono.2 ⟨leftVertex, monoLeftVertex, face_map_eq rfl⟩)

private def secondFace : face leftFace ⟶ face (𝟙 ⦋2⦌) :=
  homOfLE (SSet.N.le_iff_exists_mono.2
    ⟨leftFace, monoLeftFace, face_map_eq (Category.comp_id _)⟩)

private theorem mapped_face {n m : ℕ} {d : ⦋n⦌ ⟶ ⦋2⦌} {e : ⦋m⦌ ⟶ ⦋2⦌}
    [Mono d] [Mono e] (f : face d ⟶ face e) (g : ⦋n⦌ ⟶ ⦋m⦌) [Mono g] (h : g ≫ e = d) :
    ((nonsingularFaceFunctor triangle).map f).hom.left = SSet.stdSimplex.map g := by
  have hg : SSet.N.monoOfLE (leOfHom f) = g :=
    (@SSet.N.monoOfLE_eq_iff triangle _ (face d) (face e) (leOfHom f) g ‹Mono g›).2 (face_map_eq h)
  exact congrArg SSet.stdSimplex.map hg

example :
    ((nonsingularFaceFunctor triangle).map firstFace).hom.left =
      SSet.stdSimplex.map leftVertex := mapped_face firstFace leftVertex rfl

example :
    ((nonsingularFaceFunctor triangle).map secondFace).hom.left =
      SSet.stdSimplex.map leftFace := mapped_face secondFace leftFace (Category.comp_id _)

/-- The chain consisting of vertex 0, edge 01, and the whole triangle maps
to the triangle with vertices 0, 1, and 2 in that order. -/
example :
    (nonsingularFaceLastVertex triangle).app (op ⦋2⦌)
      (ComposableArrows.mk₂ firstFace secondFace) = SSet.yonedaEquiv (𝟙 triangle) := by
  let c : ComposableArrows (CategoryOfSimplices triangle) 2 :=
    (nerveMap (nonsingularFaceFunctor triangle)).app (op ⦋2⦌)
    (ComposableArrows.mk₂ firstFace secondFace)
  change (categoryOfSimplicesLastVertex triangle).app (op ⦋2⦌) c = _
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  change SSet.stdSimplex.obj₀Equiv
      (triangle.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op
        ((categoryOfSimplicesLastVertex triangle).app (op ⦋2⦌) c)) = i
  rw [categoryOfSimplicesLastVertex_app_vertex triangle 2 c i]
  fin_cases i <;> rfl

private abbrev duplicate : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 2)

private theorem epiDuplicate : Epi duplicate := inferInstanceAs (Epi (SimplexCategory.σ (0 : Fin 2)))

private abbrev degenerateTriangle : CategoryOfSimplices triangle :=
  CategoryOfSimplices.mk (SSet.stdSimplex.map duplicate ≫ SSet.stdSimplex.map leftFace)

private def degenerationToEdge :
    StructuredArrow degenerateTriangle (nonsingularFaceFunctor triangle) :=
  StructuredArrow.mk (Y := face leftFace)
    (CategoryOfSimplices.homMk (SSet.stdSimplex.map duplicate) rfl)

/-- Duplicating the first vertex of the 01 edge gives a degenerate triangle.
The actual degeneration to 01 is initial among its maps to faces. -/
example : IsInitial degenerationToEdge :=
  @nonsingularFaceFunctor_isInitial triangle _ degenerateTriangle (face leftFace) duplicate
    epiDuplicate rfl

example : (nerve triangle.N).Finite := finite_nerve_facePoset triangle

/-- A nerve on an empty category has no face-poset objects, and its
last-vertex map still satisfies the same cofinality theorem. -/
example : IsEmpty (nerve (Fin 0)).N ∧
    IsCofinal (nonsingularFaceLastVertex (nerve (Fin 0))) :=
  ⟨⟨fun x ↦ Fin.elim0 (x.simplex.obj 0)⟩, isCofinal_nonsingularFaceLastVertex _⟩

end

end HigherToposTheory.Examples.FiniteNonsingularCofinalPoset
