module

import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality

/-!
The fixed point runs along the edge from 0 to 1 of the triangle as the
parameter varies. At parameter zero its cone is the actual edge from 0 to 1.
Postcomposition includes the triangle as the face with vertices 0, 2, and 3
of the tetrahedron, so the actual strict-fiber comparison sends the cone to
the edge from 0 to 2.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

namespace ParametrizedFatUndercategoryFiberNaturalityExamples

noncomputable section

private abbrev Point := (Δ[0] : SSet.{1})
private abbrev Parameter := (Δ[1] : SSet.{1})
private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Tetrahedron := (Δ[3] : SSet.{1})

private def edge01 : Parameter ⟶ Triangle := SSet.stdSimplex.δ (2 : Fin 3)
private def skipOne : Triangle ⟶ Tetrahedron := SSet.stdSimplex.δ (1 : Fin 4)
private abbrev p := constantShapeMap Parameter skipOne

private def q : constantShape Point Parameter ⟶ constantShape Triangle Parameter :=
  Over.homMk (lift (snd Point Parameter ≫ edge01) (snd Point Parameter))
    (CartesianMonoidalCategory.lift_snd _ _)

private def s (i : Fin 2) : Point ⟶ Parameter := SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

private theorem diagramAt (i : Fin 2) : constantShapeDiagramAtVertex q (s i) = s i ≫ edge01 := by
  rw [constantShapeDiagramAtVertex_eq]
  change lift (𝟙 Point) (SSet.stdSimplex.isTerminalObj₀.from Point ≫ s i) ≫
    lift (snd Point Parameter ≫ edge01) (snd Point Parameter) ≫ fst Triangle Parameter = _
  rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd_assoc]
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Point) (𝟙 Point),
    Category.id_comp]

private def cone : simplicialJoin Point Point ⟶ Triangle :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{1} 0 0).hom ≫ edge01

private theorem cone_inl : simplicialJoinInl Point Point ≫ cone = constantShapeDiagramAtVertex q (s 0) := by
  rw [diagramAt]
  change LeanFormalizations.Quasicategories.simplicialJoinInl Point Point ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{1} 0 0).hom ≫ edge01 = s 0 ≫ edge01
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
    SSet.stdSimplex.δ_one_eq_const]
  rfl

private def thinVertex : (simplicialUndercategory (constantShapeDiagramAtVertex q (s 0))) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv _).symm ⟨cone, cone_inl⟩

private def actualVertex : ((Over.pullback (s 0)).obj (obj q)).left _⦋0⦌ :=
  (constantShapeVertexThinComparison q (s 0)).app (op ⦋0⦌) thinVertex

private def imageVertex : ((Over.pullback (s 0)).obj (obj (q ≫ p))).left _⦋0⦌ :=
  ((Over.pullback (s 0)).map (postcomp q p)).left.app (op ⦋0⦌) actualVertex

/-- The cone of the strict fiber after actual parametrized postcomposition is
the fat image of the composable two-map diagram on ordinary simplices. -/
example :
    (fatUndercategoryVertexEquiv (constantShapeDiagramAtVertex (q ≫ p) (s 0))
      ((constantShapeVertexUndercategoryIso (q ≫ p) (s 0)).hom.app (op ⦋0⦌) imageVertex)).val =
      fatJoinComparison Point Point ≫ cone ≫ skipOne := by
  unfold imageVertex
  rw [constantShapeVertexUndercategoryIso_postcomp_cone]
  unfold actualVertex
  rw [constantShapeVertexThinComparison_cone, thinVertex, Equiv.apply_symm_apply, Category.assoc]

end

end ParametrizedFatUndercategoryFiberNaturalityExamples
