module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomObjects

/-!
# The universal graded transformation of the enriched Hom of diagrams

The literal projections `diagramEnrichedHomProjection P Q x` of the enriched Hom
object of diagrams form a graded natural transformation of grade
`diagramEnrichedHom P Q`. Under `diagramEnrichedHomEquiv` it corresponds to the
identity map. Its naturality is the enriched naturality square of the
projections, which the strictification arguments for HTT Theorem 4.2.4.1 use
directly.
-/

public section

open CategoryTheory Category MonoidalCategory Limits

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v c a

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {C : Type c} [EnrichedCategory V C]
  {A : Type a} [EnrichedCategory V A]
  [HasLimitsOfShape (Discrete C) V] [HasLimitsOfShape (Discrete (C × C)) V]
  [HasEqualizers V]

noncomputable section

/-- The graded natural transformation given by the literal projections of the
enriched Hom object of diagrams. It corresponds to the identity map under
`diagramEnrichedHomEquiv`. -/
@[expose] def diagramEnrichedHomGraded (P Q : EnrichedFunctor V C A) :
    GradedNatTrans ((Center.ofBraided V).obj (diagramEnrichedHom P Q)) P Q where
  app := diagramEnrichedHomProjection P Q
  naturality x y := by
    simpa only [diagramEnrichedHomEquiv_app, id_comp] using
      (diagramEnrichedHomEquiv P Q (diagramEnrichedHom P Q) (𝟙 _)).naturality x y

@[simp]
theorem diagramEnrichedHomGraded_app (P Q : EnrichedFunctor V C A) (x : C) :
    (diagramEnrichedHomGraded P Q).app x = diagramEnrichedHomProjection P Q x :=
  rfl

/-- The universal graded transformation corresponds to the identity map. -/
theorem diagramEnrichedHomEquiv_id (P Q : EnrichedFunctor V C A) :
    diagramEnrichedHomEquiv P Q (diagramEnrichedHom P Q) (𝟙 _) = diagramEnrichedHomGraded P Q :=
  GradedNatTrans.ext (funext fun x ↦ by
    rw [diagramEnrichedHomEquiv_app, id_comp, diagramEnrichedHomGraded_app])

end

end HigherToposTheory.EnrichedFunctorCategory
