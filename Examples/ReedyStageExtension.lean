module

import HigherToposTheory.Chapter1.ReedyStageExtension
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
The first nonzero stage of the original simplex category has two incoming
cofaces and one outgoing codegeneracy. The finite-ordinal diagram
distinguishes the cofaces and the endomorphism obtained by factoring
through the earlier simplex.
-/

open CategoryTheory Limits SimplexCategory
open HigherToposTheory HigherToposTheory.ReedyCategory
open scoped Simplicial

namespace HigherToposTheory.ReedyStageExtensionExamples

private abbrev P : ObjectProperty SimplexCategory := fun a ↦ a.len = 0
private abbrev j : SimplexCategory := ⦋1⦌
private abbrev R : ReedyCategory SimplexCategory := simplexReedyCategory

private theorem stage : R.StageExtension P j where
  earlier := by
    intro a b h hb
    have hab : a.len < b.len := SimplexCategory.reedyStructure.deg_lt_of_reedyStep h
    change b.len = 0 at hb
    omega
  predecessors := by
    intro a h
    have ha : a.len < 1 := SimplexCategory.reedyStructure.deg_lt_of_reedyStep h
    change a.len = 0
    omega
  new_not_earlier := by decide
  left_endomorphism f hf := by
    obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₁_of_eq hf rfl
    rfl
  right_endomorphism f hf := by
    obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₂_of_eq hf rfl
    rfl

private def ordinalValues : SimplexCategory ⥤ Type where
  obj a := Fin (a.len + 1)
  map f := TypeCat.ofHom f.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev X := P.ι ⋙ ordinalValues
private abbrev old : P.FullSubcategory := ⟨⦋0⦌, rfl⟩

private def movingDiagram : StageDiagram (j := j) X where
  obj := Fin 2
  map {a b} f := by cases a <;> cases b <;> exact TypeCat.ofHom f.toOrderHom
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by cases a <;> cases b <;> cases c <;> rfl
  map_earlier _ := rfl

private abbrev lowerFace : old.obj ⟶ j := SimplexCategory.δ (1 : Fin 2)
private abbrev upperFace : old.obj ⟶ j := SimplexCategory.δ (0 : Fin 2)
private abbrev collapse : j ⟶ old.obj := SimplexCategory.σ (0 : Fin 1)
private noncomputable abbrev E := R.stageDiagramEquivLatchingMatching stage X

/-- On the reconstructed diagram the cofaces differ, and the nonidentity
endomorphism through the earlier simplex is constant at the lower vertex. -/
example :
    (E.symm (E movingDiagram)).map (a := some old) (b := none) lowerFace ≠
      (E.symm (E movingDiagram)).map (a := some old) (b := none) upperFace ∧
    (E.symm (E movingDiagram)).map (a := none) (b := none) (collapse ≫ lowerFace) ≠
      𝟙 ((E.symm (E movingDiagram)).obj) := by
  rw [E.symm_apply_apply movingDiagram]
  refine ⟨?_, ?_⟩
  · intro h
    have he := congrArg (fun k : Fin 1 ⟶ Fin 2 ↦ k 0) h
    exact absurd he (by decide)
  · intro h
    have he := congrArg (fun k : Fin 2 ⟶ Fin 2 ↦ k 1) h
    exact absurd he (by decide)

/-- The image of the original endomorphism is the composite of the original
matching leg and the selected original latching leg. -/
example :
    (E.symm (E movingDiagram)).map (a := none) (b := none) (collapse ≫ lowerFace) =
      (E.symm (E movingDiagram)).map (a := none) (b := some old) collapse ≫
        (E.symm (E movingDiagram)).map (a := some old) (b := none) lowerFace :=
  (E.symm (E movingDiagram)).map_comp (a := none) (b := some old) (c := none) collapse lowerFace

private def lowerIndex : R.LatchingIndex (P := P) (j := j) :=
  ⟨CostructuredArrow.mk (Y := old) lowerFace,
    (simplexReedyCategory_right_iff _).2 (SimplexCategory.mono_iff_injective.1 (inferInstanceAs (Mono lowerFace)))⟩

private def collapseIndex : R.StageMatchingIndex (P := P) (j := j) :=
  ⟨StructuredArrow.mk (Y := old) collapse,
    (simplexReedyCategory_left_iff _).2 (SimplexCategory.epi_iff_surjective.1 (inferInstanceAs (Epi collapse)))⟩

/-- The actual latching inclusion and matching projection agree with the
reconstructed face and degeneracy. -/
example :
    let T := E movingDiagram
    let F := R.diagramOfLatchingMatchingFactorization stage X T
    let e := R.diagramOfLatchingMatchingFactorization_obj stage X T
    F.map (a := some old) (b := none) lowerFace ≫ eqToHom e = colimit.ι _ lowerIndex ≫ T.incoming ∧
      eqToHom e.symm ≫ F.map (a := none) (b := some old) collapse =
        T.outgoing ≫ limit.π _ collapseIndex := by
  exact ⟨R.diagramOfLatchingMatchingFactorization_latching stage X _ lowerIndex,
    R.diagramOfLatchingMatchingFactorization_matching stage X _ collapseIndex⟩

private abbrev Q := enlargedStageProperty P j

private def originalExtension : {F : Q.FullSubcategory ⥤ Type // earlierToEnlargedStage P j ⋙ F = X} :=
  ⟨Q.ι ⋙ ordinalValues, rfl⟩

private noncomputable abbrev realStage := R.enlargedStageFunctorEquivLatchingMatching stage X

/-- Reconstruction on the original full subcategory recovers both distinct cofaces. -/
example :
    let a : Q.FullSubcategory := ⟨old.obj, Or.inl old.property⟩
    let b : Q.FullSubcategory := ⟨j, Or.inr rfl⟩
    let F := (realStage.symm (realStage originalExtension)).val
    F.map (ObjectProperty.homMk lowerFace : a ⟶ b) ≠ F.map (ObjectProperty.homMk upperFace : a ⟶ b) := by
  dsimp only
  rw [realStage.symm_apply_apply originalExtension]
  intro h
  have he := congrArg (fun k : Fin 1 ⟶ Fin 2 ↦ k 0) h
  exact absurd he (by decide)

end HigherToposTheory.ReedyStageExtensionExamples
