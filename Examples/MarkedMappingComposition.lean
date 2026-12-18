module

import HigherToposTheory.Chapter3.MarkedMappingComposition
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory CartesianMonoidalCategory SSet
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.MarkedSSet

private abbrev base := (Δ[1] : SSet.{0})
private abbrev triangle := (Δ[2] : SSet.{0})
private abbrev collapse : triangle ⟶ base := stdSimplex.σ (0 : Fin 2)
private abbrev X : MarkedSSetOver base := MarkedSSetOver.mk (flat.obj base) (𝟙 base)
private abbrev Y : MarkedSSetOver base := MarkedSSetOver.mk (flat.obj triangle) collapse
private abbrev K := flat.obj base

private def firstSection : X ⟶ Y :=
  Over.homMk (flat.map (stdSimplex.δ (0 : Fin 3))) (hom_ext (by
    change stdSimplex.δ (0 : Fin 3) ≫ collapse = 𝟙 base ≫ 𝟙 base
    rw [stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]))

private def retraction : Y ⟶ Y :=
  Over.homMk (flat.map (collapse ≫ stdSimplex.δ (1 : Fin 3))) (hom_ext (by
    change (collapse ≫ stdSimplex.δ (1 : Fin 3)) ≫ collapse = collapse
    rw [Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.comp_id]))

private noncomputable def constantFamily {A B : MarkedSSetOver base} (f : A ⟶ B) :
    K ⟶ markedMapOver A B :=
  (markedMapOverEquiv A B K).symm
    ⟨fst A.left K ≫ f.left, by rw [Category.assoc, Over.w f]⟩

private noncomputable def composedFamily : K ⟶ markedMapOver X Y :=
  lift (constantFamily firstSection) (constantFamily retraction) ≫ markedMapOverComp X Y Y

-- The composite picks the second section of the triangle projection.
example :
    (markedMapOverEquiv X Y K composedFamily).1 =
      fst X.left K ≫ flat.map (stdSimplex.δ (1 : Fin 3)) ∧
    (markedMapOverEquiv X Y K composedFamily).1 ≫ Y.hom = fst X.left K ≫ X.hom := by
  refine ⟨?_, (markedMapOverEquiv X Y K composedFamily).2⟩
  rw [composedFamily, markedMapOverEquiv_comp_families, constantFamily, constantFamily,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only
  rw [lift_fst_assoc, Category.assoc]
  have h : firstSection.left ≫ retraction.left = flat.map (stdSimplex.δ (1 : Fin 3)) := by
    apply hom_ext
    change stdSimplex.δ (0 : Fin 3) ≫ (collapse ≫ stdSimplex.δ (1 : Fin 3)) =
      stdSimplex.δ (1 : Fin 3)
    rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  exact congrArg (fst X.left K ≫ ·) h

-- The second family comes from a nonidentity marked endomorphism over the base.
example : retraction ≠ 𝟙 Y := by
  intro h
  have he := congrArg (fun g : Y ⟶ Y ↦
    (stdSimplex.δ (0 : Fin 3) : base ⟶ triangle) ≫ g.left.hom) h
  change stdSimplex.δ (0 : Fin 3) ≫ (collapse ≫ stdSimplex.δ (1 : Fin 3)) =
    stdSimplex.δ (0 : Fin 3) ≫ 𝟙 triangle at he
  rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp, Category.comp_id] at he
  have hv := congrArg (fun e : base ⟶ triangle ↦ (SSet.yonedaEquiv e : triangle _⦋1⦌) 0) he
  exact absurd hv (by decide)

end HigherToposTheory.MarkedSSet
