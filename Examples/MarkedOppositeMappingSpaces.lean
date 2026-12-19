module

import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace MarkedOppositeMappingSpacesExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.δ 1

private abbrev Source := MarkedSSetOver.mk (flat.obj Δ[0]) endpoint
private abbrev Base := MarkedSSetOver.mk (flat.obj I) (𝟙 I)
private abbrev Target := MarkedSSetOver.mk (sharp.obj (I ⊗ I)) (fst I I)

private def vertexInclusion : Source ⟶ Base :=
  Over.homMk (flat.map endpoint) (hom_ext (Category.comp_id _))

private def transpose : flat.obj I ⊗ Base.left ⟶ Target.left :=
  (sharpHomEquiv _ _).symm (lift (snd I I) (fst I I))

private def family : I ⟶ (flatMapOver Base Target : SSet.{0}) :=
  (flatMapOverEquiv I Base Target).symm ⟨transpose, hom_ext (by
    change lift (snd I I) (fst I I) ≫ fst I I = snd I I ≫ 𝟙 I
    rw [lift_fst, Category.comp_id])⟩

-- Restricting to the vertex in the base keeps the second coordinate varying
-- with the parameter. The opposite square compares these actual restrictions.
example :
    (flatMapOverEquiv I Source Target (family ≫ flatMapOverPrecomp vertexInclusion Target)).1.hom ≫
        snd I I = fst I (Δ[0] : SSet.{0}) ∧
    SSet.opFunctor.map family ≫ SSet.opFunctor.map (flatMapOverPrecomp vertexInclusion Target) ≫
        (flatMapOverOppositeIso Source Target).hom =
      SSet.opFunctor.map family ≫ (flatMapOverOppositeIso Base Target).hom ≫
        flatMapOverPrecomp ((oppositeOver I).map vertexInclusion) ((oppositeOver I).obj Target) := by
  constructor
  · rw [flatMapOverEquiv_comp_precomp]
    have hTranspose : (flatMapOverEquiv I Base Target family).1 = transpose := by
      rw [family, Equiv.apply_symm_apply]
    rw [hTranspose, comp_hom, Category.assoc, whiskerLeft_hom]
    change (I ◁ endpoint) ≫ lift (snd I I) (fst I I) ≫ snd I I = fst I Δ[0]
    rw [lift_snd, whiskerLeft_fst]
  · rw [flatMapOverOppositeIso_precomp]

end

end MarkedOppositeMappingSpacesExamples
