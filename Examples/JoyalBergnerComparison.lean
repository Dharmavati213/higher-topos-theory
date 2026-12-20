module

import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.JoyalBergner
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

noncomputable section

private abbrev lastVertex := SSet.stdSimplex.δ.{0} (0 : Fin 2)
private abbrev firstVertex := SSet.stdSimplex.δ.{0} (1 : Fin 2)
private abbrev forwardInclusion := walkingSimplicialArrow.map lastVertex

-- The functor lifts against the object generator and is a Bergner weak
-- equivalence. Its actual forward hom misses vertex 0 of the target.
example : HasLiftingProperty objectGenerator forwardInclusion ∧
    bergnerWeakEquivalences forwardInclusion ∧
    ¬ HasLiftingProperty (walkingSimplicialArrow.map ∂Δ[0].ι) forwardInclusion := by
  refine ⟨(hasLiftingProperty_objectGenerator_iff _).2 ?_,
    walkingArrow_weakEquivalence _ (simplicialGeometricWeakEquivalences_stdSimplex lastVertex), ?_⟩
  · rintro (y | y)
    · exact ⟨.source, rfl⟩
    · exact ⟨.target, rfl⟩
  · intro h
    have hl := (hasLiftingProperty_walkingArrow_iff ∂Δ[0].ι forwardInclusion).1 h .source .target
    have hI : IsInitial (∂Δ[0] : SSet.{0}) :=
      Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm)
    let s : CommSq (hI.to Δ[0]) ∂Δ[0].ι lastVertex firstVertex := ⟨hI.hom_ext _ _⟩
    obtain ⟨d⟩ := (hl.sq_hasLift s).exists_lift
    have hRight : d.l ≫ stdSimplex.δ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) := d.fac_right
    have he := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
      stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hRight
    rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const] at he
    change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) at he
    exact (by decide : (1 : Fin 2) ≠ 0) (by simpa only [Equiv.apply_symm_apply] using he)

private abbrev projection :=
  CartesianMonoidalCategory.fst (Δ[1] : SSet.{0}) (nerve (Codiscrete Bool))

private theorem projection_rlp : bergnerGenerators.rlp (walkingSimplicialArrow.map projection) := by
  refine (bergnerGenerators_rlp_iff _).2 ⟨?_, ?_⟩
  · rintro (y | y)
    · exact ⟨.source, rfl⟩
    · exact ⟨.target, rfl⟩
  · rintro (x | x) (y | y)
    · change (monomorphisms SSet).rlp (𝟙 _)
      exact MorphismProperty.of_isIso _ _
    · rw [SSet.rlp_monomorphisms]
      exact trivialKanFibration_fst_nerveCodiscrete Δ[1] Bool
    · change (monomorphisms SSet).rlp (𝟙 _)
      exact MorphismProperty.of_isIso _ _
    · change (monomorphisms SSet).rlp (𝟙 _)
      exact MorphismProperty.of_isIso _ _

-- On the realized triangle, both equations hold in the original enriched
-- square with a projection whose forward hom has two labels over each vertex.
example {f : coherentRealization.obj (∂Δ[2] : SSet.{0}) ⟶ asSCat _}
    {g : coherentRealization.obj (Δ[2] : SSet.{0}) ⟶ asSCat Δ[1]}
    (s : CommSq f (coherentRealization.map ∂Δ[2].ι) (walkingSimplicialArrow.map projection) g) :
    ∃ l, coherentRealization.map ∂Δ[2].ι ≫ l = f ∧ l ≫ walkingSimplicialArrow.map projection = g := by
  have hl := realization_llp_of_mono (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι _ projection_rlp
  obtain ⟨d⟩ := (hl.sq_hasLift s).exists_lift
  exact ⟨d.l, d.fac_left, d.fac_right⟩

private abbrev middleHorn : SSet.{0} := Λ[2, 1]
private abbrev R := bergnerKanReplacement.obj (coherentRealization.obj middleHorn)

-- The original derived unit can start at a simplicial set lacking inner
-- horn fillers. The simplicial counit lands back in the very same locally Kan replacement.
example : letI := joyalModelCategory.{0}
    ¬ middleHorn.Quasicategory ∧
      weakEquivalences SSet.{0} (coherentRealizationAdjunction.unit.app middleHorn ≫
        simplicialNerveFunctor.map (cgEnrichmentAdjunction.unit.app (coherentRealization.obj middleHorn))) ∧
      bergnerWeakEquivalences (coherentRealizationAdjunction.counit.app R) :=
  ⟨not_quasicategory_horn_two_one, derivedUnit_weakEquivalence_singularRealization middleHorn,
    derivedCounit_weakEquivalence R⟩

open MonoidalCategory CartesianMonoidalCategory
open SimplicialCategoryFilteredHoms

private def collapseWalkingPoint :
    asSCat (Δ[0] : SSet.{0}) ⟶ SimplicialCategoryCoproduct.singleton where
  obj _ := PUnit.unit
  map _ _ := toUnit _
  map_id _ := isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := isTerminalTensorUnit.hom_ext _ _

private abbrev collapsingDiagram : Fin 2 ⥤ SmallSimplicialCategory.{0} :=
  ComposableArrows.mk₁ collapseWalkingPoint

private abbrev collapsingCocone := coconeOfDiagramTerminal (Fin.isTerminalLast 1) collapsingDiagram

-- The later stage identifies the two marked endpoints. The actual tail
-- hom cocone still computes the endomorphism space at the identified object.
example : ¬ Function.Injective (collapsingCocone.ι.app (0 : Fin 2)).obj ∧
    Nonempty (IsColimit (tailHomCocone collapsingCocone
      (i := (0 : Fin 2)) .source .target)) := by
  constructor
  · intro h
    have e := h (a₁ := .source) (a₂ := .target) rfl
    cases e
  · exact ⟨isColimitTailHomCocone collapsingCocone
      (colimitOfDiagramTerminal (Fin.isTerminalLast 1) collapsingDiagram)
      (i := (0 : Fin 2)) .source .target⟩

private abbrev forwardArrow : Arrow SmallSimplicialCategory.{0} := Arrow.mk forwardInclusion

private abbrev missedVertex :
    Arrow (degreeCat forwardArrow.right (op ⦋0⦌)) :=
  @Arrow.mk (degreeCat forwardArrow.right (op ⦋0⦌)) _ .source .target
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))

-- A weak-equivalence subarrow covers the vertex missed by the forward hom.
example : ∃ (B : Arrow SmallSimplicialCategory.{0}) (i : B ⟶ forwardArrow),
    bergnerWeakEquivalences B.hom ∧ IsSimplicialCategoryEmbedding i.left ∧
      IsSimplicialCategoryEmbedding i.right ∧
        ∃ t, (degreeArrows (op ⦋0⦌)).map i.right t = missedVertex := by
  have h := walkingArrow_weakEquivalence lastVertex
    (simplicialGeometricWeakEquivalences_stdSimplex lastVertex)
  obtain ⟨κ, _, _, _, _, hGen⟩ := bergnerWeakEquivalences_small_subarrow_presentations.{0}
  obtain ⟨J, _, _, p, hStages, _⟩ := hGen forwardArrow h
  let := isFiltered_of_isCardinalFiltered J κ
  let := preservesColimitsOfShape_degreeArrows (J := J) (op ⦋0⦌)
  let F := Arrow.rightFunc ⋙ degreeArrows (op ⦋0⦌)
  obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves F p.isColimit) missedVertex
  exact ⟨p.diag.obj j, p.ι.app j, (hStages j).1, (hStages j).2.1, (hStages j).2.2, t, ht⟩
