module

import HigherToposTheory.Chapter2.StandardHornBoundaryJoin
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory MorphismProperty
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{2})
private abbrev Total := Interval ⊗ SSet.coherentIso
private abbrev projection : Total ⟶ Interval := CartesianMonoidalCategory.fst _ _

private def leftVertex : ObjectProperty Interval.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) = 0

private abbrev includeLeftVertex := (fullSubcategory Interval leftVertex).ι

private def labeled {K : SSet.{2}} (g : K ⟶ Interval) : K ⟶ Total :=
  CartesianMonoidalCategory.lift g (SSet.const SSet.coherentIso.x₀)

private theorem projection_lifts : (monomorphisms SSet.{2}).rlp projection :=
  SSet.coherentIso.rlp_cylinder_fst Interval

private theorem projection_isRelativeColimit {K : SSet.{2}} (c : simplicialJoin K Δ[0] ⟶ Total) :
    HigherToposTheory.IsRelativeColimitDiagram projection c := by
  have hp : trivialKanFibrations projection := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact projection_lifts
  exact isRelativeColimitDiagram_of_trivialKanFibrations hp c

private theorem labeled_pointwise :
    IsPointwiseRelativeLeftKanExtension leftVertex (includeLeftVertex ≫ labeled (𝟙 Interval))
      projection (𝟙 Interval) (labeled (𝟙 Interval)) := by
  refine ⟨rfl, CartesianMonoidalCategory.lift_fst _ _, fun _ ↦ ?_⟩
  exact (isRelativeColimitDiagram_iff_rlp _ _).2
    ((isRelativeColimitDiagram_iff_shared _ _).1 (projection_isRelativeColimit _))

private abbrev collapseLastTwo : (Δ[2] : SSet.{2}) ⟶ Interval :=
  SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private def cone : simplicialJoin Interval (Δ[0] : SSet.{2}) ⟶ Total :=
  labeled ((standardHornBoundaryJoinIso 0 0).hom ≫ collapseLastTwo)

private theorem cone_prefix : simplicialJoinInl Interval Δ[0] ≫ cone = labeled (𝟙 Interval) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cone, labeled, Category.assoc, CartesianMonoidalCategory.lift_fst,
      ← Category.assoc (simplicialJoinInl Interval Δ[0]), standardHornBoundaryJoinIso_firstEdge,
      collapseLastTwo, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_id]
    exact congrArg SSet.stdSimplex.map (by decide)
  · simp only [cone, labeled, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]

-- The source includes one endpoint of a nonterminal interval. The completed diagram
-- projects to the whole interval, and the prescribed cone repeats its last vertex.
example : trivialKanFibrations
    (simplicialUndercategoryRelativeComparison includeLeftVertex (labeled (𝟙 Interval)) projection) ∧
    IsRelativeColimit projection (simplicialJoinBifunctor.map (includeLeftVertex ×ₘ 𝟙 Δ[0]) ≫ cone) ∧
    IsRelativeColimit projection cone := by
  let : SSet.InnerFibration projection := (SSet.innerFibration_iff projection).2
    (fun _ _ j hj ↦ projection_lifts j (SSet.innerHornInclusions_le_monomorphisms _ hj))
  let : Total.Quasicategory := SSet.quasicategory_of_innerFibration projection
  have hfull : IsRelativeColimit projection cone := by
    simpa only [IsRelativeColimit, HigherToposTheory.IsRelativeColimitDiagram] using
      projection_isRelativeColimit cone
  have h := isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension labeled_pointwise cone cone_prefix
  exact ⟨trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension labeled_pointwise,
    h.mp hfull, h.mpr (h.mp hfull)⟩

end

end HigherToposTheory.PointwiseKanExtension.Examples
