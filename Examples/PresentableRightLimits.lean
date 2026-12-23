module

import HigherToposTheory.Chapter5.PresentableRightLimits
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Examples for limits in `Pr^R` (HTT Theorem 5.5.3.18)

1. **Negative control for edge-determined subcomplexes.** The boundary `∂Δ[2] ⊆ Δ[2]` contains
   every edge of `Δ[2]` but not its nondegenerate 2-simplex, so it is not determined by its edges.
   In contrast, `Pr^R ⊆ Ĉat∞` is determined by its edges (`isEdgeDeterminedSubcomplex_prR`), so a
   2-simplex of `Ĉat∞` whose three edges are morphisms of `Pr^R` is a 2-simplex of `Pr^R`.
2. **Edges of a join.** In `Δ[0] ⋆ Δ[1]`, the edge from the cone point to the vertex `1` of the
   base is the join of the cone point with that vertex, as in the third case of
   `simplicialJoin_edge_cases`.
3. **Evaluation at a cone point.** For the identity Cartesian fibration of the right cone
   `Δ[1]^▷`, evaluation of Cartesian sections at the cone point is a trivial Kan fibration,
   as for the cone legs in the proof of HTT Theorem 5.5.3.18.
4. **The conditional theorem.** Under the hypotheses of
   `prR_admitsSmallLimits_and_preservesSmallLimits`, every small diagram in `Pr^R` has a limit cone in `Pr^R` whose image in `Ĉat∞` is a limit cone.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.Examples

/-- The boundary of `Δ[2]` contains every edge of `Δ[2]` but not its nondegenerate 2-simplex. -/
theorem not_isEdgeDeterminedSubcomplex_boundary_two :
    ¬ IsEdgeDeterminedSubcomplex (boundary.{u} 2) := by
  intro h
  apply stdSimplex.notMem_boundary.{u} 2
  apply h
  intro θ
  rw [boundary_obj_eq_univ 1 2]
  trivial

/-- A 2-simplex of `Ĉat∞` whose three edges are morphisms of `Pr^R` belongs to `Pr^R`. -/
example (σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hσ : ∀ θ : ⦋1⦌ ⟶ ⦋2⦌, SSet.yonedaEquiv (stdSimplex.map θ ≫ σ) ∈ prR.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv σ ∈ prR.{u}.obj (op ⦋2⦌) := by
  apply isEdgeDeterminedSubcomplex_prR
  intro θ
  have h := hσ θ
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map] at h
  rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
  exact h

/-- The edge of `Δ[0] ⋆ Δ[1]` from the cone point to the vertex `1` of the base. -/
noncomputable def coneLegToOne : (simplicialJoin (Δ[0] : SSet.{u}) Δ[1]) _⦋1⦌ :=
  SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      SSet.const (stdSimplex.obj₀Equiv.symm 1)))

/-- `coneLegToOne` is the join of two vertices. -/
example : ∃ (x : (Δ[0] : SSet.{u}) _⦋0⦌) (y : (Δ[1] : SSet.{u}) _⦋0⦌),
    coneLegToOne.{u} ∈ Set.range ((simplicialJoinBifunctor.map
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ×ₘ
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).app (op ⦋1⦌)) := by
  refine ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
    SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv, ?_⟩
  have hx : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := by
    ext
  rw [hx]
  exact (SSet.yonedaEquiv_comp _ _).symm

/-- Evaluation of Cartesian sections of the identity of `Δ[1]^▷` at the cone point is a trivial
Kan fibration. -/
example : trivialKanFibrations
    (cartesianSectionsEvaluation
      (𝟙 (simplicialRightCone (Δ[1] : SSet.{u})))
      (simplicialRightConeVertex (Δ[1] : SSet.{u}))) := by
  refine trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne _
    (isCartesianFibration_of_isIso _) _ ?_
  have hb : SSet.const (simplicialRightConeVertex (Δ[1] : SSet.{u})) =
      simplicialRightConePoint.app (Δ[1] : SSet.{u}) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  rw [hb]
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
    (isRightAnodyne_simplicialRightConePoint _)

/-- Under the hypotheses of the conditional HTT Theorem 5.5.3.18, every small diagram in `Pr^R`
has a limit in `Pr^R` which is also a limit in `Ĉat∞`. -/
example (hLim : LargeCatInfinityAdmitsSmallLimits.{u})
    (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u})
    (h547 : AdjointFunctorsAccessible.{u}) (h552 : PresentableAdmitsSmallLimits.{u})
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ (prR.{u} : SSet.{u + 2})) :
    ∃ q : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}),
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q ∧
        IsLimitDiagram (q ≫ prR.{u}.ι) := by
  obtain ⟨hAdm, hPres⟩ := prR_admitsSmallLimits_and_preservesSmallLimits hLim h3 h17 h547 h552
  obtain ⟨q, hq, hlim⟩ := hAdm d
  exact ⟨q, hq, hlim, hPres q hlim⟩

end HigherToposTheory.Examples
