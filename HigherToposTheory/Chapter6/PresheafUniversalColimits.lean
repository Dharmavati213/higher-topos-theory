module

public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Universal colimits in space-valued presheaves

The Cartesian transformation criterion for universal colimits is tested by
evaluation at every original vertex. Small colimits in the original
space-valued functor quasicategory are pointwise, and evaluation preserves
pullbacks.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- Universality of small colimits in the printed spaces model implies
universality in the original space-valued functor quasicategory. -/
theorem hasSmallUniversalColimits_functorSpaces
    (S : SSet.{u+1}) (hSpaces : HasSmallUniversalColimits.{u+1,u} spaces.{u}) :
    HasSmallUniversalColimits.{u+1,u} ((ihom S).obj spaces.{u}) := by
  let C := (ihom S).obj spaces.{u}
  let : C.Quasicategory := functorSimplicialSet_quasicategory S spaces.{u}
  have hp : IsCartesianFibration (arrowEndpoint C 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2
      (presheaves.finiteLimits_functorSpace S inferInstance)
  intro K _
  have hColim {Y : SSet.{u+1}} (d : K ⟶ Y)
      (h : ∃ q : simplicialRightCone K ⟶ Y, simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q) :
      ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hc⟩ := h
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hc
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hp
    (fun d ↦ hColim d (exists_colimitDiagram_functorSpaces d))).2 ?_
  intro α hα hαCol
  apply (isColimitDiagram_functorSpaces_iff _).2
  intro s
  let v := evalAtVertex s spaces.{u}
  let β := α ≫ (ihom (Δ[1] : SSet.{u+1})).map v
  have hCol : IsColimitDiagram (β ≫ arrowEndpoint spaces.{u} 1) := by
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff _).1 hαCol s
  have hCart : IsCartesianTransformation β :=
    hα.postcomp_of_preservesPullbacks
      (fun c hc ↦ (presheaves.isLeftExact_value S s).isLimitDiagram_postcomp inferInstance hc)
  have hSrc := (hasUniversalColimitsOfShape_iff_cartesianTransformation (hSpaces K).1
    (fun d ↦ hColim d (exists_colimitDiagram_spaces d))).1 (hSpaces K) β hCart hCol
  rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 0 v,
    ← Category.assoc] at hSrc
  exact hSrc

/-- Universality on the original presheaf category at the universe bound of
its original Yoneda density cones. -/
theorem hasSmallUniversalColimits_printedPresheaves (A : SSet.{u})
    (hSpaces : HasSmallUniversalColimits.{u+1,u} spaces.{u}) :
    HasSmallUniversalColimits.{u+1,u} (printedPresheaves A) :=
  hasSmallUniversalColimits_functorSpaces _ hSpaces

open DisjointCoproductPullback in
set_option backward.isDefEq.respectTransparency false in
/-- The original space-valued functor quasicategory inherits disjoint
coproducts from spaces. Evaluation uses the same square at every vertex. -/
theorem hasDisjointCoproducts_functorSpaces (S : SSet.{u+1})
    (hSpaces : HasDisjointCoproducts spaces.{u}) : HasDisjointCoproducts ((ihom S).obj spaces.{u}) := by
  intro σ hCorner hPush
  let C := (ihom S).obj spaces.{u}
  let : C.Quasicategory := functorSimplicialSet_quasicategory S spaces.{u}
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u+1}) := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u+1}) := fun _ ↦ inferInstance
  apply limitDiagram_of_pointwise
  intro s
  let v := evalAtVertex s spaces.{u}
  have hVertex : upperLeftCorner (σ ≫ v) = v.app (op ⦋0⦌) (upperLeftCorner σ) := by
    rw [upperLeftCorner, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hI : IsInitial spaces.{u} (upperLeftCorner (σ ≫ v)) := by
    rw [hVertex, isInitial_iff_isColimitDiagram_empty, ← SSet.const_comp, ← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff (K := (⊥_ SSet.{u+1})) _).1
      ((isInitial_iff_isColimitDiagram_empty _).1 hCorner) s
  have hP : IsPushoutSquare (σ ≫ v) := by
    rw [IsPushoutSquare, ← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff _).1 hPush s
  have hL := hSpaces (σ ≫ v) hI hP
  rw [IsPullbackSquare, ← Category.assoc] at hL
  exact hL

end HigherToposTheory
