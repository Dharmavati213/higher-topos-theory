module

public import HigherToposTheory.Chapter2.PointBaseStraightening
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter5.CollapsedInitialBoundary
public import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter5.CollapsedInitialBoundary

/-!
# The marked cone of the collapsed initial boundary

In the forward direction of [HTT Proposition 5.3.1.15, p. 384](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402),
the initial face of ∂Δ[n+2] collapses to the source and the last vertex survives as
the target. The resulting coherent simplicial Hom is the Q-realization of
∂Δ[n+1], with its geometric weak equivalence to that simplicial boundary.

The proof of `joinApex_eq_boundaryLastVertex` adapts Keima Akasaka's
[`suffixBoundary_apex`](https://github.com/higher-category-formalization/lean-formalizations/blob/394e2a4cca171d2dabb969831189627347a2c942/LeanFormalizations/Quasicategories/RightExactInitialVertices.lean#L70-L83)
from lean-formalizations under Apache-2.0. See `LICENSES/lean-formalizations-Apache-2.0.txt`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CollapsedInitialBoundary

noncomputable section

/-- The cone on the preceding boundary, included into the boundary and then
mapped to the quotient. -/
abbrev joinMap (n : ℕ) :
    LeanFormalizations.Quasicategories.simplicialJoin (∂Δ[n + 1] : SSet.{u}) Δ[0] ⟶ simplicialSet n :=
  suffixPointJoinBoundaryToBoundary n ≫ boundaryMap n

private theorem baseToBoundary_eq_initialFace (n : ℕ) :
    suffixPointJoinBaseToBoundary.{u} n = initialFace n := by
  apply (cancel_mono (SSet.boundary (n + 2)).ι).1
  rw [suffixPointJoinBaseToBoundary_ι, SSet.boundary.ι_ι]

private theorem joinMap_isPushout (n : ℕ) :
    IsPushout (LeanFormalizations.Quasicategories.simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0])
      (stdSimplex.isTerminalObj₀.from _) (joinMap n) (pointMap n) := by
  have h := suffixPointJoinBoundary_isPushout.{u} n
  rw [baseToBoundary_eq_initialFace] at h
  have hp := h.paste_vert (isPushout.{u} n)
  rwa [stdSimplex.isTerminalObj₀.hom_ext ((SSet.boundary (n + 1)).ι ≫ collapse n)
    (stdSimplex.isTerminalObj₀.from _)] at hp

/-- The actual quotient is the right cone with the preceding boundary
collapsed to the source. -/
def coneIso (n : ℕ) : rightMappingCone (∂Δ[n + 1] : SSet.{u}) ≅ simplicialSet n :=
  (IsPushout.of_hasPushout _ _).isoIsPushout _ _ (joinMap_isPushout n)

/-- On the original join, the isomorphism uses its inclusion into the
boundary followed by the actual quotient map. -/
@[reassoc]
theorem inl_coneIso_hom (n : ℕ) :
    pushout.inl (LeanFormalizations.Quasicategories.simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0])
      (stdSimplex.isTerminalObj₀.from _) ≫ (coneIso n).hom = joinMap n :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

/-- The cone's source is the point that replaced the initial face. -/
@[reassoc]
theorem source_coneIso_hom (n : ℕ) :
    rightMappingConeSource (∂Δ[n + 1] : SSet.{u}) ≫ (coneIso n).hom = pointMap n :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

private theorem joinApex_eq_boundaryLastVertex (n : ℕ) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫
      suffixPointJoinBoundaryToBoundary n =
      SSet.const ((boundaryVertexEquiv.{u} n).symm (Fin.last (n + 2))) := by
  apply (cancel_mono (SSet.boundary (n + 2)).ι).1
  rw [Category.assoc, suffixPointJoinBoundaryToBoundary_ι, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.const_comp, SSet.yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  change (AugmentedSimplexCategory.inr' ⦋n + 1⦌ ⦋0⦌).toOrderHom i = Fin.last (n + 2)
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext
  simp

/-- The right cone point maps to the image of the actual last vertex of
the boundary. -/
@[reassoc]
theorem target_coneIso_hom (n : ℕ) :
    rightMappingConeTarget (∂Δ[n + 1] : SSet.{u}) ≫ (coneIso n).hom =
      SSet.const (lastVertex n) := by
  rw [rightMappingConeTarget, Category.assoc, inl_coneIso_hom, joinMap,
    ← Category.assoc, joinApex_eq_boundaryLastVertex, SSet.const_comp]
  rfl

/-- The collapsed source mark in degree zero. -/
theorem coneIso_hom_source (n : ℕ) :
    (coneIso.{u} n).hom.app (op ⦋0⦌) (pointBaseSource (∂Δ[n + 1])) = collapsedVertex n := by
  rw [pointBaseSource, ← SSet.yonedaEquiv_comp, source_coneIso_hom]
  exact pointMap_app_vertex _ _

/-- The surviving target mark in degree zero. -/
theorem coneIso_hom_target (n : ℕ) :
    (coneIso.{u} n).hom.app (op ⦋0⦌) (pointBaseTarget (∂Δ[n + 1])) = lastVertex n := by
  rw [pointBaseTarget, ← SSet.yonedaEquiv_comp, target_coneIso_hom, SSet.yonedaEquiv_const]

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

/-- The actual coherent simplicial Hom from the collapsed source to the
last vertex. -/
abbrev forwardHom (n : ℕ) : SSet.{u} :=
  realizedHom R v (collapsedVertex n) (lastVertex n)

private def coneHomIso (n : ℕ) :
    pointBaseStraightening (∂Δ[n + 1] : SSet.{u}) ≅ forwardHom n where
  hom := realizedHomMap R v (coneIso n).hom (coneIso_hom_source n) (coneIso_hom_target n)
  inv := realizedHomMap R v (coneIso n).inv
    (by rw [← coneIso_hom_source n, ← NatTrans.comp_app_apply, Iso.hom_inv_id]; rfl)
    (by rw [← coneIso_hom_target n, ← NatTrans.comp_app_apply, Iso.hom_inv_id]; rfl)
  hom_inv_id := by
    exact (realizedHomMap_comp R v (coneIso n).hom_inv_id _ _ _ _ rfl rfl).trans
      (realizedHomMap_id R v rfl _ _)
  inv_hom_id := by
    exact (realizedHomMap_comp R v (coneIso n).inv_hom_id _ _ _ _ rfl rfl).trans
      (realizedHomMap_id R v rfl _ _)

/-- The coherent Hom between the actual ordered marks is the mounted Q-realization. -/
def forwardHomIso (n : ℕ) :
    forwardHom.{u} n ≅ rightMappingRealization.obj (∂Δ[n + 1]) :=
  ((pointBaseStraighteningIso _) ≪≫ coneHomIso n).symm

/-- The map from Q is the original point-base comparison followed by
the actual enriched Hom map of the marked cone isomorphism. -/
theorem forwardHomIso_inv (n : ℕ) :
    (forwardHomIso.{u} n).inv = pointBaseStraighteningComparison (∂Δ[n + 1]) ≫
      realizedHomMap R v (coneIso n).hom (coneIso_hom_source n) (coneIso_hom_target n) := by
  change (pointBaseStraighteningIso _).hom ≫ (coneHomIso n).hom = _
  exact congrArg (fun f => f ≫ (coneHomIso n).hom) (pointBaseStraighteningIso_hom _)

/-- The geometric projection from the actual forward Hom to the preceding
simplicial boundary. -/
def sphereProjection (n : ℕ) : forwardHom.{u} n ⟶ ∂Δ[n + 1] :=
  (forwardHomIso n).hom ≫ coherentRightMappingProjection.app _

/-- Under the marked identification with Q, this is the mounted
geometric projection itself. -/
@[reassoc]
theorem forwardHomIso_inv_sphereProjection (n : ℕ) :
    (forwardHomIso.{u} n).inv ≫ sphereProjection n = coherentRightMappingProjection.app _ := by
  rw [sphereProjection, Iso.inv_hom_id_assoc]

/-- The actual projection to the standard simplicial sphere is a geometric
weak equivalence. -/
theorem sphereProjection_geometricWeakEquivalence (n : ℕ) :
    simplicialGeometricWeakEquivalences (sphereProjection.{u} n) :=
  (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
    (forwardHomIso n).hom _).2 (coherentRightMappingProjection_geometricWeakEquivalence _)

end

end HigherToposTheory.CollapsedInitialBoundary
