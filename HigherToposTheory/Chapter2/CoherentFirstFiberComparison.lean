module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
public import HigherToposTheory.Chapter2.PointBaseStraightening
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# The original first-fiber map of straightening

The source of the comparison is the Q-realization of the literal fiber over
the chosen vertex. The target is the forward Hom of the original enriched
relative cone at the original label. This is the map preceding
[HTT Proposition 2.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=105).
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor
    simplicialJoinInl_naturality simplicialJoinInr_naturality rightMappingCone
    rightMappingConeSource rightMappingConeTarget)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap homMap_comp)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
  (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (s : S _⦋0⦌)

local notation "v" => coherentRealizationObjectsIso
local notation "vertexOf" => vertex coherentRealization v

private abbrev fiber := pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
private abbrev fiberPoint : fiber p s ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
private abbrev joinLeg : coherentRealization.obj (simplicialJoin X Δ[0]) ⟶ coherentRelativeCone p φ :=
  pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))) (coherentRealization.map p ≫ φ)

private abbrev fiberJoin : simplicialJoin (fiber p s) Δ[0] ⟶ simplicialJoin X Δ[0] :=
  simplicialJoinBifunctor.map (pullback.fst p (SSet.const s) ×ₘ 𝟙 (Δ[0] : SSet.{u}))

local instance : PreservesColimits coherentRealization.{u} :=
  coherentRealizationAdjunction.leftAdjoint_preservesColimits

private abbrev fiberConeRealizationIso :
    pushout (coherentRealization.map (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u}))) (coherentRealization.map (fiberPoint p s)) ≅
      coherentRealization.obj (rightMappingCone (fiber p s)) :=
  PreservesPushout.iso coherentRealization (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u})) (fiberPoint p s)

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberCone_condition :
    coherentRealization.map (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u})) ≫ (coherentRealization.map (fiberJoin p s) ≫ joinLeg p φ) =
      coherentRealization.map (fiberPoint p s) ≫ (coherentRealization.map (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ φ ≫
        coherentRelativeConeBase p φ) := by
  have hJoin : simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u}) ≫ fiberJoin p s =
      pullback.fst p (SSet.const s) ≫ simplicialJoinInl X (Δ[0] : SSet.{u}) :=
    simplicialJoinInl_naturality _ _
  rw [← Category.assoc, ← coherentRealization.map_comp, hJoin, coherentRealization.map_comp, Category.assoc]
  change coherentRealization.map (pullback.fst p (SSet.const s)) ≫
    coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫ joinLeg p φ = _
  rw [show coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫ joinLeg p φ =
    (coherentRealization.map p ≫ φ) ≫ coherentRelativeConeBase p φ from pushout.condition]
  rw [Category.assoc, ← Category.assoc (coherentRealization.map (pullback.fst p (SSet.const s))), ← coherentRealization.map_comp,
    ← Category.assoc (coherentRealization.map (fiberPoint p s)), ← coherentRealization.map_comp, pullback.condition]
  exact congrArg (fun f ↦ coherentRealization.map (f ≫ (SSet.const s : Δ[0] ⟶ S)) ≫ φ ≫ coherentRelativeConeBase p φ)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The original marked map from the realized collapsed cone on the strict fiber to the
actual relative enriched cone. -/
def coherentFirstFiberConeMap :
    coherentRealization.obj (rightMappingCone (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) ⟶ coherentRelativeCone p φ :=
  (fiberConeRealizationIso p s).inv ≫
    pushout.desc (coherentRealization.map (fiberJoin p s) ≫ joinLeg p φ)
      (coherentRealization.map (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ φ ≫ coherentRelativeConeBase p φ)
      (firstFiberCone_condition p φ s)

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberCone_free :
    coherentRealization.map (pushout.inl (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u})) (fiberPoint p s)) ≫
      coherentFirstFiberConeMap p φ s = coherentRealization.map (fiberJoin p s) ≫ joinLeg p φ := by
  unfold coherentFirstFiberConeMap
  rw [← Category.assoc, PreservesPushout.inl_iso_inv, pushout.inl_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberCone_point :
    coherentRealization.map (rightMappingConeSource (fiber p s)) ≫ coherentFirstFiberConeMap p φ s =
      coherentRealization.map (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ φ ≫ coherentRelativeConeBase p φ := by
  change coherentRealization.map (pushout.inr (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u}))
    (fiberPoint p s)) ≫ coherentFirstFiberConeMap p φ s = _
  unfold coherentFirstFiberConeMap
  rw [← Category.assoc, PreservesPushout.inr_iso_inv, pushout.inr_desc]

private abbrev pointVertex : coherentRealization.obj (Δ[0] : SSet.{u}) := vertexOf (SSet.yonedaEquiv (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
private theorem realized_point (f : (Δ[0] : SSet.{u}) ⟶ S) :
    (coherentRealization.map f).obj pointVertex = vertexOf (SSet.yonedaEquiv f) := by
  exact (vertex_map coherentRealization v f _).trans (congrArg (fun x : S _⦋0⦌ ↦ vertexOf x) (by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]))

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberCone_source :
    (coherentFirstFiberConeMap p φ s).obj (vertexOf (pointBaseSource (fiber p s))) =
      (coherentRelativeConeBase p φ).obj (coherentUnstraighteningLabel φ s) := by
  let j := rightMappingConeSource (fiber p s)
  have h := congrArg (fun k : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ coherentRelativeCone p φ ↦ k.obj pointVertex)
    (firstFiberCone_point p φ s)
  change (coherentFirstFiberConeMap p φ s).obj ((coherentRealization.map j).obj pointVertex) =
    (coherentRelativeConeBase p φ).obj (φ.obj ((coherentRealization.map (SSet.const s : Δ[0] ⟶ S)).obj pointVertex)) at h
  rw [realized_point, realized_point, SSet.yonedaEquiv_const] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberCone_target :
    (coherentFirstFiberConeMap p φ s).obj (vertexOf (pointBaseTarget (fiber p s))) =
      coherentRelativeConeApex p φ := by
  let j := rightMappingConeTarget (fiber p s)
  have hj : coherentRealization.map j ≫ coherentFirstFiberConeMap p φ s =
      coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u})) ≫ joinLeg p φ := by
    change coherentRealization.map (simplicialJoinInr (fiber p s) (Δ[0] : SSet.{u}) ≫ pushout.inl _ _) ≫
      coherentFirstFiberConeMap p φ s = _
    rw [coherentRealization.map_comp, Category.assoc]
    refine (congrArg (coherentRealization.map (simplicialJoinInr (fiber p s) (Δ[0] : SSet.{u})) ≫ ·)
      (firstFiberCone_free p φ s)).trans ?_
    rw [← Category.assoc, ← coherentRealization.map_comp, simplicialJoinInr_naturality, Category.id_comp]
  have h := congrArg (fun k : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ coherentRelativeCone p φ ↦ k.obj pointVertex) hj
  change (coherentFirstFiberConeMap p φ s).obj ((coherentRealization.map j).obj pointVertex) =
    (joinLeg p φ).obj ((coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u}))).obj pointVertex) at h
  rw [realized_point, realized_point] at h
  exact h

/-- The map from the Q-realization of the original vertex fiber to the actual straightening
value at the original label, with the original two marks. -/
def coherentFirstFiberComparison :
    rightMappingRealization.obj (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) ⟶
      (coherentStraighteningPresheaf p φ).value (coherentUnstraighteningLabel φ s) :=
  pointBaseStraighteningComparison (fiber p s) ≫ homMap (coherentFirstFiberConeMap p φ s)
    (firstFiberCone_source p φ s) (firstFiberCone_target p φ s)

end
end HigherToposTheory
