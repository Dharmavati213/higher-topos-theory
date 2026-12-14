/-
Copyright (c) 2026 The lean-formalizations contributors.
The relative-cone fiber-lift argument adapts Keima Akasaka's
LeanFormalizations/Quasicategories/StraighteningFactor.lean at
5121dc9519a4692d0391f4803fe184adc901a19d.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
public import HigherToposTheory.Chapter2.PointBaseStraightening
import all HigherToposTheory.Chapter2.RightMappingComparison
import all HigherToposTheory.Chapter2.RightMappingSpaces
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# The original first-fiber map of straightening

The source of the comparison is the Q-realization of the literal fiber over
the chosen vertex. The target is the forward Hom of the original enriched
relative cone at the original label. This is the map preceding
[HTT Proposition 2.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=105).
Its composite with a diagram map is the Q-adjunct of the induced map on
strict fibers. At the identity labeling functor it is the original marked
first factor in [HTT Proposition 2.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106).
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor
    simplicialJoinInl_naturality simplicialJoinInr_naturality rightMappingCone
    rightMappingConeSource rightMappingConeTarget rightMappingConeDescEquiv_inl rightMappingSpaceConeEquiv)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap homMap_comp realizedHomMap)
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


section Probe

variable {D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (a : D)

private abbrev nerveLabel : (simplicialNerveFunctor.obj D) _⦋0⦌ :=
  (coherentNerveVertexEquiv D).symm (coherentUnstraighteningLabel (φ ≫ i) s)

private abbrev nerveApex : (simplicialNerveFunctor.obj D) _⦋0⦌ :=
  (coherentNerveVertexEquiv D).symm a

/-- The induced map of literal fibers, obtained by pulling the actual slice map
back along the chosen vertex. -/
abbrev coherentFirstFiberMap {P Q : Over S} (m : P ⟶ Q) :
    pullback P.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⟶
      pullback Q.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) :=
  ((Over.pullback (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).map m).left

private theorem firstFiberMap_fst {P Q : Over S} (m : P ⟶ Q) :
    coherentFirstFiberMap s m ≫ pullback.fst Q.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) =
      pullback.fst P.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ m.left :=
  pullback.lift_fst _ _ _

private abbrev firstFiberRightMappingProbe (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :
    fiber p s ⟶ rightMappingSpace (nerveLabel φ s i) (nerveApex a) :=
  coherentFirstFiberMap s m ≫ (coherentUnstraighteningFiberRightMappingIso (φ ≫ i) a s).hom

private abbrev firstFiberNerveProbe (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :=
  rightMappingSpaceConeEquiv (fiber p s) (nerveLabel φ s i) (nerveApex a)
    (firstFiberRightMappingProbe p φ s i a m ≫ (rightMappingSpaceIso (nerveLabel φ s i) (nerveApex a)).hom)

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberNerveProbe_free (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :
    pushout.inl (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u})) (fiberPoint p s) ≫
      (firstFiberNerveProbe p φ s i a m).val =
      fiberJoin p s ≫ (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) X
        (m.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv S D) (φ ≫ i)))).val := by
  let T := fiber p s
  let x := nerveLabel φ s i
  let y := nerveApex a
  let q := firstFiberRightMappingProbe p φ s i a m
  refine (rightMappingConeDescEquiv_inl T x y _).trans
    ((rightMappingSpaceIso_probe x y q).trans ?_)
  change (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (fiber p s)
    ((coherentFirstFiberMap s m ≫ (coherentUnstraighteningFiberRightMappingIso (φ ≫ i) a s).hom) ≫
      pullback.fst _ _)).val = _
  rw [Category.assoc, coherentUnstraighteningFiber_restriction, ← Category.assoc (coherentFirstFiberMap s m),
    firstFiberMap_fst, Category.assoc, simplicialOvercategoryHomEquiv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem firstFiberNerveProbe_transpose (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :
    (coherentRealizationAdjunction.homEquiv _ D).symm (firstFiberNerveProbe p φ s i a m).val =
      coherentFirstFiberConeMap p φ s ≫ (coherentUnstraighteningHomEquiv p φ i a m).val := by
  let T := fiber p s
  let g := (coherentUnstraighteningHomEquiv p φ i a m).val
  let P := firstFiberNerveProbe p φ s i a m
  apply (cancel_epi (fiberConeRealizationIso p s).hom).1
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, PreservesPushout.inl_iso_hom]
    let j := pushout.inl (simplicialJoinInl T (Δ[0] : SSet.{u})) (fiberPoint p s)
    let W := (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) X
      (m.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv S D) (φ ≫ i)))).val
    have hg : joinLeg p φ ≫ g = (coherentRealizationAdjunction.homEquiv _ D).symm W :=
      coherentUnstraighteningHomEquiv_coneLeg p φ i a m
    change coherentRealization.map j ≫ (coherentRealizationAdjunction.homEquiv _ D).symm P.val =
      coherentRealization.map j ≫ (coherentFirstFiberConeMap p φ s ≫ g)
    calc
      _ = (coherentRealizationAdjunction.homEquiv _ D).symm (j ≫ P.val) :=
        (coherentRealizationAdjunction.homEquiv_naturality_left_symm j P.val).symm
      _ = (coherentRealizationAdjunction.homEquiv _ D).symm (fiberJoin p s ≫ W) :=
        congrArg (coherentRealizationAdjunction.homEquiv _ D).symm (firstFiberNerveProbe_free p φ s i a m)
      _ = coherentRealization.map (fiberJoin p s) ≫ (joinLeg p φ ≫ g) :=
        (coherentRealizationAdjunction.homEquiv_naturality_left_symm (fiberJoin p s) W).trans
          (congrArg (coherentRealization.map (fiberJoin p s) ≫ ·) hg.symm)
      _ = _ := by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ g) (firstFiberCone_free p φ s).symm
  · rw [← Category.assoc, ← Category.assoc, PreservesPushout.inr_iso_hom]
    change coherentRealization.map (rightMappingConeSource T) ≫
        (coherentRealizationAdjunction.homEquiv _ D).symm P.val =
      coherentRealization.map (rightMappingConeSource T) ≫ coherentFirstFiberConeMap p φ s ≫ g
    rw [← coherentRealizationAdjunction.homEquiv_naturality_left_symm, P.property.1,
      ← Category.assoc, firstFiberCone_point, Category.assoc, Category.assoc]
    have hg : coherentRelativeConeBase p φ ≫ g = i := (coherentUnstraighteningHomEquiv p φ i a m).property.1
    rw [hg]
    calc
      _ = (coherentRealizationAdjunction.homEquiv _ D).symm
          ((SSet.const s : Δ[0] ⟶ S) ≫ (coherentRealizationAdjunction.homEquiv S D) (φ ≫ i)) :=
        congrArg (coherentRealizationAdjunction.homEquiv _ D).symm (coherentTranspose_point (φ ≫ i) s).symm
      _ = _ :=
        (coherentRealizationAdjunction.homEquiv_naturality_left_symm (SSet.const s)
          ((coherentRealizationAdjunction.homEquiv S D) (φ ≫ i))).trans
            (congrArg (coherentRealization.map (SSet.const s) ≫ ·) (Equiv.symm_apply_apply _ _))


set_option backward.isDefEq.respectTransparency false in
/-- For a specified old-base map and apex, the Q-adjunct of the map of strict fibers
reads the original marked cone map after the first-fiber comparison. -/
theorem coherentFirstFiberComparison_specifiedMate
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :
    let g := coherentUnstraighteningHomEquiv p φ i a m
    (coherentRightMappingAdjunction.homEquiv _ _).symm
      (coherentFirstFiberMap s m ≫ (coherentUnstraighteningFiberIso (φ ≫ i) a s).hom) =
        coherentFirstFiberComparison p φ s ≫
          homMap g.val (congrArg (fun k : B ⟶ D ↦ k.obj (coherentUnstraighteningLabel φ s)) g.property.1)
            g.property.2 := by
  let g := coherentUnstraighteningHomEquiv p φ i a m
  let e := coherentFirstFiberConeMap p φ s
  let he := firstFiberCone_source p φ s
  let he' := firstFiberCone_target p φ s
  let hg := congrArg (fun k : B ⟶ D ↦ k.obj (coherentUnstraighteningLabel φ s)) g.property.1
  let H := e ≫ g.val
  have hsrc : H.obj (vertexOf (pointBaseSource (fiber p s))) = coherentUnstraighteningLabel (φ ≫ i) s :=
    (congrArg g.val.obj he).trans hg
  have htgt : H.obj (vertexOf (pointBaseTarget (fiber p s))) = a :=
    (congrArg g.val.obj he').trans g.property.2
  have hcomp := homMap_comp (F := e) (G := g.val) (H := H) rfl he he' hg g.property.2 hsrc htgt
  change (coherentRightMappingAdjunction.homEquiv _ _).symm
    (coherentFirstFiberMap s m ≫ (coherentUnstraighteningFiberIso (φ ≫ i) a s).hom) =
      (pointBaseStraighteningComparison (fiber p s) ≫ homMap e he he') ≫ homMap g.val hg g.property.2
  rw [coherentUnstraighteningFiberIso_hom, ← Category.assoc]
  exact (pointBaseStrictProbeAdjunct (fiber p s) (coherentUnstraighteningLabel (φ ≫ i) s) a
    (firstFiberRightMappingProbe p φ s i a m) H (firstFiberNerveProbe_transpose p φ s i a m) hsrc htgt).trans
      (congrArg (pointBaseStraighteningComparison (fiber p s) ≫ ·) hcomp.symm)

end Probe

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a map into actual unstraightening to the original vertex fiber and taking
its Q-adjunct gives the first-fiber comparison followed by the original component of
the adjoint enriched transformation. -/
theorem coherentFirstFiberComparison_mate (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F) :
    (coherentRightMappingAdjunction.homEquiv _ _).symm
      (coherentFirstFiberMap s m ≫ (coherentUnstraighteningFunctorFiberIso φ F s).hom) =
      coherentFirstFiberComparison p φ s ≫ SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m)
        (coherentUnstraighteningLabel φ s) := by
  rw [coherentStraighteningAdjunction_homEquiv_symm, coherentStraighteningHomEquiv_mk_component]
  let i := SimplicialPresheaf.Correspondence.inclusion F.presheaf
  let a := SimplicialPresheaf.Correspondence.apex F.presheaf
  change (coherentRightMappingAdjunction.homEquiv _ (coherentUnstraighteningLabel (φ ≫ i) s ⟶[SSet.{u}] a)).symm
    (coherentFirstFiberMap s m ≫ (coherentUnstraighteningFiberIso (φ ≫ i) a s).hom) = _
  exact coherentFirstFiberComparison_specifiedMate p φ s i a m

/-- The map obtained on strict fibers from the adjoint of an enriched transformation
has the original composite as its Q-adjunct, as used in HTT Proposition 2.2.3.15. -/
theorem coherentFirstFiberComparison_comp (F : SimplicialPresheafDiagram B)
    (α : (coherentStraighteningFunctor φ).obj (Over.mk p) ⟶ F) :
    (coherentRightMappingAdjunction.homEquiv _ _).symm
      (coherentFirstFiberMap s ((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F α) ≫
        (coherentUnstraighteningFunctorFiberIso φ F s).hom) =
      coherentFirstFiberComparison p φ s ≫ SimplicialPresheafDiagram.component α
        (coherentUnstraighteningLabel φ s) := by
  rw [coherentFirstFiberComparison_mate, Equiv.symm_apply_apply]





section IdentityBase

local notation "identityBase" => 𝟙 (coherentRealization.obj S)

/-- The simplicial cone attached along the original map, before coherent realization. -/
abbrev simplicialRelativeRightCone :=
  pushout (simplicialJoinInl X (Δ[0] : SSet.{u})) p

/-- The free join leg of the original simplicial relative cone. -/
abbrev simplicialRelativeJoinLeg :
    simplicialJoin X (Δ[0] : SSet.{u}) ⟶ simplicialRelativeRightCone p := pushout.inl _ _

/-- The original base vertex viewed in the attached simplicial cone. -/
abbrev simplicialRelativeRightConeLabel : (simplicialRelativeRightCone p) _⦋0⦌ :=
  (pushout.inr (simplicialJoinInl X (Δ[0] : SSet.{u})) p).app (op ⦋0⦌) s

/-- The apex in the simplicial cone attached along the original map. -/
abbrev simplicialRelativeRightConeApex : (simplicialRelativeRightCone p) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ simplicialRelativeJoinLeg p)

private abbrev relativeJoinInclusion : X ⟶ simplicialJoin X (Δ[0] : SSet.{u}) :=
  simplicialJoinInl X (Δ[0] : SSet.{u})

set_option backward.isDefEq.respectTransparency false in
private def coherentRelativeConeIdentitySpan :
    coherentRelativeCone p identityBase ≅
      pushout (coherentRealization.map (relativeJoinInclusion (X := X))) (coherentRealization.map p) :=
  pushout.congrHom rfl (Category.comp_id (coherentRealization.map p))

/-- At the identity label functor the original enriched relative cone is the coherent
realization of the original simplicial relative cone. -/
def coherentRelativeConeIdentityIso :
    coherentRelativeCone p identityBase ≅ coherentRealization.obj (simplicialRelativeRightCone p) :=
  coherentRelativeConeIdentitySpan p ≪≫ PreservesPushout.iso coherentRealization (relativeJoinInclusion (X := X)) p

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRelativeConeIdentityIso_joinLeg :
    joinLeg p identityBase ≫ (coherentRelativeConeIdentityIso p).hom =
      coherentRealization.map (simplicialRelativeJoinLeg p) := by
  have h : joinLeg p identityBase ≫ (coherentRelativeConeIdentitySpan p).hom =
      pushout.inl (coherentRealization.map (relativeJoinInclusion (X := X))) (coherentRealization.map p) :=
    pushout.inl_desc _ _ _
  change joinLeg p identityBase ≫ ((coherentRelativeConeIdentitySpan p).hom ≫ _) = _
  rw [← Category.assoc, h]
  exact PreservesPushout.inl_iso_hom _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRelativeConeIdentityIso_base :
    coherentRelativeConeBase p identityBase ≫ (coherentRelativeConeIdentityIso p).hom =
      coherentRealization.map (pushout.inr (relativeJoinInclusion (X := X)) p) := by
  have h : coherentRelativeConeBase p identityBase ≫ (coherentRelativeConeIdentitySpan p).hom =
      pushout.inr (coherentRealization.map (relativeJoinInclusion (X := X))) (coherentRealization.map p) :=
    pushout.inr_desc _ _ _
  change coherentRelativeConeBase p identityBase ≫ ((coherentRelativeConeIdentitySpan p).hom ≫ _) = _
  rw [← Category.assoc, h]
  exact PreservesPushout.inr_iso_hom _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The identity-base comparison preserves the originally selected vertex. -/
theorem coherentRelativeConeIdentityIso_label :
    (coherentRelativeConeIdentityIso p).hom.obj
      ((coherentRelativeConeBase p identityBase).obj (coherentUnstraighteningLabel identityBase s)) =
      vertexOf (simplicialRelativeRightConeLabel p s) := by
  change (coherentRelativeConeBase p identityBase ≫ (coherentRelativeConeIdentityIso p).hom).obj (vertexOf s) = _
  rw [coherentRelativeConeIdentityIso_base]
  exact vertex_map coherentRealization v _ s

set_option backward.isDefEq.respectTransparency false in
/-- The identity-base comparison preserves the original cone apex. -/
theorem coherentRelativeConeIdentityIso_apex :
    (coherentRelativeConeIdentityIso p).hom.obj (coherentRelativeConeApex p identityBase) =
      vertexOf (simplicialRelativeRightConeApex p) := by
  change (joinLeg p identityBase ≫ (coherentRelativeConeIdentityIso p).hom).obj (coherentConeVertex X) = _
  rw [coherentRelativeConeIdentityIso_joinLeg]
  exact (vertex_map coherentRealization v (simplicialRelativeJoinLeg p) _).trans
    (congrArg (fun x : (simplicialRelativeRightCone p) _⦋0⦌ ↦ vertexOf x)
      (SSet.yonedaEquiv_comp (simplicialJoinInr X (Δ[0] : SSet.{u})) (simplicialRelativeJoinLeg p)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A probe of the strict vertex fiber gives the original marked join extension into the
attached simplicial cone by its first pullback projection. -/
def simplicialRelativeRightConeFiberLift :
    pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⟶
      rightMappingSpace (simplicialRelativeRightConeLabel p s) (simplicialRelativeRightConeApex p) := by
  refine (rightMappingSpaceHomEquiv (fiber p s) (simplicialRelativeRightConeLabel p s)
    (simplicialRelativeRightConeApex p)).symm ⟨fiberJoin p s ≫ simplicialRelativeJoinLeg p, ?_, ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change pullback.fst p (SSet.const s) ≫
      simplicialJoinInl X (Δ[0] : SSet.{u}) ≫ simplicialRelativeJoinLeg p = _
    rw [pushout.condition, ← Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm

/-- The join extension classifying the original lift is induced by the first
projection of the literal fiber. -/
theorem simplicialRelativeRightConeFiberLift_join :
    (rightMappingSpaceHomEquiv (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
      (simplicialRelativeRightConeLabel p s)
      (simplicialRelativeRightConeApex p) (simplicialRelativeRightConeFiberLift p s)).val =
        simplicialJoinBifunctor.map
          (pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialRelativeJoinLeg p := by
  rw [simplicialRelativeRightConeFiberLift, Equiv.apply_symm_apply]

private abbrev simplicialRelativeFiberProbe :=
  rightMappingSpaceConeEquiv (fiber p s) (simplicialRelativeRightConeLabel p s) (simplicialRelativeRightConeApex p)
    (simplicialRelativeRightConeFiberLift p s ≫
      (rightMappingSpaceIso (simplicialRelativeRightConeLabel p s) (simplicialRelativeRightConeApex p)).hom)

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialRelativeFiberProbe_join :
    pushout.inl (simplicialJoinInl (fiber p s) (Δ[0] : SSet.{u})) (fiberPoint p s) ≫
      (simplicialRelativeFiberProbe p s).val = fiberJoin p s ≫ simplicialRelativeJoinLeg p := by
  let T := fiber p s
  let x := simplicialRelativeRightConeLabel p s
  let y := simplicialRelativeRightConeApex p
  refine (rightMappingConeDescEquiv_inl T x y _).trans
    ((rightMappingSpaceIso_probe x y (simplicialRelativeRightConeFiberLift p s)).trans ?_)
  exact simplicialRelativeRightConeFiberLift_join p s

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialRelativeFiberProbe_realization :
    coherentFirstFiberConeMap p identityBase s ≫ (coherentRelativeConeIdentityIso p).hom =
      coherentRealization.map (simplicialRelativeFiberProbe p s).val := by
  let T := fiber p s
  let P := simplicialRelativeFiberProbe p s
  let I := (coherentRelativeConeIdentityIso p).hom
  apply (cancel_epi (fiberConeRealizationIso p s).hom).1
  apply pushout.hom_ext
  · simp only [← Category.assoc, PreservesPushout.inl_iso_hom]
    let j := pushout.inl (simplicialJoinInl T (Δ[0] : SSet.{u})) (fiberPoint p s)
    change (coherentRealization.map j ≫ coherentFirstFiberConeMap p identityBase s) ≫ I =
      coherentRealization.map j ≫ coherentRealization.map P.val
    rw [firstFiberCone_free, Category.assoc, coherentRelativeConeIdentityIso_joinLeg,
      ← coherentRealization.map_comp, ← coherentRealization.map_comp]
    exact congrArg coherentRealization.map (simplicialRelativeFiberProbe_join p s).symm
  · simp only [← Category.assoc, PreservesPushout.inr_iso_hom]
    change (coherentRealization.map (rightMappingConeSource T) ≫ coherentFirstFiberConeMap p identityBase s) ≫ I =
      coherentRealization.map (rightMappingConeSource T) ≫ coherentRealization.map P.val
    rw [firstFiberCone_point, Category.id_comp, Category.assoc,
      coherentRelativeConeIdentityIso_base, ← coherentRealization.map_comp, ← coherentRealization.map_comp,
      P.property.1, SSet.const_comp]

private theorem simplicialRelativeFiberProbe_source :
    (simplicialRelativeFiberProbe p s).val.app (op ⦋0⦌) (pointBaseSource (fiber p s)) =
      simplicialRelativeRightConeLabel p s := by
  rw [show pointBaseSource (fiber p s) = SSet.yonedaEquiv (rightMappingConeSource (fiber p s)) from rfl,
    ← SSet.yonedaEquiv_comp, (simplicialRelativeFiberProbe p s).property.1, SSet.yonedaEquiv_const]

private theorem simplicialRelativeFiberProbe_target :
    (simplicialRelativeFiberProbe p s).val.app (op ⦋0⦌) (pointBaseTarget (fiber p s)) =
      simplicialRelativeRightConeApex p := by
  rw [show pointBaseTarget (fiber p s) = SSet.yonedaEquiv (rightMappingConeTarget (fiber p s)) from rfl,
    ← SSet.yonedaEquiv_comp, (simplicialRelativeFiberProbe p s).property.2, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
/-- For the identity labeling functor the first-fiber map is the Q-realization of the
original simplicial fiber lift followed by the marked right mapping comparison of
the original attached cone. This identifies the actual first factor used in HTT
Proposition 2.2.4.1 when the map is the overcategory projection. -/
theorem coherentFirstFiberComparison_identity :
    coherentFirstFiberComparison p identityBase s ≫
      homMap (coherentRelativeConeIdentityIso p).hom
        (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p) =
      rightMappingRealization.map (simplicialRelativeRightConeFiberLift p s) ≫
        rightMappingComparison (simplicialRelativeRightConeLabel p s) (simplicialRelativeRightConeApex p) := by
  let T := fiber p s
  let x := simplicialRelativeRightConeLabel p s
  let y := simplicialRelativeRightConeApex p
  let lift := simplicialRelativeRightConeFiberLift p s
  let P := simplicialRelativeFiberProbe p s
  let h₀ := simplicialRelativeFiberProbe_source p s
  let h₁ := simplicialRelativeFiberProbe_target p s
  have hcomp :
      homMap (coherentFirstFiberConeMap p identityBase s) (firstFiberCone_source p identityBase s)
        (firstFiberCone_target p identityBase s) ≫
          homMap (coherentRelativeConeIdentityIso p).hom
            (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p) =
      realizedHomMap coherentRealization v P.val h₀ h₁ :=
    homMap_comp (simplicialRelativeFiberProbe_realization p s) _ _ _ _ _ _
  change (pointBaseStraighteningComparison T ≫
    homMap (coherentFirstFiberConeMap p identityBase s) (firstFiberCone_source p identityBase s)
      (firstFiberCone_target p identityBase s)) ≫ _ = _
  rw [Category.assoc, hcomp, ← pointBaseComparison_post P.val h₀ h₁]
  let e := rightMappingSpaceConeEquiv T x y
  have hm : e.symm
    ⟨P.val, P.property.1, P.property.2⟩ = lift ≫ (rightMappingSpaceIso x y).hom :=
    e.symm_apply_apply _
  change rightMappingRealization.map (e.symm ⟨P.val, P.property.1, P.property.2⟩) ≫
    LeanFormalizations.Quasicategories.rightMappingComparison coherentRealization v x y = _
  rw [hm, Functor.map_comp, Category.assoc, rightMappingComparison_eq_shared]


/-- On each Q generator the transported first-fiber map is the realized marked
map of the simplex lifted by the original first pullback projection. -/
theorem coherentFirstFiberComparison_identity_generator {d : SimplexCategory}
    (k : SSet.stdSimplex.obj d ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :
    let x := simplicialRelativeRightConeLabel p s
    let y := simplicialRelativeRightConeApex p
    let m := k ≫ simplicialRelativeRightConeFiberLift p s
    (LeanFormalizations.Quasicategories.rightMappingRealizationStdSimplexIso coherentRealization v).inv.app d ≫
      rightMappingRealization.map k ≫ coherentFirstFiberComparison p identityBase s ≫
        homMap (coherentRelativeConeIdentityIso p).hom
          (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p) =
        realizedHomMap coherentRealization v (rightMappingMarkedMap x y m)
          (rightMappingMarkedMap_source x y m) (rightMappingMarkedMap_target x y m) := by
  dsimp only
  rw [coherentFirstFiberComparison_identity, ← Functor.map_comp_assoc]
  exact rightMappingComparison_generator _ _ _

/-- In the original right slice at y, the source of the same first factor is
Q of the literal right mapping space at x. -/
theorem coherentFirstFiberComparison_slice (x y : S _⦋0⦌) :
    let q := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)
    coherentFirstFiberComparison q identityBase x ≫
      homMap (coherentRelativeConeIdentityIso q).hom
        (coherentRelativeConeIdentityIso_label q x) (coherentRelativeConeIdentityIso_apex q) =
      rightMappingRealization.map (simplicialRelativeRightConeFiberLift q x) ≫
        rightMappingComparison (simplicialRelativeRightConeLabel q x) (simplicialRelativeRightConeApex q) :=
  coherentFirstFiberComparison_identity _ x

end IdentityBase

end
end HigherToposTheory
