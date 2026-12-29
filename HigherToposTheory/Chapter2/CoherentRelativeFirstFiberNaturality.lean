module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter2.RelativeRightConeBaseChange
public import LeanFormalizations.Quasicategories.StraighteningFactor

/-!
# Base-change naturality of the relative straightening map

This is an equality of the specified maps associated to the strict fiber and
relative cone of HTT Proposition 2.2.3.15, with the Book's coherent realization.
It does not assert geometric weak equivalence or identify the shared map with
the separately constructed Book comparison.
-/

public section

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
  (SCat objects vertices realizedHomMap enrichedFunctorCategory)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] enrichedFunctorCategory

section

variable {X Y S T K : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (i : X ⟶ Y) (b : S ⟶ T) (w : i ≫ q = p ≫ b) (x : S _⦋0⦌)

local notation "pt" => (SSet.const x : Δ[0] ⟶ S)
local notation "pt'" => (SSet.const (b.app (op ⦋0⦌) x) : Δ[0] ⟶ T)

/-- The map of strict fibers over a vertex and its image under the original base map. -/
def relativeFirstFiberBaseChange : pullback p pt ⟶ pullback q pt' :=
  simplicialRelativeRightConeFiberMap p q i b w pt ≫
    (pullback.congrHom (f₁ := q) rfl (SSet.const_comp x b)).hom

/-- The first projection of the induced strict-fiber map is the original total map
after the source fiber projection. -/
theorem relativeFirstFiberBaseChange_fst :
    relativeFirstFiberBaseChange p q i b w x ≫ pullback.fst q pt' = pullback.fst p pt ≫ i := by
  rw [relativeFirstFiberBaseChange, Category.assoc, pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id]
  exact simplicialRelativeRightConeFiberMap_fst p q i b w pt

/-- The induced strict-fiber map preserves the projection to the point. -/
theorem relativeFirstFiberBaseChange_snd :
    relativeFirstFiberBaseChange p q i b w x ≫ pullback.snd q pt' = pullback.snd p pt := by
  rw [relativeFirstFiberBaseChange, Category.assoc, pullback.congrHom_hom,
    pullback.lift_snd, Category.comp_id]
  exact simplicialRelativeRightConeFiberMap_snd p q i b w pt

/-- This is exactly the choice of point used by shared Straightening.fiberLift. -/
private theorem relativeFirstFiberBaseChange_join (k : K ⟶ pullback p pt) :
    simplicialJoinBifunctor.map ((k ≫ pullback.fst p pt) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        pushout.inl (simplicialJoinInl X (Δ[0] : SSet.{u})) p ≫ simplicialRelativeRightConeMap p q i b w =
      simplicialJoinBifunctor.map
        ((k ≫ relativeFirstFiberBaseChange p q i b w x ≫ pullback.fst q pt') ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        pushout.inl (simplicialJoinInl Y (Δ[0] : SSet.{u})) q := by
  simpa only [simplicialRelativeRightConeFiberMap_fst, relativeFirstFiberBaseChange_fst] using
    simplicialRelativeRightConeMap_fiberJoin p q i b w pt k

private theorem relativeFirstFiberLabelMap :
    (simplicialRelativeRightConeMap p q i b w).app (op ⦋0⦌)
        ((pushout.inr (simplicialJoinInl X (Δ[0] : SSet.{u})) p).app (op ⦋0⦌) x) =
      (pushout.inr (simplicialJoinInl Y (Δ[0] : SSet.{u})) q).app (op ⦋0⦌) (b.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (simplicialRelativeRightConeMap_base p q i b w) _) x

private theorem relativeFirstFiberApexMap :
    (simplicialRelativeRightConeMap p q i b w).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ pushout.inl _ p)) =
      SSet.yonedaEquiv (simplicialJoinInr Y (Δ[0] : SSet.{u}) ≫ pushout.inl _ q) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, simplicialRelativeRightConeMap_tip]

end

section

variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)

variable {X Y S T : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (i : X ⟶ Y) (b : S ⟶ T) (w : i ≫ q = p ≫ b) (x : S _⦋0⦌)

/-- The original Book cone map, stated in the shared relative cone presentation. -/
@[expose] def relativeFirstFiberConeMap : relativeRightCone p ⟶ relativeRightCone q :=
  simplicialRelativeRightConeMap p q i b w

/-- No comparison map or extra transport is inserted by the shared presentation. -/
theorem relativeFirstFiberConeMap_eq :
    relativeFirstFiberConeMap p q i b w = simplicialRelativeRightConeMap p q i b w :=
  rfl

local notation "C" => relativeFirstFiberConeMap p q i b w
local notation "F" => relativeFirstFiberBaseChange p q i b w x
local notation "xₚ" => Straightening.atBase p x
local notation "x_q" => Straightening.atBase q (b.app (op ⦋0⦌) x)
local notation "aₚ" => Straightening.apex p
local notation "a_q" => Straightening.apex q

/-- The base label of the relative cone is carried along the base map. -/
theorem relativeFirstFiberBaseChange_label : (C).app (op ⦋0⦌) xₚ = x_q := by
  unfold relativeFirstFiberConeMap
  exact relativeFirstFiberLabelMap p q i b w x

/-- The relative cone map fixes the marked apex. -/
theorem relativeFirstFiberBaseChange_apex : (C).app (op ⦋0⦌) aₚ = a_q := by
  unfold relativeFirstFiberConeMap
  exact relativeFirstFiberApexMap p q i b w

/-- The actual shared first factor commutes with the maps of cone and fiber in a base square. -/
private theorem relativeFirstFiber_naturality_aux :
    let hx : (C).app (op ⦋0⦌) xₚ = x_q := relativeFirstFiberBaseChange_label p q i b w x
    let ha : (C).app (op ⦋0⦌) aₚ = a_q := relativeFirstFiberBaseChange_apex p q i b w
    (rightMappingRealization R v).map F ≫ Straightening.fiberToStraightening R v q (b.app (op ⦋0⦌) x) =
      Straightening.fiberToStraightening R v p x ≫ realizedHomMap R v C hx ha := by
  dsimp only
  let hx : (C).app (op ⦋0⦌) xₚ = x_q := relativeFirstFiberBaseChange_label p q i b w x
  let ha : (C).app (op ⦋0⦌) aₚ = a_q := relativeFirstFiberBaseChange_apex p q i b w
  have hLift : F ≫ Straightening.fiberLift q (b.app (op ⦋0⦌) x) =
      Straightening.fiberLift p x ≫ rightMappingSpaceMapTo C xₚ aₚ hx ha := by
    apply (rightMappingSpaceHomEquiv _ x_q a_q).injective
    apply Subtype.ext
    have hl := rightMappingSpaceHomEquiv_naturality x_q a_q F
      (Straightening.fiberLift q (b.app (op ⦋0⦌) x))
    have hr := rightMappingSpaceMapTo_homEquiv C xₚ aₚ hx ha (Straightening.fiberLift p x)
    refine hl.trans (Eq.trans ?_ hr.symm)
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (rightMappingSpaceHomEquiv _ x_q a_q (Straightening.fiberLift q (b.app (op ⦋0⦌) x))).val =
      (rightMappingSpaceHomEquiv _ xₚ aₚ (Straightening.fiberLift p x)).val ≫ C
    rw [Straightening.fiberLift_join q (b.app (op ⦋0⦌) x), Straightening.fiberLift_join p x,
      ← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp,
      prod_comp, Category.id_comp]
    rw [Category.assoc]
    unfold relativeFirstFiberConeMap
    have hProbe := relativeFirstFiberBaseChange_join p q i b w x (𝟙 _)
    simp only [Category.id_comp] at hProbe
    exact hProbe.symm
  let Q := rightMappingRealization R v
  let f := Straightening.fiberLift p x
  let g := Straightening.fiberLift q (b.app (op ⦋0⦌) x)
  let m := rightMappingSpaceMapTo C xₚ aₚ hx ha
  let c := rightMappingComparison R v xₚ aₚ
  let d := rightMappingComparison R v x_q a_q
  let H := realizedHomMap R v C hx ha
  have hNat : Q.map m ≫ d = c ≫ H :=
    LeanFormalizations.Quasicategories.rightMappingComparison_naturality_to R v C xₚ aₚ hx ha
  change Q.map F ≫ (Q.map g ≫ d) = (Q.map f ≫ c) ≫ H
  calc
    _ = Q.map (F ≫ g) ≫ d := (Q.map_comp_assoc F g d).symm
    _ = Q.map (f ≫ m) ≫ d := congrArg (fun a ↦ Q.map a ≫ d) hLift
    _ = Q.map f ≫ Q.map m ≫ d := Q.map_comp_assoc f m d
    _ = Q.map f ≫ (c ≫ H) := congrArg
      (fun k : _ ⟶ _ ↦ Q.map f ≫ k) hNat
    _ = (Q.map f ≫ c) ≫ H := (Category.assoc _ _ _).symm

end

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

/-- The actual shared relative straightening map, at the Book coherent realization,
commutes with the transported strict-fiber map and the original relative-cone map. -/
theorem coherentRelativeFirstFiber_naturality
    {X Y S T : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (i : X ⟶ Y) (b : S ⟶ T) (w : i ≫ q = p ≫ b) (x : S _⦋0⦌) :
    (rightMappingRealization R v).map (relativeFirstFiberBaseChange p q i b w x) ≫
        Straightening.fiberToStraightening R v q (b.app (op ⦋0⦌) x) =
      Straightening.fiberToStraightening R v p x ≫
        realizedHomMap R v (relativeFirstFiberConeMap p q i b w)
          (relativeFirstFiberBaseChange_label p q i b w x) (relativeFirstFiberBaseChange_apex p q i b w) :=
  relativeFirstFiber_naturality_aux R v p q i b w x

end

end HigherToposTheory

end
