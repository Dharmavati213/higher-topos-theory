module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter4.CategoryOfSimplices
import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import all LeanFormalizations.Quasicategories.RightConeSeparatedLabels

/-!
# Cartesian transformations on cones

[HTT Definition 6.1.3.1 and Lemma 6.1.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=562)
(April 2017, printed p. 544). The arrow simplicial set encodes a
transformation. A cone triangle and Cartesian edge cancellation detect the
square on an arbitrary edge from the squares on the edges to the apex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- A transformation of diagrams is Cartesian if its square on every edge is a pullback. -/
def IsCartesianTransformation {K X : SSet.{u}}
    (α : K ⟶ (ihom Δ[1]).obj X) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsLimitDiagram (arrowCoherentSquare (e ≫ α))

/-- The pullback tests are the Cartesian edge tests for target evaluation. -/
theorem isCartesianTransformation_iff_cartesianEdges {K X : SSet.{u}} [X.Quasicategory]
    (α : K ⟶ (ihom Δ[1]).obj X) :
    IsCartesianTransformation α ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsCartesianEdge (arrowEndpoint X 1) (e ≫ α) :=
  forall_congr' fun e ↦ (isCartesianEdge_arrowTarget_iff_isLimitDiagram (e ≫ α)).symm

/-- The edge of a right cone from the given vertex of the diagram to the apex. -/
noncomputable def rightConeRadialEdge {K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ K) :
    (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map x

open LeanFormalizations.Quasicategories
  (simplicialJoinAssociator simplicialJoinInl_comp_associator
   simplicialJoinMapInl_comp_associator simplicialJoinMapInr_comp_associator
   coneVertexCases)

local notation "sharedJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sharedJoinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "sharedInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sharedInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private noncomputable def foldCone (K : SSet.{u}) :
    sharedJoin (sharedJoin K Δ[0]) Δ[0] ⟶ sharedJoin K Δ[0] :=
  (simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
    sharedJoinMap (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (sharedJoin Δ[0] Δ[0]))

set_option backward.isDefEq.respectTransparency false in
private theorem foldCone_inclusion (K : SSet.{u}) :
    simplicialRightConeDiagram.app (simplicialRightCone K) ≫ foldCone K = 𝟙 _ := by
  change sharedInl (sharedJoin K Δ[0]) Δ[0] ≫ foldCone K = 𝟙 (sharedJoin K Δ[0])
  rw [foldCone, ← Category.assoc, simplicialJoinInl_comp_associator,
    ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (sharedInl Δ[0] Δ[0] ≫ stdSimplex.isTerminalObj₀.from (sharedJoin Δ[0] Δ[0])) (𝟙 _),
    ← prod_id, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem foldCone_map_base (K : SSet.{u}) :
    simplicialRightConeFunctor.map (simplicialRightConeDiagram.app K) ≫ foldCone K = 𝟙 _ := by
  change sharedJoinMap (sharedInl K Δ[0] ×ₘ 𝟙 Δ[0]) ≫ foldCone K =
    𝟙 (sharedJoin K Δ[0])
  rw [foldCone, ← Category.assoc,
    simplicialJoinMapInl_comp_associator,
    ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (sharedInr Δ[0] Δ[0] ≫ stdSimplex.isTerminalObj₀.from (sharedJoin Δ[0] Δ[0])) (𝟙 _),
    ← prod_id, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem foldCone_map_apex (K : SSet.{u}) :
    simplicialRightConeFunctor.map (simplicialRightConePoint.app K) ≫ foldCone K =
      stdSimplex.isTerminalObj₀.from (simplicialRightCone Δ[0]) ≫
        simplicialRightConePoint.app K := by
  change sharedJoinMap (sharedInr K Δ[0] ×ₘ 𝟙 Δ[0]) ≫ foldCone K =
    stdSimplex.isTerminalObj₀.from (sharedJoin Δ[0] Δ[0]) ≫ sharedInr K Δ[0]
  rw [foldCone, ← Category.assoc, simplicialJoinMapInr_comp_associator,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem coneMap_face (i : Fin 2) :
    CategoryOfSimplices.coneMap (stdSimplex.δ.{u} i) = stdSimplex.δ i.castSucc := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  change (simplicialJoinStdIso 0 0).inv ≫
    (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ i) ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso 1 0).hom)
    = _
  rw [h, Iso.inv_hom_id_assoc]
  apply congrArg stdSimplex.map
  fin_cases i <;> decide

set_option backward.isDefEq.respectTransparency false in
/-- A transformation on a right cone is Cartesian exactly when its square
on each edge from a vertex of the base to the apex is a pullback. -/
theorem isCartesianTransformation_rightCone_iff {K X : SSet.{u}} [X.Quasicategory]
    (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X) :
    IsCartesianTransformation α ↔ ∀ x : (Δ[0] : SSet.{u}) ⟶ K,
      IsLimitDiagram (arrowCoherentSquare (rightConeRadialEdge x ≫ α)) := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  simp only [← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  constructor
  · intro h x
    exact h (rightConeRadialEdge x)
  · intro h e
    let := arrowTarget_innerFibration (X := X)
    have hCone (x : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :
        IsCartesianEdge (arrowEndpoint X 1)
          (CategoryOfSimplices.coneSimplex (foldCone K) x ≫ α) := by
      rcases coneVertexCases x with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · change IsCartesianEdge (arrowEndpoint X 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (v ≫ simplicialRightConeDiagram.app K) ≫
              foldCone K ≫ α)
        have hv : simplicialRightConeFunctor.map (v ≫ simplicialRightConeDiagram.app K) ≫
            foldCone K = simplicialRightConeFunctor.map v := by
          rw [CategoryTheory.Functor.map_comp, Category.assoc]
          exact (congrArg (simplicialRightConeFunctor.map v ≫ ·) (foldCone_map_base K)).trans
            (Category.comp_id _)
        rw [← Category.assoc (simplicialRightConeFunctor.map
          (v ≫ simplicialRightConeDiagram.app K)) (foldCone K) α, hv]
        exact h v
      · have hv : v = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
        subst v
        change IsCartesianEdge (arrowEndpoint X 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (𝟙 _ ≫ simplicialRightConePoint.app K) ≫
              foldCone K ≫ α)
        rw [Category.id_comp, foldCone_map_apex_assoc]
        have hconst : (simplicialJoinStdIso 0 0).inv ≫
            stdSimplex.isTerminalObj₀.from (simplicialRightCone Δ[0]) =
            SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc, ← Category.assoc, hconst, SSet.const_comp, SSet.const_comp]
        exact isPCartesianEdge_const _ _
    let t : (Δ[2] : SSet.{u}) ⟶ simplicialRightCone K :=
      CategoryOfSimplices.coneSimplex (foldCone K) e
    have hface (i : Fin 2) : stdSimplex.δ i.castSucc ≫ t =
        CategoryOfSimplices.coneSimplex (foldCone K) (stdSimplex.δ i ≫ e) := by
      rw [← coneMap_face i, CategoryOfSimplices.coneMap_coneSimplex]
    have hfirst : stdSimplex.δ (2 : Fin 3) ≫ t = e := by
      have hf : CategoryOfSimplices.baseFace.{u} 1 = stdSimplex.δ (2 : Fin 3) := by
        change simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom = _
        rw [simplicialJoinStdIso_inl]
        congr 1
        decide
      rw [← hf]
      exact CategoryOfSimplices.baseFace_coneSimplex (foldCone K) (foldCone_inclusion K) e
    have hlast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ 0 ≫ (t ≫ α)) := by
      have hf : stdSimplex.δ (0 : Fin 3) ≫ t = _ := hface 0
      rw [← Category.assoc, hf]
      exact hCone _
    have hlong : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ 1 ≫ (t ≫ α)) := by
      have hf : stdSimplex.δ (1 : Fin 3) ≫ t = _ := hface 1
      rw [← Category.assoc, hf]
      exact hCone _
    have hh := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint X 1) (t ≫ α) hlast).2 hlong
    simpa only [← Category.assoc, hfirst] using hh

end HigherToposTheory
