module

public import HigherToposTheory.Chapter7.PostnikovTowerExtension
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart

/-!
# Postnikov pretowers and convergence of Postnikov towers

This module formalizes the remaining notions of
[HTT Definition 5.5.6.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516)
(April 9, 2017, printed p. 498): pretowers, Postnikov pretowers, the forgetful functor
`φ : Post⁺(C) ⟶ Post(C)` and the convergence of Postnikov towers. Towers and Postnikov towers
themselves are defined in `HigherToposTheory.Chapter7.PostnikovTowerExtension`.

## Main definitions

* `pretowerIndex`: the simplicial set `N(ℤ_{≥ 0})^op`, with `ℤ_{≥ 0} = ULift ℕ`, and its
  inclusion `pretowerInclusion : N(ℤ_{≥ 0})^op ⟶ N(ℤ_{≥ 0}^∞)^op`.
* `pretowerCategory X`: the ∞-category `Fun(N(ℤ_{≥ 0})^op, X)` of pretowers, and
  `towerRestriction X : Fun(N(ℤ_{≥ 0}^∞)^op, X) ⟶ Fun(N(ℤ_{≥ 0})^op, X)`.
* `IsPostnikovPretower`: each edge `X(n + 1) → X(n)` exhibits `X(n)` as an `n`-truncation of
  `X(n + 1)`. `postnikovPretowers X` is the full subcategory `Post(X)` which they span.
* `postnikovRestriction X : Post⁺(X) ⟶ Post(X)`: the forgetful functor `φ`.
* `PostnikovTowersConverge X`: `φ` is an equivalence of ∞-categories.
* `IsLimitTower F`: the tower `F` is a limit diagram, using the identification
  `N(ℤ_{≥ 0}^∞)^op ≅ Δ⁰ ⋆ N(ℤ_{≥ 0})^op` of `topFlagLeftConeChart`.

## Main results

* `IsPostnikovTower.isPostnikovPretower`: the restriction of a Postnikov tower is a Postnikov
  pretower, so `φ` is well defined.
* `simplicialLeftConeDiagram_towerCone` and `simplicialLeftConePoint_towerCone`: the cone
  presentation of a tower has base its underlying pretower and cone point its value at `∞`.
* `PostnikovCriterion X`: the two conditions of HTT Proposition 5.5.6.26 on towers, (1) being a
  Postnikov tower and (2) being a limit diagram with Postnikov underlying pretower, are
  equivalent for every tower.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### The pretower index `N(ℤ_{≥ 0})^op` -/

/-- The nerve `N(ℤ_{≥ 0})` of the linearly ordered set `ℤ_{≥ 0} = ULift ℕ`. -/
abbrev pretowerNerve : SSet.{u} := nerve (ULift.{u} ℕ)

/-- **HTT Definition 5.5.6.23**: the indexing simplicial set `N(ℤ_{≥ 0})^op` of pretowers. -/
abbrev pretowerIndex : SSet.{u} := pretowerNerve.{u}.op

/-- The inclusion `ℤ_{≥ 0} ⊆ ℤ_{≥ 0}^∞` as a functor of posets. -/
abbrev pretowerPosetInclusion : ULift.{u} ℕ ⥤ postnikovPoset.{u} :=
  (show Monotone (fun x : ULift.{u} ℕ ↦ (x : WithTop (ULift.{u} ℕ))) from
    fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor

/-- The inclusion `N(ℤ_{≥ 0}) ⊆ N(ℤ_{≥ 0}^∞)`. -/
def pretowerNerveInclusion : pretowerNerve.{u} ⟶ postnikovNerve.{u} :=
  nerveMap pretowerPosetInclusion.{u}

/-- The inclusion `N(ℤ_{≥ 0})^op ⊆ N(ℤ_{≥ 0}^∞)^op`. -/
def pretowerInclusion : pretowerIndex.{u} ⟶ postnikovIndex.{u} :=
  opFunctor.map pretowerNerveInclusion.{u}

/-- For `n ≤ m`, the edge `n → m` of `N(ℤ_{≥ 0})`. -/
def pretowerNerveEdge {n m : ℕ} (h : n ≤ m) : (Δ[1] : SSet.{u}) ⟶ pretowerNerve.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h : (ULift.up n : ULift.{u} ℕ) ≤ ULift.up m)) :
      pretowerNerve.{u} _⦋1⦌)

/-- For `n ≤ m`, the transition edge `m → n` of `N(ℤ_{≥ 0})^op`. -/
def pretowerEdge {n m : ℕ} (h : n ≤ m) : (Δ[1] : SSet.{u}) ⟶ pretowerIndex.{u} :=
  opEdgeMap (pretowerNerveEdge h)

/-- The inclusion of pretower indices sends the transition edge `m → n` to the tower edge
`m → n`. -/
@[reassoc (attr := simp)]
theorem pretowerEdge_comp_pretowerInclusion {n m : ℕ} (h : n ≤ m) :
    pretowerEdge.{u} h ≫ pretowerInclusion.{u} = postnikovNatToNatEdge.{u} h := by
  rw [pretowerEdge, pretowerInclusion, ← opEdgeMap_comp]
  unfold postnikovNatToNatEdge postnikovIndexEdge
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [pretowerNerveEdge, postnikovNerveEdge, SSet.yonedaEquiv_comp]
  apply nerve.ext_of_isThin
  funext k
  fin_cases k <;> rfl

/-! ### Pretowers -/

/-- **HTT Definition 5.5.6.23**: the ∞-category `Fun(N(ℤ_{≥ 0})^op, X)` of pretowers in `X`. -/
abbrev pretowerCategory (X : SSet.{u}) : SSet.{u} :=
  (ihom pretowerIndex.{u}).obj X

/-- Restriction of towers to pretowers, `Fun(N(ℤ_{≥ 0}^∞)^op, X) ⟶ Fun(N(ℤ_{≥ 0})^op, X)`. -/
def towerRestriction (X : SSet.{u}) : towerCategory X ⟶ pretowerCategory X :=
  (MonoidalClosed.pre pretowerInclusion.{u}).app X

/-- Convert a vertex of `pretowerCategory X` to the corresponding diagram. -/
def pretowerVertexDiagram {X : SSet.{u}} (v : (pretowerCategory X) _⦋0⦌) :
    pretowerIndex.{u} ⟶ X :=
  lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) ≫ uncurry (SSet.yonedaEquiv.symm v)

/-- Convert a diagram `N(ℤ_{≥ 0})^op ⟶ X` to the corresponding vertex of `pretowerCategory X`. -/
def pretowerDiagramVertex {X : SSet.{u}} (G : pretowerIndex.{u} ⟶ X) :
    (pretowerCategory X) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst pretowerIndex.{u} Δ[0] ≫ G))

@[simp]
theorem pretowerVertexDiagram_pretowerDiagramVertex {X : SSet.{u}} (G : pretowerIndex.{u} ⟶ X) :
    pretowerVertexDiagram (pretowerDiagramVertex G) = G := by
  unfold pretowerVertexDiagram pretowerDiagramVertex
  rw [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

@[simp]
theorem pretowerDiagramVertex_pretowerVertexDiagram {X : SSet.{u}}
    (v : (pretowerCategory X) _⦋0⦌) :
    pretowerDiagramVertex (pretowerVertexDiagram v) = v := by
  unfold pretowerDiagramVertex pretowerVertexDiagram
  have h : fst pretowerIndex.{u} Δ[0] ≫ lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) =
      𝟙 (pretowerIndex.{u} ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

/-- Restriction of towers is precomposition with `N(ℤ_{≥ 0})^op ⊆ N(ℤ_{≥ 0}^∞)^op` on the
underlying diagrams. -/
theorem pretowerVertexDiagram_towerRestriction {X : SSet.{u}} (v : (towerCategory X) _⦋0⦌) :
    pretowerVertexDiagram ((towerRestriction X).app (op ⦋0⦌) v) =
      pretowerInclusion.{u} ≫ towerVertexDiagram v := by
  unfold pretowerVertexDiagram towerVertexDiagram towerRestriction
  have hy : SSet.yonedaEquiv.symm ((MonoidalClosed.pre pretowerInclusion.{u}).app X |>.app
      (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ (MonoidalClosed.pre pretowerInclusion.{u}).app X := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hy, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

/-! ### Postnikov pretowers and the forgetful functor `φ` -/

/-- **HTT Definition 5.5.6.23**: a pretower `G : N(ℤ_{≥ 0})^op ⟶ X` is a *Postnikov pretower*
if each edge `G(n + 1 → n) : G(n + 1) → G(n)` exhibits `G(n)` as an `n`-truncation
(a `τ≤n X`-localization) of `G(n + 1)`. -/
@[expose]
def IsPostnikovPretower {X : SSet.{u}} (G : pretowerIndex.{u} ⟶ X) : Prop :=
  ∀ n : ℕ, IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
    (pretowerEdge.{u} n.le_succ ≫ G)

/-- **HTT Definition 5.5.6.23**: the underlying pretower of a Postnikov tower is a Postnikov
pretower. -/
theorem IsPostnikovTower.isPostnikovPretower {X : SSet.{u}} [X.Quasicategory]
    {F : postnikovIndex.{u} ⟶ X} (hF : IsPostnikovTower F) :
    IsPostnikovPretower (pretowerInclusion.{u} ≫ F) := fun n ↦ by
  rw [pretowerEdge_comp_pretowerInclusion_assoc]
  exact hF.isLocalizationMorphism_natToNat n.le_succ

/-- The object property on `h(Fun(N(ℤ_{≥ 0})^op, X))` selecting Postnikov pretowers. -/
@[expose]
def postnikovPretowerProperty (X : SSet.{u}) :
    ObjectProperty (pretowerCategory X).HomotopyCategory :=
  fun v ↦ IsPostnikovPretower (pretowerVertexDiagram (SSet.HomotopyCategory.objEquiv v))

/-- **HTT Definition 5.5.6.23**: the full subcategory `Post(X) ⊆ Fun(N(ℤ_{≥ 0})^op, X)` spanned
by the Postnikov pretowers. The full subcategory `Post⁺(X)` of Postnikov towers is
`postnikovTowers X`. -/
abbrev postnikovPretowers (X : SSet.{u}) : (pretowerCategory X).Subcomplex :=
  fullSubcategory (pretowerCategory X) (postnikovPretowerProperty X)

theorem range_towerRestriction_le_postnikovPretowers (X : SSet.{u}) [X.Quasicategory] :
    Subcomplex.range ((postnikovTowers X).ι ≫ towerRestriction X) ≤ postnikovPretowers X := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hv := v.property
  rw [mem_fullSubcategory_obj_zero (postnikovTowerProperty X)] at hv
  change IsPostnikovPretower (pretowerVertexDiagram ((towerRestriction X).app (op ⦋0⦌) v.val))
  rw [pretowerVertexDiagram_towerRestriction]
  exact IsPostnikovTower.isPostnikovPretower hv

/-- **HTT Definition 5.5.6.23**: the forgetful functor `φ : Post⁺(X) ⟶ Post(X)`, restricting a
Postnikov tower to its underlying Postnikov pretower. -/
def postnikovRestriction (X : SSet.{u}) [X.Quasicategory] :
    (postnikovTowers X : SSet.{u}) ⟶ (postnikovPretowers X : SSet.{u}) :=
  Subcomplex.lift ((postnikovTowers X).ι ≫ towerRestriction X)
    (range_towerRestriction_le_postnikovPretowers X)

@[reassoc (attr := simp)]
theorem postnikovRestriction_ι (X : SSet.{u}) [X.Quasicategory] :
    postnikovRestriction X ≫ (postnikovPretowers X).ι =
      (postnikovTowers X).ι ≫ towerRestriction X :=
  Subcomplex.lift_ι _ _

/-- **HTT Definition 5.5.6.23**: *Postnikov towers in `X` are convergent* if the forgetful
functor `φ : Post⁺(X) ⟶ Post(X)` is an equivalence of ∞-categories. -/
@[expose]
def PostnikovTowersConverge (X : SSet.{u}) [X.Quasicategory] : Prop :=
  SSet.categoricalEquivalences (postnikovRestriction X)


/-! ### Towers as cones over their pretowers -/

/-- The identification `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ≅ N(ℤ_{≥ 0}^∞)^op` of the tower index with the left
cone on the pretower index, with cone point `∞`. -/
abbrev towerConeChart : simplicialLeftCone pretowerIndex.{u} ≅ postnikovIndex.{u} :=
  EndpointChain.topFlagLeftConeChart (ULift.{u} ℕ)

/-- The base of the cone chart is the inclusion `N(ℤ_{≥ 0})^op ⊆ N(ℤ_{≥ 0}^∞)^op`. -/
@[reassoc (attr := simp)]
theorem simplicialLeftConeDiagram_towerConeChart :
    simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerConeChart.{u}.hom =
      pretowerInclusion.{u} := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv =
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl pretowerNerve.{u} (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq]
    exact (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed _ _).symm
  change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv ≫
        opFunctor.map (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom) = _
  rw [reassoc_of% h]
  exact ((opFunctor.map_comp (simplicialRightConeDiagram.app pretowerNerve.{u})
    (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom).symm.trans
      (congrArg opFunctor.map (EndpointChain.topFlagRightConeChart_base (ULift.{u} ℕ))))

/-- The cone point of the cone chart is `∞`. -/
@[reassoc (attr := simp)]
theorem simplicialLeftConePoint_towerConeChart :
    simplicialLeftConePoint.app pretowerIndex.{u} ≫ towerConeChart.{u}.hom =
      SSet.const postnikovTopVertex.{u} := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr pretowerNerve.{u} (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv ≫
        opFunctor.map (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom) = _
  rw [reassoc_of% h]
  have ha := (opFunctor.map_comp (simplicialRightConePoint.app pretowerNerve.{u})
    (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom).symm.trans
      (congrArg opFunctor.map (EndpointChain.topFlagRightConeChart_apex (ULift.{u} ℕ)))
  refine (congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ha).trans ?_
  apply SSet.yonedaEquiv.injective
  rfl

/-- The cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` presented by a tower `F`. -/
def towerCone {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    simplicialLeftCone pretowerIndex.{u} ⟶ X :=
  towerConeChart.{u}.hom ≫ F

/-- The base of the cone of a tower is its underlying pretower. -/
@[simp]
theorem simplicialLeftConeDiagram_towerCone {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerCone F = pretowerInclusion.{u} ≫ F := by
  rw [towerCone, simplicialLeftConeDiagram_towerConeChart_assoc]

/-- The cone point of the cone of a tower is its value at `∞`. -/
@[simp]
theorem simplicialLeftConePoint_towerCone {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    simplicialLeftConePoint.app pretowerIndex.{u} ≫ towerCone F =
      SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) := by
  rw [towerCone, simplicialLeftConePoint_towerConeChart_assoc, SSet.const_comp]

/-- **HTT Proposition 5.5.6.26 (2)**: the tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` *is a limit*: as a
cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` with cone point `F(∞)`, it is a limit diagram. -/
@[expose]
def IsLimitTower {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) : Prop :=
  IsLimitDiagram (towerCone F)

/-- The two conditions of **HTT Proposition 5.5.6.26** on a tower `F`:
(1) `F` is a Postnikov tower, and (2) `F` is a limit diagram whose underlying pretower is a
Postnikov pretower. `PostnikovCriterion X` says that they are equivalent for every tower. -/
@[expose]
def PostnikovCriterion (X : SSet.{u}) : Prop :=
  ∀ F : postnikovIndex.{u} ⟶ X,
    IsPostnikovTower F ↔ IsLimitTower F ∧ IsPostnikovPretower (pretowerInclusion.{u} ≫ F)

end

end HigherToposTheory
