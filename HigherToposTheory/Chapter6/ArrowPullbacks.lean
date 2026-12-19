module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.InfinityColimits

public import HigherToposTheory.Chapter2.LeftAnodynePrism
public import LeanFormalizations.Quasicategories.CoherentSquareLimits
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import LeanFormalizations.Quasicategories.SimplicialJoinStdEvaluation
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.RightFibrationBaseChangeReflection
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoin
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all LeanFormalizations.Quasicategories.AugmentedOrdinalVertices
import all Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import all Mathlib.CategoryTheory.WithTerminal.Basic
import all LeanFormalizations.Quasicategories.CoherentSquareShapes

/-!
# Cartesian arrows and pullback squares

The target projection of the arrow simplicial set recognizes pullbacks in a
quasicategory, as in [HTT Lemma 6.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=549).

A probe of the overcategory of a square is a cylinder on a join. The two
regions of this cylinder separate the simplices whose time switches before
or after the join crosses into the fixed edge. The subcomplex omitting the
source of the fixed edge at time zero is the union of the first region and
the right column. Its intersection with the second region is the left join
with the actual cospan horn.

This gives the pullback of slice restriction along a vertex-surjective map.
Evaluation at the final endpoint gives the remaining trivial Kan comparison.
The iterated overcategory identifies slice restriction with the universal
property of the cone.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory

open LeanFormalizations.Quasicategories

universe u

noncomputable section

private abbrev squareTriangle (i : Fin 2) :
    (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  prismSimplex (m := 1) i

private abbrev squareDiagonal : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)

private theorem triangle_diagonal (i : Fin 2) :
    stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} i = squareDiagonal := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

private theorem squareTriangle_ranges_sup :
    Subcomplex.range (squareTriangle.{u} 0) ⊔ Subcomplex.range (squareTriangle 1) = ⊤ := by
  apply top_le_iff.mp
  rintro ⟨⟨d⟩⟩ y -
  change y ∈ (Subcomplex.range (squareTriangle.{u} 0)).obj _ ∨
    y ∈ (Subcomplex.range (squareTriangle.{u} 1)).obj _
  by_cases h : ∀ j : Fin (d + 1), y.2 j = 0 → y.1 j = 0
  · left
    apply (mem_range_prismSimplex 0 y).2
    intro j
    rw [← Prod.eta (prodStdSimplex.objEquiv y j), mem_range_prismWalk]
    exact ⟨fun h₀ ↦ (h j h₀).le, fun _ ↦ Fin.zero_le _⟩
  · right
    push Not at h
    obtain ⟨k, hk, hk'⟩ := h
    have hk1 : y.1 k = 1 := by
      generalize he : y.1 k = t
      fin_cases t
      · exact (hk' he).elim
      · rfl
    apply (mem_range_prismSimplex 1 y).2
    intro j
    rw [← Prod.eta (prodStdSimplex.objEquiv y j), mem_range_prismWalk]
    refine ⟨fun _ ↦ Fin.le_last _, fun h₁ ↦ ?_⟩
    change y.2 j = 1 at h₁
    change 1 ≤ y.1 j
    have hkj : k ≤ j := by
      by_contra hn
      have hle := y.2.down.toOrderHom.monotone (le_of_not_ge hn)
      change y.2 j ≤ y.2 k at hle
      rw [hk, h₁] at hle
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle
    have hle : y.1 k ≤ y.1 j := y.1.down.toOrderHom.monotone hkj
    rwa [hk1] at hle

private theorem squareTriangle_ranges_inf :
    Subcomplex.range (squareTriangle.{u} 0) ⊓ Subcomplex.range (squareTriangle 1) =
      Subcomplex.range squareDiagonal := by
  ext ⟨⟨d⟩⟩ y
  change (y ∈ (Subcomplex.range (squareTriangle.{u} 0)).obj _ ∧
    y ∈ (Subcomplex.range (squareTriangle.{u} 1)).obj _) ↔
    y ∈ (Subcomplex.range squareDiagonal).obj _
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨y.1, Prod.ext rfl ?_⟩
    apply stdSimplex.ext
    intro j
    have hp₀ := (mem_range_prismSimplex 0 y).1 h₀ j
    have hp₁ := (mem_range_prismSimplex 1 y).1 h₁ j
    rw [← Prod.eta (prodStdSimplex.objEquiv y j), mem_range_prismWalk] at hp₀ hp₁
    change y.1 j = y.2 j
    have e : y.2 j = 0 ∨ y.2 j = 1 := by
      generalize y.2 j = t
      fin_cases t <;> simp
    rcases e with e | e
    · exact (Fin.le_zero_iff.mp (hp₀.1 e)).trans e.symm
    · exact (le_antisymm (Fin.le_last _) (hp₁.2 e)).trans e.symm
  · rintro ⟨z, rfl⟩
    constructor
    · rw [← triangle_diagonal 0]
      exact ⟨(stdSimplex.δ (1 : Fin 3)).app _ z, rfl⟩
    · rw [← triangle_diagonal 1]
      exact ⟨(stdSimplex.δ (1 : Fin 3)).app _ z, rfl⟩

private theorem isPushout_squareTriangles :
    IsPushout (stdSimplex.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      (squareTriangle.{u} 0) (squareTriangle 1) := by
  let P := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  have h : IsPushout (stdSimplex.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      ((⊤ : P.Subcomplex).lift (squareTriangle.{u} 0) le_top)
      ((⊤ : P.Subcomplex).lift (squareTriangle.{u} 1) le_top) :=
    Subcomplex.isPushout_of_range_sup_inf
      ⟨(triangle_diagonal 0).trans (triangle_diagonal 1).symm⟩
      squareTriangle_ranges_sup
      (squareTriangle_ranges_inf.trans (congrArg Subcomplex.range (triangle_diagonal 0).symm))
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (⊤ : P.Subcomplex).ι)
    (by simp) (by simp) (by simp) (by simp)

/-- The left cone on the cospan horn is the actual product square. Its first
triangle runs through the lower-left corner of the product, and its second
triangle runs through the upper-right corner. -/
def cospanConeProductIso :
    LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ≅ Δ[1] ⊗ Δ[1] :=
  isPushout_cospanCone.isoIsPushout _ _ isPushout_squareTriangles


private theorem cospanConeProductIso_triangleZero :
    cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫ cospanConeProductIso.{u}.hom = squareTriangle 0 :=
  isPushout_cospanCone.inl_isoIsPushout_hom _ _ isPushout_squareTriangles

private theorem cospanConeProductIso_triangleOne :
    cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫ cospanConeProductIso.{u}.hom = squareTriangle 1 :=
  isPushout_cospanCone.inr_isoIsPushout_hom _ _ isPushout_squareTriangles

/-- The cospan consisting of the bottom row and right column of the product square. -/
def productSquareCospan : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ cospanConeProductIso.hom

/-- The cospan inclusion into the product square is the restriction of the cone isomorphism. -/
@[reassoc]
theorem productSquareCospan_eq :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      cospanConeProductIso.hom = productSquareCospan := (rfl)

private theorem cospanConeTriangle_restrict (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      cospanConeTriangle leg = leg ≫ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc]
  unfold cospanConeTriangle
  change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[1] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg) = _
  rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

theorem productSquareCospan_first :
    SSet.horn₂₂.ι₀₂ ≫ productSquareCospan.{u} = SSet.ι₁ := by
  rw [productSquareCospan, ← Category.assoc, ← cospanConeTriangle_restrict _,
    Category.assoc, cospanConeProductIso_triangleZero]
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

theorem productSquareCospan_second :
    SSet.horn₂₂.ι₁₂ ≫ productSquareCospan.{u} =
      CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) := by
  rw [productSquareCospan, ← Category.assoc, ← cospanConeTriangle_restrict _,
    Category.assoc, cospanConeProductIso_triangleOne]
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

section TimeCoordinate

set_option backward.isDefEq.respectTransparency false

open AugmentedSimplexCategory

private abbrev interval : SSet.{u} := Δ[1]

private abbrev joint {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    LeanFormalizations.Quasicategories.simplicialJoin A B ⟶ LeanFormalizations.Quasicategories.simplicialJoin A' B' :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g)

private abbrev point (K : SSet.{u}) : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K

private abbrev appendZero {K L : SSet.{u}} (t : L ⟶ interval) : LeanFormalizations.Quasicategories.simplicialJoin K L ⟶ interval :=
  joint (point K) t ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)

private abbrev appendOne {K L : SSet.{u}} (t : K ⟶ interval) : LeanFormalizations.Quasicategories.simplicialJoin K L ⟶ interval :=
  joint t (point L) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private abbrev squareShape (K : SSet.{u}) : SSet.{u} :=
  LeanFormalizations.Quasicategories.simplicialJoin K interval ⊗ interval

private abbrev regionBefore (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) interval ⟶ squareShape K :=
  CartesianMonoidalCategory.lift (joint (CartesianMonoidalCategory.fst K interval) (𝟙 _))
    (appendOne (CartesianMonoidalCategory.snd K interval))

private abbrev regionAfter (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin K (interval ⊗ interval) ⟶ squareShape K :=
  CartesianMonoidalCategory.lift (joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval))
    (appendZero (CartesianMonoidalCategory.snd interval interval))

private abbrev endpoint := (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ interval)

private abbrev rightColumn (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u}) ⊗ interval ⟶ squareShape K :=
  joint (𝟙 K) endpoint ▷ interval

private abbrev bottomRow (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin K interval ⟶ squareShape K := SSet.ι₁

private abbrev omitCorner (K : SSet.{u}) : (squareShape K).Subcomplex :=
  Subcomplex.range (rightColumn K) ⊔ Subcomplex.range (regionBefore K)

private theorem appendZero_naturality {K L K' L' : SSet.{u}} (i : K ⟶ K') (j : L ⟶ L')
    (t : L' ⟶ interval) : joint i j ≫ appendZero t = appendZero (j ≫ t) := by
  change joint i j ≫ joint (point K') t ≫ _ = joint (point K) (j ≫ t) ≫ _
  rw [← Category.assoc, joint, joint, ← Functor.map_comp, prod_comp, stdSimplex.isTerminalObj₀.hom_ext (i ≫ point K')]

private theorem appendOne_naturality {K L K' L' : SSet.{u}} (i : K ⟶ K') (j : L ⟶ L')
    (t : K' ⟶ interval) : joint i j ≫ appendOne t = appendOne (i ≫ t) := by
  change joint i j ≫ joint t (point L') ≫ _ = joint (i ≫ t) (point L) ≫ _
  rw [← Category.assoc, joint, joint, ← Functor.map_comp, prod_comp, stdSimplex.isTerminalObj₀.hom_ext (j ≫ point L')]


private abbrev augValue (K : SSet.{u}) (A : AugmentedSimplexCategory) :=
  (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj (op A)

private abbrev timeOf (A : AugmentedSimplexCategory) (x : augValue interval.{u} A) :
    A ⟶ WithInitial.of ⦋1⦌ :=
  ((terminalAugmentationStdIso ⦋1⦌).hom.app (op A) x).down

private abbrev timeValue (A : AugmentedSimplexCategory) (t : A ⟶ WithInitial.of ⦋1⦌) :
    augValue interval.{u} A :=
  (terminalAugmentationStdIso ⦋1⦌).inv.app (op A) (ULift.up t)

private theorem timeOf_timeValue (A : AugmentedSimplexCategory) (t : A ⟶ WithInitial.of ⦋1⦌) :
    timeOf A (timeValue A t : augValue interval.{u} A) = t := by
  have h := NatTrans.congr_app (terminalAugmentationStdIso.{u} ⦋1⦌).inv_hom_id (op A)
  exact congrArg ULift.down (ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X) h (ULift.up t))

private theorem timeOf_injective (A : AugmentedSimplexCategory) :
    Function.Injective (@timeOf.{u} A) := by
  intro x y h
  apply (mono_iff_injective ((terminalAugmentationStdIso.{u} ⦋1⦌).hom.app (op A))).mp inferInstance
  exact ULift.ext h

private def augPair (K : SSet.{u}) (A : AugmentedSimplexCategory)
    (x : augValue K A) (t : augValue interval.{u} A) : augValue (K ⊗ interval) A := by
  cases A with
  | star => exact PUnit.unit
  | of d => exact (x, t)

private theorem augPair_fst (K : SSet.{u}) (A : AugmentedSimplexCategory)
    (x : augValue K A) (t : augValue interval.{u} A) :
    (LeanFormalizations.Quasicategories.terminalAugmentation.map (CartesianMonoidalCategory.fst K interval)).app (op A)
      (augPair K A x t) = x := by
  cases A with
  | star => exact @Subsingleton.elim PUnit inferInstance _ _
  | of d => rfl

private theorem augPair_snd (K : SSet.{u}) (A : AugmentedSimplexCategory)
    (x : augValue K A) (t : augValue interval.{u} A) :
    (LeanFormalizations.Quasicategories.terminalAugmentation.map (CartesianMonoidalCategory.snd K interval)).app (op A)
      (augPair K A x t) = t := by
  cases A with
  | star => exact @Subsingleton.elim PUnit inferInstance _ _
  | of d => rfl

private abbrev cutIndex (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :=
  joinCutObject (WithInitial.of d.unop) c

private abbrev leftOrdinal (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    AugmentedSimplexCategory :=
  (cutIndex d c).left.1.unop

private abbrev rightOrdinal (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    AugmentedSimplexCategory :=
  (cutIndex d c).left.2.unop

private abbrev cutHom (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    (WithInitial.of d.unop : AugmentedSimplexCategory) ⟶
      leftOrdinal d c ⊗ rightOrdinal d c :=
  (cutIndex d c).hom.unop

private instance cutIndex_hom_isIso (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    IsIso (cutHom d c) := by
  obtain ⟨A, B, e, h⟩ := joinCutObject_eq_mk (WithInitial.of d.unop) c
  change IsIso (cutIndex d c).hom.unop
  unfold cutIndex
  rw [h]
  change IsIso (eqToHom e)
  infer_instance

private abbrev timeLeft {d : SimplexCategoryᵒᵖ} (c : Fin (d.unop.len + 2))
    (t : interval.{u}.obj d) : leftOrdinal d c ⟶ WithInitial.of ⦋1⦌ :=
  by
  letI := cutIndex_hom_isIso d c
  exact AugmentedSimplexCategory.inl (leftOrdinal d c) (rightOrdinal d c) ≫
    @CategoryTheory.inv _ _ _ _ (cutHom d c) (cutIndex_hom_isIso d c) ≫ AugmentedSimplexCategory.inclusion.map t.down

private abbrev timeRight {d : SimplexCategoryᵒᵖ} (c : Fin (d.unop.len + 2))
    (t : interval.{u}.obj d) : rightOrdinal d c ⟶ WithInitial.of ⦋1⦌ :=
  by
  letI := cutIndex_hom_isIso d c
  exact AugmentedSimplexCategory.inr (leftOrdinal d c) (rightOrdinal d c) ≫
    @CategoryTheory.inv _ _ _ _ (cutHom d c) (cutIndex_hom_isIso d c) ≫ AugmentedSimplexCategory.inclusion.map t.down


private theorem application_join_interval {K L : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c)
    {p q : ℕ} (a : K ⟶ Δ[p]) (b : L ⟶ Δ[q])
    (e : ⦋p + q + 1⦌ ⟶ ⦋1⦌) :
    AugmentedSimplexCategory.inclusion.map
      (((joint a b ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫ stdSimplex.map e).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)).down) =
      (cutHom d c) ≫
        (((terminalAugmentationStdIso ⦋p⦌).hom.app (op (leftOrdinal d c))
          ((LeanFormalizations.Quasicategories.terminalAugmentation.map a).app (op (leftOrdinal d c)) z.1)).down ⊗ₘ
         ((terminalAugmentationStdIso ⦋q⦌).hom.app (op (rightOrdinal d c))
          ((LeanFormalizations.Quasicategories.terminalAugmentation.map b).app (op (rightOrdinal d c)) z.2)).down) ≫
        AugmentedSimplexCategory.inclusion.map e := by
  change AugmentedSimplexCategory.inclusion.map
    (((LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom.app d
      ((joint a b).app d (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩))).down ≫ e) = _
  unfold joint
  rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  change
    AugmentedSimplexCategory.inclusion.map
      (((augmentedJoinStdIso.{u} ⦋p⦌ ⦋q⦌).hom.app (op (WithInitial.of d.unop)) _).down ≫ e) = _
  rw [augmentedJoinStdIso_apply_index, Functor.map_comp]
  change (cutHom d c ≫ _) ≫ AugmentedSimplexCategory.inclusion.map e = _
  exact Category.assoc _ _ _


private theorem timeLeft_application_join_interval {K L : SSet.{u}}
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c)
    {p q : ℕ} (a : K ⟶ Δ[p]) (b : L ⟶ Δ[q])
    (e : ⦋p + q + 1⦌ ⟶ ⦋1⦌) :
    timeLeft c ((joint a b ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫ stdSimplex.map e).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) =
      ((terminalAugmentationStdIso ⦋p⦌).hom.app (op (leftOrdinal d c))
          ((LeanFormalizations.Quasicategories.terminalAugmentation.map a).app (op (leftOrdinal d c)) z.1)).down ≫
        AugmentedSimplexCategory.inl (WithInitial.of ⦋p⦌) (WithInitial.of ⦋q⦌) ≫
        AugmentedSimplexCategory.inclusion.map e := by
  dsimp only [timeLeft]
  rw [application_join_interval d c z a b e, IsIso.inv_hom_id_assoc, ← Category.assoc,
    inl_comp_tensorHom, Category.assoc]

private theorem timeRight_application_join_interval {K L : SSet.{u}}
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c)
    {p q : ℕ} (a : K ⟶ Δ[p]) (b : L ⟶ Δ[q])
    (e : ⦋p + q + 1⦌ ⟶ ⦋1⦌) :
    timeRight c ((joint a b ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫ stdSimplex.map e).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) =
      ((terminalAugmentationStdIso ⦋q⦌).hom.app (op (rightOrdinal d c))
          ((LeanFormalizations.Quasicategories.terminalAugmentation.map b).app (op (rightOrdinal d c)) z.2)).down ≫
        AugmentedSimplexCategory.inr (WithInitial.of ⦋p⦌) (WithInitial.of ⦋q⦌) ≫
        AugmentedSimplexCategory.inclusion.map e := by
  dsimp only [timeRight]
  rw [application_join_interval d c z a b e, IsIso.inv_hom_id_assoc, ← Category.assoc,
    inr_comp_tensorHom, Category.assoc]

private theorem time_ext {d : SimplexCategoryᵒᵖ} (c : Fin (d.unop.len + 2))
    {x y : interval.{u}.obj d}
    (hl : timeLeft c x = timeLeft c y) (hr : timeRight c x = timeRight c y) : x = y := by
  have h := tensorObj_hom_ext _ _ hl hr
  rw [cancel_epi] at h
  exact ULift.ext (AugmentedSimplexCategory.inclusion.map_injective h)


private def constantTime (A : AugmentedSimplexCategory) (i : Fin 2) :
    A ⟶ WithInitial.of ⦋1⦌ :=
  (homOrderHomEquiv _ _).symm (OrderHom.const _ i)

private theorem toPoint_comp_endpoint (A : AugmentedSimplexCategory)
    (f : A ⟶ WithInitial.of ⦋0⦌) (i : Fin 2) :
    f ≫ AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ i) =
      constantTime A (i.rev) := by
  apply (homOrderHomEquiv A (WithInitial.of ⦋1⦌)).injective
  rw [homOrderHomEquiv_comp, constantTime, Equiv.apply_symm_apply]
  apply OrderHom.ext
  funext j
  let jj : Fin 1 := homOrderHomEquiv A (WithInitial.of ⦋0⦌) f j
  have hz : jj = 0 := Subsingleton.elim _ _
  change (SimplexCategory.δ i).toOrderHom jj = i.rev
  rw [hz]
  fin_cases i <;> rfl

private theorem timeLeft_appendZero {K L : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c) (t : L ⟶ interval) :
    timeLeft c ((appendZero t).app d (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) =
      constantTime (leftOrdinal d c) 0 := by
  have he := timeLeft_application_join_interval d c z (point K) t (SimplexCategory.σ (0 : Fin 2))
  change timeLeft c ((appendZero t).app d
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) = _ at he
  rw [he]
  have h :
      AugmentedSimplexCategory.inl (.of ⦋0⦌) (.of ⦋1⦌) ≫
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.σ (0 : Fin 2)) =
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (1 : Fin 2)) := by
    change AugmentedSimplexCategory.inclusion.map (_ ≫ _) = _
    congr 1
    decide
  rw [h, toPoint_comp_endpoint]
  rfl

private theorem timeRight_appendZero {K L : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c) (t : L ⟶ interval) :
    timeRight c ((appendZero t).app d (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) =
      timeOf (rightOrdinal d c) ((LeanFormalizations.Quasicategories.terminalAugmentation.map t).app (op (rightOrdinal d c)) z.2) := by
  have he := timeRight_application_join_interval d c z (point K) t (SimplexCategory.σ (0 : Fin 2))
  change timeRight c ((appendZero t).app d
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) = _ at he
  rw [he]
  have h :
      AugmentedSimplexCategory.inr (.of ⦋0⦌) (.of ⦋1⦌) ≫
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _ := by
    change AugmentedSimplexCategory.inclusion.map (_ ≫ _) =
      AugmentedSimplexCategory.inclusion.map (𝟙 _)
    congr 1
    decide
  rw [h, Category.comp_id]

private theorem timeLeft_appendOne {K L : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c) (t : K ⟶ interval) :
    timeLeft c ((appendOne t).app d (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) =
      timeOf (leftOrdinal d c) ((LeanFormalizations.Quasicategories.terminalAugmentation.map t).app (op (leftOrdinal d c)) z.1) := by
  have he := timeLeft_application_join_interval d c z t (point L) (SimplexCategory.σ (1 : Fin 2))
  change timeLeft c ((appendOne t).app d
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) = _ at he
  rw [he]
  have h :
      AugmentedSimplexCategory.inl (.of ⦋1⦌) (.of ⦋0⦌) ≫
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _ := by
    change AugmentedSimplexCategory.inclusion.map (_ ≫ _) =
      AugmentedSimplexCategory.inclusion.map (𝟙 _)
    congr 1
    decide
  rw [h, Category.comp_id]

private theorem timeRight_appendOne {K L : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L d c) (t : K ⟶ interval) :
    timeRight c ((appendOne t).app d (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) =
      constantTime (rightOrdinal d c) 1 := by
  have he := timeRight_application_join_interval d c z t (point L) (SimplexCategory.σ (1 : Fin 2))
  change timeRight c ((appendOne t).app d
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L d ⟨c, z⟩)) = _ at he
  rw [he]
  have h :
      AugmentedSimplexCategory.inr (.of ⦋1⦌) (.of ⦋0⦌) ≫
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.σ (1 : Fin 2)) =
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (0 : Fin 2)) := by
    change AugmentedSimplexCategory.inclusion.map (_ ≫ _) = _
    congr 1
    decide
  rw [h, toPoint_comp_endpoint]
  rfl


private theorem mem_range_regionBefore {K : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2))
    (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K interval d c)
    (t : interval.{u}.obj d) :
    ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, z⟩), t) ∈
      Set.range ((regionBefore K).app d) ↔
        timeRight c t = constantTime (rightOrdinal d c) 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨c', w⟩, rfl⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv (K ⊗ interval) interval d).surjective x
    have h₁ := congrArg Prod.fst hx
    change (joint (CartesianMonoidalCategory.fst K interval) (𝟙 interval)).app d
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c', w⟩) = _ at h₁
    unfold joint at h₁
    rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map] at h₁
    have hc := congrArg Sigma.fst
      ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d).injective h₁)
    change c' = c at hc
    subst c'
    have h₂ := congrArg Prod.snd hx
    change (appendOne (CartesianMonoidalCategory.snd K interval)).app d
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩) = t at h₂
    rw [← h₂, timeRight_appendOne]
  · intro ht
    let w : LeanFormalizations.Quasicategories.simplicialJoinCutTerms (K ⊗ interval) interval d c :=
      (augPair K (leftOrdinal d c) z.1 (timeValue _ (timeLeft c t)), z.2)
    refine ⟨LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩, Prod.ext ?_ ?_⟩
    · change (joint (CartesianMonoidalCategory.fst K interval) (𝟙 interval)).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩) = _
      unfold joint
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
      apply congrArg (fun a ↦ LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, a⟩)
      apply Prod.ext
      · exact augPair_fst K _ _ _
      · simp [w]
    · change (appendOne (CartesianMonoidalCategory.snd K interval)).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩) = _
      apply time_ext c
      · rw [timeLeft_appendOne]
        change timeOf _ ((LeanFormalizations.Quasicategories.terminalAugmentation.map
          (CartesianMonoidalCategory.snd K interval)).app (op (leftOrdinal d c))
            (augPair K (leftOrdinal d c) z.1 (timeValue _ (timeLeft c t)))) = _
        rw [augPair_snd, timeOf_timeValue]
      · rw [timeRight_appendOne, ht]

private theorem mem_range_regionAfter {K : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2))
    (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K interval d c)
    (t : interval.{u}.obj d) :
    ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, z⟩), t) ∈
      Set.range ((regionAfter K).app d) ↔
        timeLeft c t = constantTime (leftOrdinal d c) 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨c', w⟩, rfl⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K (interval ⊗ interval) d).surjective x
    have h₁ := congrArg Prod.fst hx
    change (joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval)).app d
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c', w⟩) = _ at h₁
    unfold joint at h₁
    rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map] at h₁
    have hc := congrArg Sigma.fst
      ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d).injective h₁)
    change c' = c at hc
    subst c'
    have h₂ := congrArg Prod.snd hx
    change (appendZero (CartesianMonoidalCategory.snd interval interval)).app d
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩) = t at h₂
    rw [← h₂, timeLeft_appendZero]
  · intro ht
    let w : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K (interval ⊗ interval) d c :=
      (z.1, augPair interval (rightOrdinal d c) z.2 (timeValue _ (timeRight c t)))
    refine ⟨LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩, Prod.ext ?_ ?_⟩
    · change (joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval)).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩) = _
      unfold joint
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
      apply congrArg (fun a ↦ LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, a⟩)
      apply Prod.ext
      · simp [w]
      · exact augPair_fst interval _ _ _
    · change (appendZero (CartesianMonoidalCategory.snd interval interval)).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩) = _
      apply time_ext c
      · rw [timeLeft_appendZero, ht]
      · rw [timeRight_appendZero]
        change timeOf _ ((LeanFormalizations.Quasicategories.terminalAugmentation.map
          (CartesianMonoidalCategory.snd interval interval)).app (op (rightOrdinal d c))
            (augPair interval (rightOrdinal d c) z.2 (timeValue _ (timeRight c t)))) = _
        rw [augPair_snd, timeOf_timeValue]


private theorem mem_range_endpoint (A : AugmentedSimplexCategory) (t : augValue interval.{u} A) :
    t ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map endpoint).app (op A)) ↔
      timeOf A t = constantTime A 1 := by
  have he (x : augValue (Δ[0] : SSet.{u}) A) :
      timeOf A ((LeanFormalizations.Quasicategories.terminalAugmentation.map endpoint).app (op A) x) =
        constantTime A 1 := by
    cases A with
    | star => exact WithInitial.starInitial.hom_ext _ _
    | of d =>
      change AugmentedSimplexCategory.inclusion.map (x.down ≫ SimplexCategory.δ 0) = _
      rw [Functor.map_comp, toPoint_comp_endpoint]
      rfl
  constructor
  · rintro ⟨x, rfl⟩
    exact he _
  · intro ht
    let x := (LeanFormalizations.Quasicategories.terminalAugmentation.map (point interval.{u})).app (op A) t
    exact ⟨x, timeOf_injective A ((he x).trans ht.symm)⟩

private theorem mem_rightColumn {K : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2))
    (z : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K interval d c)
    (t : interval.{u}.obj d) :
    ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, z⟩), t) ∈
      Set.range ((rightColumn K).app d) ↔ timeOf (rightOrdinal d c) z.2 = constantTime _ 1 := by
  let f := joint (𝟙 K) endpoint
  have h : ((LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, z⟩), t) ∈
        Set.range ((rightColumn K).app d) ↔
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d ⟨c, z⟩) ∈
        Set.range (f.app d) := by
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      exact ⟨a, congrArg Prod.fst h⟩
    · rintro ⟨a, h⟩
      exact ⟨(a, t), Prod.ext h rfl⟩
  rw [h]
  unfold f joint
  rw [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
  refine ⟨fun h ↦ (mem_range_endpoint _ _).1 h.2, fun h ↦ ⟨?_, (mem_range_endpoint _ _).2 h⟩⟩
  exact ⟨z.1, by simp⟩


private theorem timeLeft_or_timeRight {d : SimplexCategoryᵒᵖ} (c : Fin (d.unop.len + 2))
    (t : interval.{u}.obj d) :
    timeLeft c t = constantTime _ 0 ∨ timeRight c t = constantTime _ 1 := by
  let A := leftOrdinal d c
  let B := rightOrdinal d c
  let T : A ⊗ B ⟶ WithInitial.of ⦋1⦌ :=
    @CategoryTheory.inv _ _ _ _ (cutHom d c) (cutIndex_hom_isIso d c) ≫
      AugmentedSimplexCategory.inclusion.map t.down
  have hle (i : Fin (vertexCount A)) (j : Fin (vertexCount B)) :
      homOrderHomEquiv _ _ (timeLeft c t) i ≤ homOrderHomEquiv _ _ (timeRight c t) j := by
    change homOrderHomEquiv _ _ (AugmentedSimplexCategory.inl A B ≫ T) i ≤
      homOrderHomEquiv _ _ (AugmentedSimplexCategory.inr A B ≫ T) j
    have h :
        homOrderHomEquiv _ _ (AugmentedSimplexCategory.inl A B) i ≤
          homOrderHomEquiv _ _ (AugmentedSimplexCategory.inr A B) j := by
      rw [Fin.le_def, homOrderHomEquiv_inl_val, homOrderHomEquiv_inr_val]
      omega
    simpa only [homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply] using
      (homOrderHomEquiv _ _ T).monotone h
  by_cases h : ∀ i : Fin (vertexCount A), homOrderHomEquiv _ _ (timeLeft c t) i = (0 : Fin 2)
  · left
    apply (homOrderHomEquiv _ _).injective
    apply OrderHom.ext
    funext i
    rw [constantTime, Equiv.apply_symm_apply]
    exact h i
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    have e : homOrderHomEquiv _ _ (timeLeft c t) i = (1 : Fin 2) := by
      generalize hh : homOrderHomEquiv _ _ (timeLeft c t) i = a
      fin_cases a
      · exact (hi hh).elim
      · rfl
    apply (homOrderHomEquiv _ _).injective
    apply OrderHom.ext
    funext j
    rw [constantTime, Equiv.apply_symm_apply]
    have h' := hle i j
    rw [e] at h'
    exact le_antisymm (Fin.le_last _) h'

private theorem range_regionBefore_sup_regionAfter (K : SSet.{u}) :
    Subcomplex.range (regionBefore K) ⊔ Subcomplex.range (regionAfter K) = ⊤ := by
  apply top_le_iff.mp
  intro d x _
  obtain ⟨a, t⟩ := x
  obtain ⟨⟨c, p⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d).surjective a
  change _ ∈ Set.range ((regionBefore K).app d) ∨ _ ∈ Set.range ((regionAfter K).app d)
  rw [mem_range_regionBefore, mem_range_regionAfter]
  exact (timeLeft_or_timeRight c t).symm


private theorem augMap_id_apply {K : SSet.{u}} (A : AugmentedSimplexCategory) (x : augValue K A) :
    (LeanFormalizations.Quasicategories.terminalAugmentation.map (𝟙 K)).app (op A) x = x := by
  have h := NatTrans.congr_app
    (CategoryTheory.Functor.map_id LeanFormalizations.Quasicategories.terminalAugmentation K) (op A)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h x

private theorem augProduct_ext {K : SSet.{u}} {A : AugmentedSimplexCategory}
    {x y : augValue (K ⊗ interval) A}
    (h₁ : (LeanFormalizations.Quasicategories.terminalAugmentation.map
      (CartesianMonoidalCategory.fst K interval)).app (op A) x =
        (LeanFormalizations.Quasicategories.terminalAugmentation.map
          (CartesianMonoidalCategory.fst K interval)).app (op A) y)
    (h₂ : (LeanFormalizations.Quasicategories.terminalAugmentation.map
      (CartesianMonoidalCategory.snd K interval)).app (op A) x =
        (LeanFormalizations.Quasicategories.terminalAugmentation.map
          (CartesianMonoidalCategory.snd K interval)).app (op A) y) : x = y := by
  cases A with
  | star => exact @Subsingleton.elim PUnit inferInstance _ _
  | of d => exact Prod.ext h₁ h₂

private instance mono_regionBefore (K : SSet.{u}) : Mono (regionBefore K) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply (mono_iff_injective _).2
  intro x y h
  let e := LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv (K ⊗ interval) interval d
  obtain ⟨⟨c, v⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨c', w⟩, rfl⟩ := e.surjective y
  have ha := congrArg Prod.fst h
  change (joint (CartesianMonoidalCategory.fst K interval) (𝟙 interval)).app d (e ⟨c, v⟩) =
    (joint (CartesianMonoidalCategory.fst K interval) (𝟙 interval)).app d (e ⟨c', w⟩) at ha
  unfold e joint at ha
  rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map] at ha
  have hα := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d).injective ha
  have hcut : c = c' := congrArg Sigma.fst hα
  subst c'
  have hpair := Sigma.mk.inj hα
  have hp : (_, _) = (_, _) := eq_of_heq hpair.2
  have ht := congrArg Prod.snd h
  change (appendOne (CartesianMonoidalCategory.snd K interval)).app d (e ⟨c, v⟩) =
    (appendOne (CartesianMonoidalCategory.snd K interval)).app d (e ⟨c, w⟩) at ht
  have hvw := congrArg (timeLeft c) ht
  unfold e at hvw
  rw [timeLeft_appendOne, timeLeft_appendOne] at hvw
  have hv : v.1 = w.1 := augProduct_ext (congrArg Prod.fst hp) (timeOf_injective _ hvw)
  have hw : v.2 = w.2 := by
    have hb := congrArg Prod.snd hp
    exact (augMap_id_apply _ _).symm.trans (hb.trans (augMap_id_apply _ _))
  rw [show v = w from Prod.ext hv hw]

private instance mono_regionAfter (K : SSet.{u}) : Mono (regionAfter K) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply (mono_iff_injective _).2
  intro x y h
  let e := LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K (interval ⊗ interval) d
  obtain ⟨⟨c, v⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨c', w⟩, rfl⟩ := e.surjective y
  have ha := congrArg Prod.fst h
  change (joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval)).app d (e ⟨c, v⟩) =
    (joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval)).app d (e ⟨c', w⟩) at ha
  unfold e joint at ha
  rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map] at ha
  have hα := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K interval d).injective ha
  have hcut : c = c' := congrArg Sigma.fst hα
  subst c'
  have hpair := Sigma.mk.inj hα
  have hp : (_, _) = (_, _) := eq_of_heq hpair.2
  have ht := congrArg Prod.snd h
  change (appendZero (CartesianMonoidalCategory.snd interval interval)).app d (e ⟨c, v⟩) =
    (appendZero (CartesianMonoidalCategory.snd interval interval)).app d (e ⟨c, w⟩) at ht
  have hvw := congrArg (timeRight c) ht
  unfold e at hvw
  rw [timeRight_appendZero, timeRight_appendZero] at hvw
  have hv : v.2 = w.2 := augProduct_ext (congrArg Prod.snd hp) (timeOf_injective _ hvw)
  have hw : v.1 = w.1 := by
    have hb := congrArg Prod.fst hp
    exact (augMap_id_apply _ _).symm.trans (hb.trans (augMap_id_apply _ _))
  rw [show v = w from Prod.ext hw hv]


private abbrev beforeRight (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) Δ[0] ⟶
      LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) interval :=
  joint (𝟙 _) endpoint

private abbrev beforeRightToColumn (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) Δ[0] ⟶
      LeanFormalizations.Quasicategories.simplicialJoin K Δ[0] ⊗ interval :=
  CartesianMonoidalCategory.lift (joint (CartesianMonoidalCategory.fst K interval) (𝟙 _))
    (appendOne (CartesianMonoidalCategory.snd K interval))

private theorem beforeRight_comm (K : SSet.{u}) :
    beforeRight K ≫ regionBefore K = beforeRightToColumn K ≫ rightColumn K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionBefore, beforeRightToColumn, rightColumn, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_fst]
    simp only [beforeRight, joint, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  · simp only [regionBefore, beforeRightToColumn, rightColumn, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_snd]
    rw [beforeRight, appendOne_naturality, Category.id_comp]

private instance mono_beforeRight (K : SSet.{u}) : Mono (beforeRight K) :=
  LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _

private instance mono_rightColumn (K : SSet.{u}) : Mono (rightColumn K) := by
  have hm : Mono (joint (𝟙 K) endpoint) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  rw [NatTrans.mono_iff_mono_app] at hm ⊢
  intro d
  apply (mono_iff_injective _).2
  intro x y h
  have ha := congrArg (fun z : (squareShape K).obj d ↦ z.1) h
  have hb := congrArg (fun z : (squareShape K).obj d ↦ z.2) h
  exact Prod.ext ((mono_iff_injective _).1 (hm d) ha) hb

private theorem range_before_inf_column (K : SSet.{u}) :
    Subcomplex.range (regionBefore K) ⊓ Subcomplex.range (rightColumn K) =
      Subcomplex.range (beforeRight K ≫ regionBefore K) := by
  ext d x
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨⟨a, rfl⟩, ha⟩
    obtain ⟨⟨c, w⟩, rfl⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv (K ⊗ interval) interval d).surjective a
    change ((_, _) : (squareShape K).obj d) ∈ Set.range ((rightColumn K).app d) at ha
    have ha' : timeOf (rightOrdinal d c) w.2 = constantTime _ 1 := by
      change ((joint (CartesianMonoidalCategory.fst K interval) (𝟙 interval)).app d
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv _ _ d ⟨c, w⟩), _) ∈
          Set.range ((rightColumn K).app d) at ha
      unfold joint at ha
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map, mem_rightColumn] at ha
      rw [augMap_id_apply] at ha
      exact ha
    have hr : (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
        (K ⊗ interval) interval d ⟨c, w⟩) ∈ Set.range ((beforeRight K).app d) := by
      unfold beforeRight joint
      rw [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
      exact ⟨⟨w.1, by simp⟩, (mem_range_endpoint _ _).2 ha'⟩
    obtain ⟨y, hy⟩ := hr
    exact ⟨y, congrArg ((regionBefore K).app d) hy⟩
  · rintro ⟨a, rfl⟩
    refine ⟨⟨(beforeRight K).app d a, rfl⟩, ?_⟩
    rw [beforeRight_comm]
    exact ⟨(beforeRightToColumn K).app d a, rfl⟩

private abbrev beforeToOmit (K : SSet.{u}) : LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) interval ⟶ (omitCorner K : SSet.{u}) :=
  (omitCorner K).lift (regionBefore K) le_sup_right

private abbrev columnToOmit (K : SSet.{u}) : LeanFormalizations.Quasicategories.simplicialJoin K Δ[0] ⊗ interval ⟶ (omitCorner K : SSet.{u}) :=
  (omitCorner K).lift (rightColumn K) le_sup_left

private theorem isPushout_omitCorner (K : SSet.{u}) :
    IsPushout (beforeRight K) (beforeRightToColumn K) (beforeToOmit K) (columnToOmit K) :=
  Subcomplex.isPushout_of_range_sup_inf ⟨beforeRight_comm K⟩
    (sup_comm _ _) (range_before_inf_column K)


private theorem timeOf_of_eq_constant {d : SimplexCategory} (t : interval.{u}.obj (op d)) (i : Fin 2) :
    timeOf (WithInitial.of d) t = constantTime (WithInitial.of d) i ↔
      ∀ j : Fin (d.len + 1), t.down.toOrderHom j = i := by
  let e := homOrderHomEquiv (WithInitial.of d) (WithInitial.of ⦋1⦌)
  have h₀ : e (constantTime (WithInitial.of d) i) = OrderHom.const _ i := Equiv.apply_symm_apply _ _
  have h₁ : e (timeOf (WithInitial.of d) t) = t.down.toOrderHom := rfl
  constructor
  · intro h j
    exact congrArg (fun f ↦ f j) (h₁.symm.trans ((congrArg e h).trans h₀))
  · intro h
    exact e.injective (h₁.trans ((OrderHom.ext _ _ (funext h)).trans h₀.symm))

private theorem mem_range_productSquareCospan (A : AugmentedSimplexCategory)
    (z : augValue (interval.{u} ⊗ interval) A) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map
      productSquareCospan).app (op A)) ↔
      timeOf A ((LeanFormalizations.Quasicategories.terminalAugmentation.map
        (CartesianMonoidalCategory.fst interval interval)).app (op A) z) = constantTime A 1 ∨
      timeOf A ((LeanFormalizations.Quasicategories.terminalAugmentation.map
        (CartesianMonoidalCategory.snd interval interval)).app (op A) z) = constantTime A 1 := by
  cases A with
  | star =>
    have ht (x : augValue interval.{u} .star) : timeOf .star x = constantTime .star 1 :=
      WithInitial.starInitial.hom_ext _ _
    exact ⟨fun _ ↦ Or.inl (ht _), fun _ ↦ ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩⟩
  | of d =>
    change z ∈ Set.range (productSquareCospan.app (op d)) ↔
      timeOf (WithInitial.of d) z.1 = constantTime _ 1 ∨
        timeOf (WithInitial.of d) z.2 = constantTime _ 1
    rw [timeOf_of_eq_constant, timeOf_of_eq_constant]
    have hb (a : interval.{u}.obj (op d)) :
        (SSet.ι₁.app (op d) a).2 = SSet.stdSimplex.const 1 1 (op d) := by rfl
    have hr (a : interval.{u}.obj (op d)) :
        ((CartesianMonoidalCategory.lift
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 interval)).app (op d) a).1 =
            SSet.stdSimplex.const 1 1 (op d) := by rfl
    constructor
    · rintro ⟨a, rfl⟩
      have sq := (SSet.horn₂₂.isPushout.{u}).map ((evaluation _ _).obj (op d))
      rcases Types.eq_or_eq_of_isPushout sq a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · right
        change ∀ j, ((SSet.horn₂₂.ι₀₂ ≫ productSquareCospan).app (op d) b).2.down.toOrderHom j = 1
        rw [productSquareCospan_first, hb]
        intro j
        rfl
      · left
        change ∀ j, ((SSet.horn₂₂.ι₁₂ ≫ productSquareCospan).app (op d) b).1.down.toOrderHom j = 1
        rw [productSquareCospan_second, hr]
        intro j
        rfl
    · rintro (h | h)
      · refine ⟨SSet.horn₂₂.ι₁₂.app (op d) z.2, ?_⟩
        change (SSet.horn₂₂.ι₁₂ ≫ productSquareCospan).app (op d) z.2 = z
        rw [productSquareCospan_second]
        exact (Prod.ext (hr z.2) rfl).trans
          (Prod.ext (stdSimplex.ext _ _ (fun j ↦ (h j).symm)) rfl)
      · refine ⟨SSet.horn₂₂.ι₀₂.app (op d) z.1, ?_⟩
        change (SSet.horn₂₂.ι₀₂ ≫ productSquareCospan).app (op d) z.1 = z
        rw [productSquareCospan_first]
        exact (Prod.ext rfl (hb z.1)).trans
          (Prod.ext rfl (stdSimplex.ext _ _ (fun j ↦ (h j).symm)))


private abbrev coneFace (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin K Λ[2, 2] ⟶
      LeanFormalizations.Quasicategories.simplicialJoin K (interval ⊗ interval) :=
  joint (𝟙 K) productSquareCospan

private instance mono_productSquareCospan : Mono productSquareCospan.{u} := by
  unfold productSquareCospan
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinInr
      (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) := mono_inr _ _
  infer_instance

private instance mono_coneFace (K : SSet.{u}) : Mono (coneFace K) :=
  LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _

private theorem mem_regionAfter_omit (K : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (x : (LeanFormalizations.Quasicategories.simplicialJoin K (interval ⊗ interval)).obj d) :
    (regionAfter K).app d x ∈ (omitCorner K).obj d ↔ x ∈ Set.range ((coneFace K).app d) := by
  obtain ⟨⟨c, w⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K (interval ⊗ interval) d).surjective x
  let e := LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K (interval ⊗ interval) d
  let p := (regionAfter K).app d (e ⟨c, w⟩)
  change p ∈ Set.range ((rightColumn K).app d) ∨ p ∈ Set.range ((regionBefore K).app d) ↔ _
  change
    ((joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval)).app d (e ⟨c, w⟩),
      (appendZero (CartesianMonoidalCategory.snd interval interval)).app d (e ⟨c, w⟩)) ∈
      Set.range ((rightColumn K).app d) ∨
    ((joint (𝟙 K) (CartesianMonoidalCategory.fst interval interval)).app d (e ⟨c, w⟩),
      (appendZero (CartesianMonoidalCategory.snd interval interval)).app d (e ⟨c, w⟩)) ∈
      Set.range ((regionBefore K).app d) ↔ _
  unfold e joint coneFace
  rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map,
    mem_rightColumn, mem_range_regionBefore, timeRight_appendZero,
    LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff, mem_range_productSquareCospan]
  exact ⟨fun h ↦ ⟨⟨w.1, augMap_id_apply _ _⟩, h⟩, And.right⟩

private theorem omit_sup_regionAfter (K : SSet.{u}) :
    omitCorner K ⊔ Subcomplex.range (regionAfter K) = ⊤ := by
  apply top_le_iff.mp
  rw [← range_regionBefore_sup_regionAfter K]
  exact sup_le_sup le_sup_right le_rfl

private theorem omit_inf_regionAfter (K : SSet.{u}) :
    omitCorner K ⊓ Subcomplex.range (regionAfter K) =
      Subcomplex.range (coneFace K ≫ regionAfter K) := by
  ext d z
  change (z ∈ (omitCorner K).obj d ∧ z ∈ Set.range ((regionAfter K).app d)) ↔
    z ∈ Set.range ((coneFace K ≫ regionAfter K).app d)
  constructor
  · rintro ⟨hz, ⟨x, rfl⟩⟩
    obtain ⟨a, ha⟩ := (mem_regionAfter_omit K d x).1 hz
    exact ⟨a, congrArg ((regionAfter K).app d) ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(mem_regionAfter_omit K d _).2 ⟨a, rfl⟩, ⟨(coneFace K).app d a, rfl⟩⟩

private abbrev coneFaceToOmit (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin K Λ[2, 2] ⟶ (omitCorner K : SSet.{u}) :=
  (omitCorner K).lift (coneFace K ≫ regionAfter K) ((omit_inf_regionAfter K).symm.trans_le inf_le_left)

private theorem isPushout_omitCorner_glue (K : SSet.{u}) :
    IsPushout (coneFaceToOmit K) (coneFace K) (omitCorner K).ι (regionAfter K) := by
  let P := squareShape K
  have h₀ : coneFaceToOmit K ≫ (omitCorner K).ι = coneFace K ≫ regionAfter K :=
    Subcomplex.lift_ι _ _
  have hRange : Subcomplex.range (omitCorner K).ι = omitCorner K := by
    ext d z
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have : Mono (coneFaceToOmit K ≫ (omitCorner K).ι) := by
    rw [h₀]
    infer_instance
  let h : IsPushout (coneFaceToOmit K) (coneFace K)
      ((⊤ : P.Subcomplex).lift (omitCorner K).ι le_top)
      ((⊤ : P.Subcomplex).lift (regionAfter K) le_top) :=
    Subcomplex.isPushout_of_range_sup_inf ⟨h₀⟩
      (by rw [hRange, omit_sup_regionAfter])
      (by rw [hRange, h₀, omit_inf_regionAfter])
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (⊤ : P.Subcomplex).ι)
    (by simp) (by simp) (by simp) (by simp)

end TimeCoordinate


section SliceComparison

set_option backward.isDefEq.respectTransparency false


open MonoidalClosed CartesianMonoidalCategory MorphismProperty

private abbrev arrowObj (X : SSet.{u}) : SSet.{u} := (ihom interval).obj X

private def asCylinder {K X : SSet.{u}} (a : K ⟶ arrowObj X) : K ⊗ interval ⟶ X :=
  (β_ K interval).hom ≫ uncurry a

private def asArrow {K X : SSet.{u}} (a : K ⊗ interval ⟶ X) : K ⟶ arrowObj X :=
  curry ((β_ K interval).inv ≫ a)

private theorem asCylinder_asArrow {K X : SSet.{u}} (a : K ⊗ interval ⟶ X) :
    asCylinder (asArrow a) = a := by
  rw [asCylinder, asArrow, uncurry_curry, Iso.hom_inv_id_assoc]

private theorem asArrow_asCylinder {K X : SSet.{u}} (a : K ⟶ arrowObj X) :
    asArrow (asCylinder a) = a := by
  rw [asArrow, asCylinder, Iso.inv_hom_id_assoc, curry_uncurry]

private theorem asCylinder_natural {K L X : SSet.{u}} (i : K ⟶ L) (a : L ⟶ arrowObj X) :
    asCylinder (i ≫ a) = (i ▷ interval) ≫ asCylinder a := by
  rw [asCylinder, asCylinder, uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc]

private theorem asCylinder_arrowEndpoint {K X : SSet.{u}} (a : K ⟶ arrowObj X) :
    SSet.ι₁ ≫ asCylinder a = a ≫ arrowEndpoint X 1 := by
  rw [asCylinder, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
  rw [← curry_arrowEndpoint, curry_uncurry]

private def cylinderSliceChart {P X K : SSet.{u}} (a : P ⟶ arrowObj X) :
    (K ⟶ simplicialOvercategory a) ≃
      { h : (LeanFormalizations.Quasicategories.simplicialJoin K P) ⊗ interval ⟶ X //
        (LeanFormalizations.Quasicategories.simplicialJoinInr K P ▷ interval) ≫ h = asCylinder a } := by
  refine (simplicialOvercategoryHomEquiv a K).trans ?_
  exact
    { toFun := fun y ↦ ⟨asCylinder y.val, (asCylinder_natural _ _).symm.trans (congrArg asCylinder y.property)⟩
      invFun := fun y ↦ ⟨asArrow y.val, by
        have h := (asCylinder_natural (LeanFormalizations.Quasicategories.simplicialJoinInr K P) (asArrow y.val)).trans
          (by rw [asCylinder_asArrow, y.property])
        change LeanFormalizations.Quasicategories.simplicialJoinInr K P ≫ asArrow y.val = a
        simpa only [asArrow_asCylinder] using congrArg asArrow h⟩
      left_inv := fun _ ↦ Subtype.ext (asArrow_asCylinder _)
      right_inv := fun _ ↦ Subtype.ext (asCylinder_asArrow _) }


private theorem cylinderSliceChart_natural {P X K L : SSet.{u}} (a : P ⟶ arrowObj X)
    (i : K ⟶ L) (v : L ⟶ simplicialOvercategory a) :
    (cylinderSliceChart a (i ≫ v)).val = (joint i (𝟙 P) ▷ interval) ≫ (cylinderSliceChart a v).val := by
  change asCylinder (simplicialOvercategoryHomEquiv a K (i ≫ v)).val = _
  rw [simplicialOvercategoryHomEquiv_naturality, asCylinder_natural]
  rfl

private theorem cylinderSliceChart_restrict {P P' X K : SSet.{u}}
    (a : P ⟶ arrowObj X) (i : P' ⟶ P) (v : K ⟶ simplicialOvercategory a) :
    (cylinderSliceChart (i ≫ a)
        (v ≫ simplicialOvercategoryRestrict (r := i ≫ a) i rfl)).val =
      (joint (𝟙 K) i ▷ interval) ≫ (cylinderSliceChart a v).val := by
  change asCylinder (simplicialOvercategoryHomEquiv (i ≫ a) K
    (v ≫ simplicialOvercategoryRestrict i rfl)).val = _
  rw [simplicialOvercategoryHomEquiv_restrict, asCylinder_natural]
  rfl

private theorem cylinderSliceChart_end {P X K : SSet.{u}} (a : P ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory a) :
    (simplicialOvercategoryHomEquiv (a ≫ arrowEndpoint X 1) K
      (v ≫ simplicialOvercategoryPostcomp a (arrowEndpoint X 1))).val =
      SSet.ι₁ ≫ (cylinderSliceChart a v).val := by
  rw [simplicialOvercategoryHomEquiv_postcomp]
  exact (asCylinder_arrowEndpoint _).symm

private abbrev lastArrow {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    (Δ[0] : SSet.{u}) ⟶ arrowObj X := endpoint ≫ F

private abbrev targetEdge {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    interval ⟶ X := F ≫ arrowEndpoint X 1

private abbrev targetVertex {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    (Δ[0] : SSet.{u}) ⟶ X := endpoint ≫ targetEdge F

private abbrev endRestrict {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    simplicialOvercategory (targetEdge F) ⟶ simplicialOvercategory (targetVertex F) :=
  simplicialOvercategoryRestrict endpoint rfl

private theorem appendOne_inr {K L : SSet.{u}} (t : K ⟶ interval) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K L ≫ appendOne t = point L ≫ endpoint := by
  unfold appendOne joint
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
  congr 1
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = endpoint
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  decide

private theorem beforeRightToColumn_inr (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (K ⊗ interval) Δ[0] ≫ beforeRightToColumn K =
      SSet.ι₁ ≫ (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ▷ interval) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [beforeRightToColumn, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst, SSet.ι₁, CartesianMonoidalCategory.lift_fst_assoc]
    unfold joint
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  · simp only [beforeRightToColumn, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd, SSet.ι₁]
    rw [appendOne_inr]
    unfold endpoint
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]


private theorem asCylinder_postcomp {K X Y : SSet.{u}} (a : K ⟶ arrowObj X) (p : X ⟶ Y) :
    asCylinder (a ≫ (ihom interval).map p) = asCylinder a ≫ p := by
  rw [asCylinder, uncurry_natural_right, ← Category.assoc]
  rfl

private theorem beforeRightToColumn_natural {K L : SSet.{u}} (i : K ⟶ L) :
    joint (i ▷ interval) (𝟙 Δ[0]) ≫ beforeRightToColumn L =
      beforeRightToColumn K ≫ (joint i (𝟙 Δ[0]) ▷ interval) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [beforeRightToColumn, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    simp only [joint, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id,
      CartesianMonoidalCategory.whiskerRight_fst]
  · simp only [beforeRightToColumn, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd]
    rw [appendOne_naturality, CartesianMonoidalCategory.whiskerRight_snd]

private def columnProbe {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (a : K ⟶ simplicialOvercategory (lastArrow F)) :
    K ⊗ interval ⟶ simplicialOvercategory (targetVertex F) :=
  (simplicialOvercategoryHomEquiv (targetVertex F) (K ⊗ interval)).symm
    ⟨beforeRightToColumn K ≫ (cylinderSliceChart (lastArrow F) a).val, by
      change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ _ = _
      rw [← Category.assoc, beforeRightToColumn_inr, Category.assoc,
        (cylinderSliceChart (lastArrow F) a).property, asCylinder_arrowEndpoint]
      exact Category.assoc _ _ _⟩

private theorem columnProbe_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (a : K ⟶ simplicialOvercategory (lastArrow F)) :
    (simplicialOvercategoryHomEquiv (targetVertex F) (K ⊗ interval) (columnProbe F a)).val =
      beforeRightToColumn K ≫ (cylinderSliceChart (lastArrow F) a).val := by
  rw [columnProbe, Equiv.apply_symm_apply]

private theorem columnProbe_natural {X K L : SSet.{u}} (F : interval ⟶ arrowObj X)
    (i : K ⟶ L) (a : L ⟶ simplicialOvercategory (lastArrow F)) :
    columnProbe F (i ≫ a) = (i ▷ interval) ≫ columnProbe F a := by
  apply (simplicialOvercategoryHomEquiv (targetVertex F) (K ⊗ interval)).injective
  apply Subtype.ext
  rw [columnProbe_chart, simplicialOvercategoryHomEquiv_naturality, columnProbe_chart,
    cylinderSliceChart_natural]
  change beforeRightToColumn K ≫ (joint i (𝟙 Δ[0]) ▷ interval) ≫ _ =
    joint (i ▷ interval) (𝟙 Δ[0]) ≫ beforeRightToColumn L ≫ _
  rw [← Category.assoc, ← beforeRightToColumn_natural, Category.assoc]

private def columnCurry {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    simplicialOvercategory (lastArrow F) ⟶ arrowObj (simplicialOvercategory (targetVertex F)) :=
  asArrow (columnProbe F (𝟙 _))

private theorem columnCurry_associated {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (a : K ⟶ simplicialOvercategory (lastArrow F)) :
    asCylinder (a ≫ columnCurry F) = columnProbe F a := by
  rw [asCylinder_natural, columnCurry, asCylinder_asArrow, ← columnProbe_natural, Category.comp_id]

/-- Maps into the intermediate slice agree on the common cylinder over the final vertex. -/
private abbrev cornerComparison {X : SSet.{u}} (F : interval ⟶ arrowObj X) :=
  pullback (columnCurry F) ((ihom interval).map (endRestrict F))

private abbrev columnLeg {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    cornerComparison F ⟶ simplicialOvercategory (lastArrow F) :=
  pullback.fst _ _

private abbrev beforeLeg {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    cornerComparison F ⟶ arrowObj (simplicialOvercategory (targetEdge F)) :=
  pullback.snd _ _

private theorem cornerCompatible {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    columnProbe F (v ≫ columnLeg F) =
      asCylinder (v ≫ beforeLeg F) ≫ endRestrict F := by
  rw [← columnCurry_associated, Category.assoc, pullback.condition, ← Category.assoc, asCylinder_postcomp]

private def cornerBeforeChart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) interval ⟶ X :=
  (simplicialOvercategoryHomEquiv (targetEdge F) (K ⊗ interval)
    (asCylinder (v ≫ beforeLeg F))).val

private def cornerColumnChart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    LeanFormalizations.Quasicategories.simplicialJoin K Δ[0] ⊗ interval ⟶ X :=
  (cylinderSliceChart (lastArrow F) (v ≫ columnLeg F)).val

private theorem cornerCharts_agree {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    beforeRight K ≫ cornerBeforeChart F v = beforeRightToColumn K ≫ cornerColumnChart F v := by
  have h := congrArg (fun z ↦
    (simplicialOvercategoryHomEquiv (targetVertex F) (K ⊗ interval) z).val) (cornerCompatible F v)
  rw [columnProbe_chart, simplicialOvercategoryHomEquiv_restrict] at h
  exact h.symm

private def cornerChart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) : (omitCorner K : SSet.{u}) ⟶ X :=
  (isPushout_omitCorner K).desc (cornerBeforeChart F v) (cornerColumnChart F v)
    (cornerCharts_agree F v)

@[reassoc]
private theorem beforeToOmit_cornerChart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    beforeToOmit K ≫ cornerChart F v = cornerBeforeChart F v :=
  (isPushout_omitCorner K).inl_desc _ _ _

@[reassoc]
private theorem columnToOmit_cornerChart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    columnToOmit K ≫ cornerChart F v = cornerColumnChart F v :=
  (isPushout_omitCorner K).inr_desc _ _ _


private theorem cornerBeforeChart_inr {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (K ⊗ interval) interval ≫
      cornerBeforeChart F v = targetEdge F :=
  (simplicialOvercategoryHomEquiv (targetEdge F) (K ⊗ interval)
    (asCylinder (v ≫ beforeLeg F))).property

private theorem cornerColumnChart_inr {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ▷ interval) ≫
      cornerColumnChart F v = asCylinder (lastArrow F) :=
  (cylinderSliceChart (lastArrow F) (v ≫ columnLeg F)).property

private def cornerOfArms {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (b : LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) interval ⟶ X)
    (a : LeanFormalizations.Quasicategories.simplicialJoin K Δ[0] ⊗ interval ⟶ X)
    (hb : LeanFormalizations.Quasicategories.simplicialJoinInr (K ⊗ interval) interval ≫ b = targetEdge F)
    (ha : (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ▷ interval) ≫ a =
      asCylinder (lastArrow F))
    (he : beforeRight K ≫ b = beforeRightToColumn K ≫ a) : K ⟶ cornerComparison F := by
  let a' := (cylinderSliceChart (lastArrow F)).symm ⟨a, ha⟩
  let b' := (simplicialOvercategoryHomEquiv (targetEdge F) (K ⊗ interval)).symm ⟨b, hb⟩
  refine pullback.lift a' (asArrow b') ?_
  have inj : Function.Injective (fun f : K ⟶ arrowObj (simplicialOvercategory (targetVertex F)) ↦
      asCylinder f) := Function.LeftInverse.injective asArrow_asCylinder
  apply inj
  change asCylinder (a' ≫ columnCurry F) = asCylinder (asArrow b' ≫ (ihom interval).map (endRestrict F))
  rw [columnCurry_associated, asCylinder_postcomp, asCylinder_asArrow]
  apply (simplicialOvercategoryHomEquiv (targetVertex F) (K ⊗ interval)).injective
  apply Subtype.ext
  rw [columnProbe_chart, simplicialOvercategoryHomEquiv_restrict]
  simp only [a', b', Equiv.apply_symm_apply]
  exact he.symm

private theorem cornerChart_ofArms {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (b : LeanFormalizations.Quasicategories.simplicialJoin (K ⊗ interval) interval ⟶ X)
    (a : LeanFormalizations.Quasicategories.simplicialJoin K Δ[0] ⊗ interval ⟶ X)
    (hb : LeanFormalizations.Quasicategories.simplicialJoinInr (K ⊗ interval) interval ≫ b = targetEdge F)
    (ha : (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ▷ interval) ≫ a =
      asCylinder (lastArrow F))
    (he : beforeRight K ≫ b = beforeRightToColumn K ≫ a) :
    cornerChart F (cornerOfArms F b a hb ha he) = (isPushout_omitCorner K).desc b a he := by
  apply (isPushout_omitCorner K).hom_ext
  · rw [beforeToOmit_cornerChart, (isPushout_omitCorner K).inl_desc, cornerBeforeChart]
    simp only [cornerOfArms, beforeLeg, pullback.lift_snd, asCylinder_asArrow,
      Equiv.apply_symm_apply]
  · rw [columnToOmit_cornerChart, (isPushout_omitCorner K).inr_desc, cornerColumnChart]
    simp only [cornerOfArms, columnLeg, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem cornerChart_injective {X K : SSet.{u}} (F : interval ⟶ arrowObj X) :
    Function.Injective (fun v : K ⟶ cornerComparison F ↦ cornerChart F v) := by
  intro v w h
  change cornerChart F v = cornerChart F w at h
  apply pullback.hom_ext
  · apply (cylinderSliceChart (lastArrow F)).injective
    apply Subtype.ext
    change cornerColumnChart F v = cornerColumnChart F w
    rw [← columnToOmit_cornerChart, ← columnToOmit_cornerChart, h]
  · have ha : cornerBeforeChart F v = cornerBeforeChart F w := by
      rw [← beforeToOmit_cornerChart, ← beforeToOmit_cornerChart, h]
    have hb := (simplicialOvercategoryHomEquiv (targetEdge F) (K ⊗ interval)).injective
      (Subtype.ext ha)
    exact (asArrow_asCylinder _).symm.trans ((congrArg asArrow hb).trans (asArrow_asCylinder _))


private abbrev squareMap {K L : SSet.{u}} (i : K ⟶ L) :
    squareShape K ⟶ squareShape L :=
  joint i (𝟙 interval) ▷ interval

private theorem regionBefore_natural {K L : SSet.{u}} (i : K ⟶ L) :
    regionBefore K ≫ squareMap i = joint (i ▷ interval) (𝟙 interval) ≫ regionBefore L := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionBefore, squareMap, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    simp only [joint, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id,
      CartesianMonoidalCategory.whiskerRight_fst]
  · simp only [regionBefore, squareMap, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd]
    rw [appendOne_naturality, CartesianMonoidalCategory.whiskerRight_snd]

private theorem regionAfter_natural {K L : SSet.{u}} (i : K ⟶ L) :
    regionAfter K ≫ squareMap i = joint i (𝟙 (interval ⊗ interval)) ≫ regionAfter L := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionAfter, squareMap, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    simp only [joint, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  · simp only [regionAfter, squareMap, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd]
    rw [appendZero_naturality, Category.id_comp]

private theorem rightColumn_natural {K L : SSet.{u}} (i : K ⟶ L) :
    rightColumn K ≫ squareMap i = (joint i (𝟙 (Δ[0] : SSet.{u})) ▷ interval) ≫ rightColumn L := by
  simp only [rightColumn, squareMap, ← comp_whiskerRight, joint,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

private def omitMap {K L : SSet.{u}} (i : K ⟶ L) :
    (omitCorner K : SSet.{u}) ⟶ omitCorner L :=
  (isPushout_omitCorner K).desc
    (joint (i ▷ interval) (𝟙 interval) ≫ beforeToOmit L)
    ((joint i (𝟙 (Δ[0] : SSet.{u})) ▷ interval) ≫ columnToOmit L) (by
      apply (cancel_mono (omitCorner L).ι).1
      simp only [Category.assoc, Subcomplex.lift_ι, ← regionBefore_natural, ← rightColumn_natural]
      rw [← Category.assoc, ← Category.assoc, beforeRight_comm])

@[reassoc]
private theorem beforeToOmit_omitMap {K L : SSet.{u}} (i : K ⟶ L) :
    beforeToOmit K ≫ omitMap i = joint (i ▷ interval) (𝟙 interval) ≫ beforeToOmit L :=
  (isPushout_omitCorner K).inl_desc _ _ _

@[reassoc]
private theorem columnToOmit_omitMap {K L : SSet.{u}} (i : K ⟶ L) :
    columnToOmit K ≫ omitMap i = (joint i (𝟙 (Δ[0] : SSet.{u})) ▷ interval) ≫ columnToOmit L :=
  (isPushout_omitCorner K).inr_desc _ _ _

@[reassoc]
private theorem omitMap_ι {K L : SSet.{u}} (i : K ⟶ L) :
    omitMap i ≫ (omitCorner L).ι = (omitCorner K).ι ≫ squareMap i := by
  apply (isPushout_omitCorner K).hom_ext
  · rw [beforeToOmit_omitMap_assoc, Subcomplex.lift_ι, ← Category.assoc (beforeToOmit K),
      Subcomplex.lift_ι, regionBefore_natural]
  · rw [columnToOmit_omitMap_assoc, Subcomplex.lift_ι, ← Category.assoc (columnToOmit K),
      Subcomplex.lift_ι, rightColumn_natural]

private theorem coneFaceToOmit_natural {K L : SSet.{u}} (i : K ⟶ L) :
    coneFaceToOmit K ≫ omitMap i = joint i (𝟙 (Λ[2, 2] : SSet.{u})) ≫ coneFaceToOmit L := by
  apply (cancel_mono (omitCorner L).ι).1
  rw [Category.assoc, omitMap_ι, ← Category.assoc (coneFaceToOmit K)]
  rw [(isPushout_omitCorner_glue K).w, Category.assoc, regionAfter_natural,
    Category.assoc, (isPushout_omitCorner_glue L).w, ← Category.assoc]
  simp only [← Category.assoc, coneFace, joint, ← CategoryTheory.Functor.map_comp, prod_comp,
    Category.id_comp, Category.comp_id]

private theorem cornerChart_natural {X K L : SSet.{u}} (F : interval ⟶ arrowObj X)
    (i : K ⟶ L) (v : L ⟶ cornerComparison F) :
    cornerChart F (i ≫ v) = omitMap i ≫ cornerChart F v := by
  apply (isPushout_omitCorner K).hom_ext
  · rw [beforeToOmit_cornerChart, beforeToOmit_omitMap_assoc, beforeToOmit_cornerChart,
      cornerBeforeChart, cornerBeforeChart, Category.assoc, asCylinder_natural,
      simplicialOvercategoryHomEquiv_naturality]
    rfl
  · rw [columnToOmit_cornerChart, columnToOmit_omitMap_assoc, columnToOmit_cornerChart,
      cornerColumnChart, cornerColumnChart, Category.assoc, cylinderSliceChart_natural]

private theorem appendZero_inr {K L : SSet.{u}} (t : L ⟶ interval) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K L ≫ appendZero t = t := by
  unfold appendZero joint
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] interval),
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change t ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = t
  rw [← CategoryTheory.Functor.map_comp, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫
    SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide, CategoryTheory.Functor.map_id, Category.comp_id]

private abbrev squareTail (K : SSet.{u}) : interval ⊗ interval ⟶ squareShape K :=
  LeanFormalizations.Quasicategories.simplicialJoinInr K interval ▷ interval

private theorem regionAfter_inr (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K (interval ⊗ interval) ≫
      regionAfter K = squareTail K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionAfter, squareTail, Category.assoc, lift_fst, whiskerRight_fst, joint,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
  · simp only [regionAfter, squareTail, Category.assoc, lift_snd, whiskerRight_snd, appendZero_inr]

private theorem regionBefore_inr (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (K ⊗ interval) interval ≫
      regionBefore K = SSet.ι₁ ≫ squareTail K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionBefore, squareTail, Category.assoc, lift_fst, whiskerRight_fst, joint,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      SSet.ι₁, lift_fst_assoc]
  · simp only [regionBefore, squareTail, Category.assoc, lift_snd, whiskerRight_snd,
      appendOne_inr, SSet.ι₁]
    unfold endpoint
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem rightColumn_inr (K : SSet.{u}) :
    (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ▷ interval) ≫
      rightColumn K = (endpoint ▷ interval) ≫ squareTail K := by
  rw [rightColumn, squareTail, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (fun f ↦ f ▷ interval)
    (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K) endpoint)

private def cornerTail (K : SSet.{u}) : (Λ[2, 2] : SSet.{u}) ⟶ (omitCorner K : SSet.{u}) :=
  LeanFormalizations.Quasicategories.simplicialJoinInr K Λ[2, 2] ≫ coneFaceToOmit K

private theorem cornerTail_ι (K : SSet.{u}) :
    cornerTail K ≫ (omitCorner K).ι = productSquareCospan ≫ squareTail K := by
  simp only [cornerTail, Category.assoc, Subcomplex.lift_ι]
  rw [← Category.assoc, coneFace, joint,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc, regionAfter_inr]

private abbrev columnParameter : interval.{u} ⟶ Δ[0] ⊗ interval :=
  CartesianMonoidalCategory.lift (point interval) (𝟙 interval)

private def columnParameterIso : interval.{u} ≅ Δ[0] ⊗ interval where
  hom := columnParameter
  inv := snd _ _
  hom_inv_id := lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, columnParameter, lift_fst]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, columnParameter, lift_snd, Category.comp_id, Category.id_comp]


private theorem columnParameter_whisker :
    columnParameter.{u} ≫ (endpoint ▷ interval) =
      CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [columnParameter, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
    unfold endpoint
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · simp only [columnParameter, Category.assoc, whiskerRight_snd, lift_snd]

private theorem cornerTail_first (K : SSet.{u}) :
    SSet.horn₂₂.ι₀₂ ≫ cornerTail K =
      LeanFormalizations.Quasicategories.simplicialJoinInr (K ⊗ interval) interval ≫ beforeToOmit K := by
  apply (cancel_mono (omitCorner K).ι).1
  rw [Category.assoc, cornerTail_ι, Category.assoc, Subcomplex.lift_ι,
    regionBefore_inr, ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]

private theorem cornerTail_second (K : SSet.{u}) :
    SSet.horn₂₂.ι₁₂ ≫ cornerTail K =
      columnParameter ≫ (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ▷ interval) ≫
        columnToOmit K := by
  apply (cancel_mono (omitCorner K).ι).1
  rw [Category.assoc, cornerTail_ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
    rightColumn_inr, ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second,
    ← Category.assoc columnParameter, columnParameter_whisker]

private abbrev squareDiagram {X : SSet.{u}} (F : interval ⟶ arrowObj X) := asCylinder F

private abbrev cospanDiagram {X : SSet.{u}} (F : interval ⟶ arrowObj X) :=
  productSquareCospan ≫ squareDiagram F

private theorem cornerCospanProbe_inr {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) : cornerTail K ≫ cornerChart F v = cospanDiagram F := by
  apply SSet.horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc SSet.horn₂₂.ι₀₂, cornerTail_first, Category.assoc,
      beforeToOmit_cornerChart, cornerBeforeChart_inr, cospanDiagram, ← Category.assoc,
      productSquareCospan_first, asCylinder_arrowEndpoint]
  · rw [← Category.assoc SSet.horn₂₂.ι₁₂, cornerTail_second, Category.assoc, Category.assoc,
      columnToOmit_cornerChart, cornerColumnChart_inr, cospanDiagram, ← Category.assoc,
      productSquareCospan_second, ← columnParameter_whisker, Category.assoc, ← asCylinder_natural]

private def cornerCospanProbe {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) : K ⟶ simplicialOvercategory (cospanDiagram F) :=
  (simplicialOvercategoryHomEquiv (cospanDiagram F) K).symm
    ⟨coneFaceToOmit K ≫ cornerChart F v, by
      change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ _ = _
      rw [← Category.assoc]
      exact cornerCospanProbe_inr F v⟩

private theorem cornerCospanProbe_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    (simplicialOvercategoryHomEquiv (cospanDiagram F) K (cornerCospanProbe F v)).val =
      coneFaceToOmit K ≫ cornerChart F v := by
  rw [cornerCospanProbe, Equiv.apply_symm_apply]

private theorem cornerCospanProbe_natural {X K L : SSet.{u}} (F : interval ⟶ arrowObj X)
    (i : K ⟶ L) (v : L ⟶ cornerComparison F) :
    cornerCospanProbe F (i ≫ v) = i ≫ cornerCospanProbe F v := by
  apply (simplicialOvercategoryHomEquiv (cospanDiagram F) K).injective
  apply Subtype.ext
  rw [cornerCospanProbe_chart, simplicialOvercategoryHomEquiv_naturality,
    cornerCospanProbe_chart, cornerChart_natural, ← Category.assoc, coneFaceToOmit_natural, Category.assoc]
  rfl

private def cornerToCospan {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    cornerComparison F ⟶ simplicialOvercategory (cospanDiagram F) :=
  cornerCospanProbe F (𝟙 _)

private theorem cornerToCospan_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ cornerComparison F) :
    (simplicialOvercategoryHomEquiv (cospanDiagram F) K (v ≫ cornerToCospan F)).val =
      coneFaceToOmit K ≫ cornerChart F v := by
  rw [cornerToCospan, ← cornerCospanProbe_natural, Category.comp_id, cornerCospanProbe_chart]

private def arrowCornerProbe {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory F) : K ⟶ cornerComparison F :=
  cornerOfArms F
    (regionBefore K ≫ (cylinderSliceChart F v).val)
    (rightColumn K ≫ (cylinderSliceChart F v).val)
    (by rw [← Category.assoc, regionBefore_inr, Category.assoc,
      (cylinderSliceChart F v).property, asCylinder_arrowEndpoint])
    (by rw [← Category.assoc, rightColumn_inr, Category.assoc,
      (cylinderSliceChart F v).property, ← asCylinder_natural])
    (by simp only [← Category.assoc, beforeRight_comm])

private theorem arrowCornerProbe_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory F) :
    cornerChart F (arrowCornerProbe F v) = (omitCorner K).ι ≫ (cylinderSliceChart F v).val := by
  rw [arrowCornerProbe, cornerChart_ofArms]
  apply (isPushout_omitCorner K).hom_ext
  · rw [(isPushout_omitCorner K).inl_desc, ← Category.assoc, Subcomplex.lift_ι]
  · rw [(isPushout_omitCorner K).inr_desc, ← Category.assoc, Subcomplex.lift_ι]

private theorem arrowCornerProbe_natural {X K L : SSet.{u}} (F : interval ⟶ arrowObj X)
    (i : K ⟶ L) (v : L ⟶ simplicialOvercategory F) :
    arrowCornerProbe F (i ≫ v) = i ≫ arrowCornerProbe F v := by
  apply cornerChart_injective F
  change cornerChart F (arrowCornerProbe F (i ≫ v)) = cornerChart F (i ≫ arrowCornerProbe F v)
  rw [arrowCornerProbe_chart, cornerChart_natural, arrowCornerProbe_chart,
    cylinderSliceChart_natural, omitMap_ι_assoc]

private def arrowToCorner {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    simplicialOvercategory F ⟶ cornerComparison F := arrowCornerProbe F (𝟙 _)

private theorem arrowToCorner_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory F) :
    cornerChart F (v ≫ arrowToCorner F) = (omitCorner K).ι ≫ (cylinderSliceChart F v).val := by
  rw [arrowToCorner, ← arrowCornerProbe_natural, Category.comp_id, arrowCornerProbe_chart]

private def arrowSquareProbe {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory F) : K ⟶ simplicialOvercategory (squareDiagram F) :=
  (simplicialOvercategoryHomEquiv (squareDiagram F) K).symm
    ⟨regionAfter K ≫ (cylinderSliceChart F v).val, by
      change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ _ = _
      rw [← Category.assoc, regionAfter_inr]
      exact (cylinderSliceChart F v).property⟩

private theorem arrowSquareProbe_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory F) :
    (simplicialOvercategoryHomEquiv (squareDiagram F) K (arrowSquareProbe F v)).val =
      regionAfter K ≫ (cylinderSliceChart F v).val := by
  rw [arrowSquareProbe, Equiv.apply_symm_apply]

private theorem arrowSquareProbe_natural {X K L : SSet.{u}} (F : interval ⟶ arrowObj X)
    (i : K ⟶ L) (v : L ⟶ simplicialOvercategory F) :
    arrowSquareProbe F (i ≫ v) = i ≫ arrowSquareProbe F v := by
  apply (simplicialOvercategoryHomEquiv (squareDiagram F) K).injective
  apply Subtype.ext
  rw [arrowSquareProbe_chart, simplicialOvercategoryHomEquiv_naturality, arrowSquareProbe_chart,
    cylinderSliceChart_natural, ← Category.assoc, regionAfter_natural, Category.assoc]
  rfl

private def arrowToSquare {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    simplicialOvercategory F ⟶ simplicialOvercategory (squareDiagram F) := arrowSquareProbe F (𝟙 _)

private theorem arrowToSquare_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory F) :
    (simplicialOvercategoryHomEquiv (squareDiagram F) K (v ≫ arrowToSquare F)).val =
      regionAfter K ≫ (cylinderSliceChart F v).val := by
  rw [arrowToSquare, ← arrowSquareProbe_natural, Category.comp_id, arrowSquareProbe_chart]

private abbrev squareToCospan {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    simplicialOvercategory (squareDiagram F) ⟶ simplicialOvercategory (cospanDiagram F) :=
  simplicialOvercategoryRestrict productSquareCospan rfl

private theorem squareToCospan_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory (squareDiagram F)) :
    (simplicialOvercategoryHomEquiv (cospanDiagram F) K (v ≫ squareToCospan F)).val =
      coneFace K ≫ (simplicialOvercategoryHomEquiv (squareDiagram F) K v).val := by
  rw [squareToCospan, simplicialOvercategoryHomEquiv_restrict]
  rfl

private theorem arrowComparison_comm {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    arrowToSquare F ≫ squareToCospan F = arrowToCorner F ≫ cornerToCospan F := by
  apply (simplicialOvercategoryHomEquiv (cospanDiagram F) _).injective
  apply Subtype.ext
  rw [squareToCospan_chart, ← Category.id_comp (arrowToSquare F), arrowToSquare_chart,
    cornerToCospan_chart, ← Category.id_comp (arrowToCorner F), arrowToCorner_chart]
  rw [← Category.assoc, ← Category.assoc, (isPushout_omitCorner_glue _).w]

private theorem arrowComparison_isPullback {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    IsPullback (arrowToSquare F) (arrowToCorner F) (squareToCospan F) (cornerToCospan F) := by
  refine IsPullback.of_isLimit' ⟨arrowComparison_comm F⟩ (PullbackCone.isLimitAux' _ fun t ↦ ?_)
  let K := t.pt
  let r := (simplicialOvercategoryHomEquiv (squareDiagram F) K t.fst)
  have w : coneFaceToOmit K ≫ cornerChart F t.snd = coneFace K ≫ r.val := by
    have h := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (cospanDiagram F) K z).val) t.condition
    change (simplicialOvercategoryHomEquiv (cospanDiagram F) K (t.fst ≫ squareToCospan F)).val =
      (simplicialOvercategoryHomEquiv (cospanDiagram F) K (t.snd ≫ cornerToCospan F)).val at h
    rw [squareToCospan_chart, cornerToCospan_chart] at h
    exact h.symm
  let c := (isPushout_omitCorner_glue K).desc (cornerChart F t.snd) r.val w
  have hc : squareTail K ≫ c = asCylinder F := by
    rw [← regionAfter_inr, Category.assoc, show regionAfter K ≫ c = r.val from
      (isPushout_omitCorner_glue K).inr_desc _ _ _]
    exact r.property
  let lift := (cylinderSliceChart F).symm ⟨c, hc⟩
  have lift_val : (cylinderSliceChart F lift).val = c := by
    simp only [lift, Equiv.apply_symm_apply]
  refine ⟨lift, ?_, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv (squareDiagram F) K).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv (squareDiagram F) K (lift ≫ arrowToSquare F)).val = r.val
    rw [arrowToSquare_chart, lift_val]
    exact (isPushout_omitCorner_glue K).inr_desc _ _ _
  · apply cornerChart_injective F
    change cornerChart F (lift ≫ arrowToCorner F) = cornerChart F t.snd
    rw [arrowToCorner_chart, lift_val]
    exact (isPushout_omitCorner_glue K).inl_desc _ _ _
  · intro m hm₀ hm₁
    change m ≫ arrowToSquare F = t.fst at hm₀
    change m ≫ arrowToCorner F = t.snd at hm₁
    apply (cylinderSliceChart F).injective
    apply Subtype.ext
    rw [lift_val]
    apply (isPushout_omitCorner_glue K).hom_ext
    · rw [(isPushout_omitCorner_glue K).inl_desc, ← arrowToCorner_chart, hm₁]
    · rw [(isPushout_omitCorner_glue K).inr_desc]
      change regionAfter K ≫ (cylinderSliceChart F m).val =
        (simplicialOvercategoryHomEquiv (squareDiagram F) K t.fst).val
      rw [← arrowToSquare_chart, hm₀]

private theorem ι₁_snd_eq_endpoint (K : SSet.{u}) :
    SSet.ι₁ ≫ snd K interval = point K ≫ endpoint := by
  rw [SSet.ι₁, lift_snd]
  unfold endpoint
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem appendOne_constOne (K L : SSet.{u}) :
    appendOne (K := K) (L := L) (point K ≫ endpoint) =
      point (LeanFormalizations.Quasicategories.simplicialJoin K L) ≫ endpoint := by
  rw [← appendOne_naturality (point K) (point L) endpoint]
  unfold appendOne joint
  rw [stdSimplex.isTerminalObj₀.hom_ext (point (Δ[0] : SSet.{u})) (𝟙 _)]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (endpoint ×ₘ 𝟙 Δ[0]) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom = _ at h
  rw [← Category.assoc _ _ (stdSimplex.σ (1 : Fin 2)), h]
  have hconst : stdSimplex.map
    (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) ≫
      stdSimplex.σ (1 : Fin 2) = point interval ≫ endpoint := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [Category.assoc, hconst, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ endpoint) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem regionBefore_endpoint (K : SSet.{u}) :
    joint (SSet.ι₁ : K ⟶ K ⊗ interval) (𝟙 interval) ≫ regionBefore K = bottomRow K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionBefore, bottomRow, Category.assoc, lift_fst, SSet.ι₁, joint,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    rw [← prod_id, CategoryTheory.Functor.map_id]
  · simp only [regionBefore, bottomRow, Category.assoc, lift_snd]
    rw [appendOne_naturality, ι₁_snd_eq_endpoint, appendOne_constOne, ι₁_snd_eq_endpoint]

private theorem beforeRightToColumn_endpoint (K : SSet.{u}) :
    joint (SSet.ι₁ : K ⟶ K ⊗ interval) (𝟙 Δ[0]) ≫ beforeRightToColumn K = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [beforeRightToColumn, Category.assoc, lift_fst, SSet.ι₁, joint,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    rw [← prod_id, CategoryTheory.Functor.map_id]
  · simp only [beforeRightToColumn, Category.assoc, lift_snd]
    rw [appendOne_naturality, ι₁_snd_eq_endpoint, appendOne_constOne, ι₁_snd_eq_endpoint]

private abbrev targetCartesianComparison {X : SSet.{u}} (F : interval ⟶ arrowObj X) :=
  relativeSimplicialOvercategory endpoint F (arrowEndpoint X 1)

private abbrev relativeEndPostcomp {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    simplicialOvercategory (lastArrow F) ⟶ simplicialOvercategory (targetVertex F) :=
  simplicialOvercategoryChange (lastArrow F) (𝟙 Δ[0]) (arrowEndpoint X 1)
    (by rw [Category.id_comp, Category.assoc])

private theorem relativeEndPostcomp_chart {X K : SSet.{u}} (F : interval ⟶ arrowObj X)
    (v : K ⟶ simplicialOvercategory (lastArrow F)) :
    (simplicialOvercategoryHomEquiv (targetVertex F) K (v ≫ relativeEndPostcomp F)).val =
      SSet.ι₁ ≫ (cylinderSliceChart (lastArrow F) v).val := by
  rw [relativeEndPostcomp, simplicialOvercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact (asCylinder_arrowEndpoint _).symm

private theorem columnCurry_endpoint {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    columnCurry F ≫ arrowEndpoint _ 1 = relativeEndPostcomp F := by
  apply (simplicialOvercategoryHomEquiv (targetVertex F) _).injective
  apply Subtype.ext
  rw [← asCylinder_arrowEndpoint, ← Category.id_comp (columnCurry F), columnCurry_associated,
    simplicialOvercategoryHomEquiv_naturality, columnProbe_chart,
    ← Category.id_comp (relativeEndPostcomp F), relativeEndPostcomp_chart]
  change joint SSet.ι₁ (𝟙 Δ[0]) ≫ beforeRightToColumn _ ≫ _ = _
  rw [← Category.assoc, beforeRightToColumn_endpoint]


private theorem arrowEndpoint_postcomp {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom interval).map f ≫ arrowEndpoint Y 1 = arrowEndpoint X 1 ≫ f := by
  let I := 𝟙 (arrowObj X)
  calc
    _ = SSet.ι₁ ≫ asCylinder (I ≫ (ihom interval).map f) := by
      rw [asCylinder_arrowEndpoint, Category.id_comp]
    _ = (SSet.ι₁ ≫ asCylinder I) ≫ f := by rw [asCylinder_postcomp, Category.assoc]
    _ = _ := by rw [asCylinder_arrowEndpoint, Category.id_comp]

private def cornerToCartesian {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    cornerComparison F ⟶ targetCartesianComparison F := by
  refine pullback.lift (columnLeg F) (beforeLeg F ≫ arrowEndpoint _ 1) ?_
  change columnLeg F ≫ relativeEndPostcomp F = (beforeLeg F ≫ arrowEndpoint _ 1) ≫ endRestrict F
  rw [← columnCurry_endpoint F, ← Category.assoc, pullback.condition, Category.assoc,
    arrowEndpoint_postcomp, Category.assoc]

private theorem cornerToCartesian_fst {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    cornerToCartesian F ≫ pullback.fst (relativeEndPostcomp F) (endRestrict F) = columnLeg F :=
  pullback.lift_fst _ _ _

private theorem cornerToCartesian_snd {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    cornerToCartesian F ≫ pullback.snd (relativeEndPostcomp F) (endRestrict F) =
      beforeLeg F ≫ arrowEndpoint _ 1 :=
  pullback.lift_snd _ _ _

private theorem arrowToCorner_comp {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    arrowToCorner F ≫ cornerToCartesian F =
      simplicialOvercategoryRelativeComparison endpoint F (arrowEndpoint X 1) := by
  apply pullback.hom_ext
  · change (arrowToCorner F ≫ cornerToCartesian F) ≫ pullback.fst (relativeEndPostcomp F)
      (endRestrict F) = _
    rw [Category.assoc, cornerToCartesian_fst, simplicialOvercategoryRelativeComparison_fst]
    apply (cylinderSliceChart (lastArrow F)).injective
    apply Subtype.ext
    change cornerColumnChart F (arrowToCorner F) =
      (cylinderSliceChart (lastArrow F) (simplicialOvercategoryRestrict endpoint rfl)).val
    have h := columnToOmit_cornerChart F (𝟙 _ ≫ arrowToCorner F)
    rw [arrowToCorner_chart, ← Category.assoc (columnToOmit _), Subcomplex.lift_ι, Category.id_comp] at h
    rw [← h, ← Category.id_comp (simplicialOvercategoryRestrict (p := F) (r := lastArrow F) endpoint rfl),
      cylinderSliceChart_restrict]
  · change (arrowToCorner F ≫ cornerToCartesian F) ≫ pullback.snd (relativeEndPostcomp F)
      (endRestrict F) = _
    rw [Category.assoc, cornerToCartesian_snd, simplicialOvercategoryRelativeComparison_snd]
    apply (simplicialOvercategoryHomEquiv (targetEdge F) _).injective
    apply Subtype.ext
    rw [← Category.assoc, ← asCylinder_arrowEndpoint, simplicialOvercategoryHomEquiv_naturality]
    change joint SSet.ι₁ (𝟙 interval) ≫ cornerBeforeChart F (arrowToCorner F) = _
    have h := beforeToOmit_cornerChart F (𝟙 _ ≫ arrowToCorner F)
    rw [arrowToCorner_chart, ← Category.assoc (beforeToOmit _), Subcomplex.lift_ι, Category.id_comp] at h
    rw [← h, ← Category.assoc, regionBefore_endpoint,
      ← Category.id_comp (simplicialOvercategoryPostcomp F (arrowEndpoint X 1)), cylinderSliceChart_end]

private theorem whisker_endpoint (B : SSet.{u}) :
    B ◁ endpoint = fst B (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [whiskerLeft_fst, Category.assoc, SSet.ι₁, lift_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₁_snd_eq_endpoint, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem cornerToCartesian_trivial {X : SSet.{u}} [X.Quasicategory]
    (F : interval ⟶ arrowObj X) : (monomorphisms SSet.{u}).rlp (cornerToCartesian F) := by
  intro A B i hi
  let : Mono i := hi
  refine ⟨fun {a b} w ↦ ?_⟩
  let l : B ⟶ simplicialOvercategory (lastArrow F) := b ≫ pullback.fst _ _
  let r : B ⟶ simplicialOvercategory (targetEdge F) := b ≫ pullback.snd _ _

  have hleft : a ≫ columnLeg F = i ≫ l := by
    have h := congrArg (· ≫ pullback.fst (relativeEndPostcomp F) (endRestrict F)) w.w
    simpa only [l, Category.assoc, cornerToCartesian_fst] using h
  have hright : (a ≫ beforeLeg F) ≫ arrowEndpoint _ 1 = i ≫ r := by
    have h := congrArg (· ≫ pullback.snd (relativeEndPostcomp F) (endRestrict F)) w.w
    simpa only [r, Category.assoc, cornerToCartesian_snd] using h
  have hbase : l ≫ relativeEndPostcomp F = r ≫ endRestrict F := by
    change (b ≫ pullback.fst (relativeEndPostcomp F) _) ≫ relativeEndPostcomp F =
      (b ≫ pullback.snd _ _) ≫ endRestrict F
    rw [Category.assoc, Category.assoc, pullback.condition]
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i endpoint
  let g := asCylinder (a ≫ beforeLeg F)
  let z := asCylinder (l ≫ columnCurry F)
  let p := endRestrict F
  let g₀ := fst B (Δ[0] : SSet.{u}) ≫ r
  have hp : rightFibrations p := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRestrict endpoint rfl)
  have hc : ((curriedTensor SSet).map i).app Δ[0] ≫ g₀ = A ◁ endpoint ≫ g := by
    change (i ▷ Δ[0]) ≫ fst B Δ[0] ≫ r = (A ◁ endpoint) ≫ asCylinder (a ≫ beforeLeg F)
    rw [whiskerRight_fst_assoc, whisker_endpoint, Category.assoc, asCylinder_arrowEndpoint,
      hright]
  let top := sq.isPushout.desc g₀ g hc
  have hw : CommSq top sq.ι p z := by
    constructor
    apply sq.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
      change g₀ ≫ p = (B ◁ endpoint) ≫ z
      change (fst B Δ[0] ≫ r) ≫ p = (B ◁ endpoint) ≫ z
      have hz : SSet.ι₁ ≫ z = l ≫ relativeEndPostcomp F := by
        change SSet.ι₁ ≫ asCylinder (l ≫ columnCurry F) = _
        rw [asCylinder_arrowEndpoint, Category.assoc, columnCurry_endpoint]
      calc
        _ = fst B Δ[0] ≫ (r ≫ p) := Category.assoc _ _ _
        _ = fst B Δ[0] ≫ (l ≫ relativeEndPostcomp F) := congrArg (_ ≫ ·) hbase.symm
        _ = fst B Δ[0] ≫ (SSet.ι₁ ≫ z) := congrArg (_ ≫ ·) hz.symm
        _ = (B ◁ endpoint) ≫ z := by rw [whisker_endpoint, Category.assoc]
    · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
      change g ≫ p = (i ▷ interval) ≫ z
      change asCylinder (a ≫ beforeLeg F) ≫ endRestrict F =
        (i ▷ interval) ≫ asCylinder (l ≫ columnCurry F)
      rw [← cornerCompatible, ← columnCurry_associated, ← asCylinder_natural, ← Category.assoc,
        hleft, Category.assoc]
  have han := rightAnodyneExtensions_cartesianPushoutProduct
    rightAnodyneExtensions_terminalEndpoint sq
  obtain ⟨d⟩ := ((han p hp).sq_hasLift hw).exists_lift
  have deng : asArrow d.l ≫ arrowEndpoint _ 1 = r := by
    rw [← asCylinder_arrowEndpoint, asCylinder_asArrow]
    have h := congrArg (sq.inl ≫ ·) d.fac_left
    rw [sq.inl_ι_assoc, sq.isPushout.inl_desc] at h
    change (B ◁ endpoint) ≫ d.l = fst B Δ[0] ≫ r at h
    rw [whisker_endpoint, Category.assoc] at h
    simpa only [← Category.assoc, lift_fst, Category.id_comp] using
      congrArg (lift (𝟙 B) (point B) ≫ ·) h
  have dag : i ≫ asArrow d.l = a ≫ beforeLeg F := by
    have h := congrArg (sq.inr ≫ ·) d.fac_left
    rw [sq.inr_ι_assoc, sq.isPushout.inr_desc] at h
    change (i ▷ interval) ≫ d.l = asCylinder (a ≫ beforeLeg F) at h
    rw [← asCylinder_asArrow d.l, ← asCylinder_natural] at h
    exact Function.LeftInverse.injective asArrow_asCylinder h
  have deq : l ≫ columnCurry F = asArrow d.l ≫ (ihom interval).map p := by
    apply Function.LeftInverse.injective asArrow_asCylinder
    change z = asCylinder (asArrow d.l ≫ (ihom interval).map p)
    rw [asCylinder_postcomp, asCylinder_asArrow]
    exact d.fac_right.symm
  let m := pullback.lift l (asArrow d.l) deq
  refine ⟨⟨m, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hleft]
    · rw [Category.assoc, pullback.lift_snd, dag]
  · apply pullback.hom_ext
    · rw [Category.assoc, cornerToCartesian_fst, pullback.lift_fst]
    · rw [Category.assoc, cornerToCartesian_snd, ← Category.assoc, pullback.lift_snd, deng]

private abbrev standardPoint : SSet.{u} := Δ[0]

/-- The monotone operation `(a,b) ↦ min a b` on the walking edge. -/
private def minEdge : interval.{u} ⊗ interval ⟶ interval where
  app d := ↾fun x ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun j ↦ min (x.1.down.toOrderHom j) (x.2.down.toOrderHom j), fun _ _ h ↦
      min_le_min (x.1.down.toOrderHom.monotone h) (x.2.down.toOrderHom.monotone h)⟩)
  naturality {_ _} f := by rfl

private abbrev firstCoordinate (K : SSet.{u}) :
    squareShape K ⟶ LeanFormalizations.Quasicategories.simplicialJoin K interval := fst _ _

private abbrev pointJoinCoordinate : squareShape standardPoint.{u} ⟶ (Δ[2] : SSet.{u}) :=
  firstCoordinate _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom

private def squashSquare : squareShape standardPoint.{u} ⟶ interval ⊗ interval :=
  lift (pointJoinCoordinate ≫ stdSimplex.σ (0 : Fin 2))
    (lift (pointJoinCoordinate ≫ stdSimplex.σ (1 : Fin 2)) (snd _ interval) ≫ minEdge)

private theorem appendZero_inl {K L : SSet.{u}} (t : L ⟶ interval) :
    LeanFormalizations.Quasicategories.simplicialJoinInl K L ≫ appendZero t =
      point K ≫ stdSimplex.δ (1 : Fin 2) := by
  unfold appendZero joint
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  congr 1
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  decide

private theorem coneApex_at_square (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInl K Λ[2, 2] ≫ coneFace K ≫ regionAfter K =
      lift (LeanFormalizations.Quasicategories.simplicialJoinInl K interval)
        (point K ≫ stdSimplex.δ (1 : Fin 2)) := by
  rw [← Category.assoc, coneFace, joint,
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [regionAfter, Category.assoc, lift_fst, joint,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  · simp only [regionAfter, Category.assoc, lift_snd, appendZero_inl]

private theorem cospanConeProductIso_apex :
    LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint Λ[2, 2] ≫
      cospanConeProductIso.{u}.hom =
      lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) := by
  have h : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
      cospanConeTriangle SSet.horn₂₂.ι₀₂ =
        LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint Λ[2, 2] := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
      cospanConeTriangle, Iso.hom_inv_id_assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[1] ≫
      joint (𝟙 Δ[0]) SSet.horn₂₂.ι₀₂ = _
    rw [joint, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  rw [← h, Category.assoc, cospanConeProductIso_triangleZero]
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j
  rfl

private theorem squashSquare_tail :
    squareTail standardPoint.{u} ≫ squashSquare = 𝟙 (interval ⊗ interval) := by
  have hx : squareTail standardPoint.{u} ≫ pointJoinCoordinate =
      fst interval interval ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
    rw [pointJoinCoordinate, firstCoordinate, ← Category.assoc, squareTail, whiskerRight_fst,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  have hy : squareTail standardPoint.{u} ≫ snd _ interval = snd interval interval := whiskerRight_snd _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp only [squashSquare, Category.assoc, lift_fst, Category.id_comp]
    change squareTail standardPoint ≫ pointJoinCoordinate ≫ stdSimplex.σ (0 : Fin 2) = _
    rw [← Category.assoc (squareTail _), hx, Category.assoc]
    change fst interval interval ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫
      SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide, CategoryTheory.Functor.map_id, Category.comp_id]
  · have hcomp : squareTail standardPoint.{u} ≫ squashSquare ≫ snd interval interval =
        lift (fst interval interval ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
          stdSimplex.σ (1 : Fin 2)) (snd interval interval) ≫ minEdge := by
      simp only [squashSquare, Category.assoc, lift_snd]
      rw [← Category.assoc, comp_lift]
      congr 1
      change lift (squareTail standardPoint ≫ pointJoinCoordinate ≫ stdSimplex.σ (1 : Fin 2))
        (squareTail standardPoint ≫ snd _ _) = _
      rw [← Category.assoc (squareTail _), hx, Category.assoc, hy]
    rw [Category.assoc, hcomp, Category.id_comp]
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨x, y⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases i <;> fin_cases j <;> rfl

private theorem squareHom_ext_on_join {K L : SSet.{u}}
    {f g : LeanFormalizations.Quasicategories.simplicialJoin K L ⟶ interval ⊗ interval}
    (hl : LeanFormalizations.Quasicategories.simplicialJoinInl K L ≫ f =
      LeanFormalizations.Quasicategories.simplicialJoinInl K L ≫ g)
    (hr : LeanFormalizations.Quasicategories.simplicialJoinInr K L ≫ f =
      LeanFormalizations.Quasicategories.simplicialJoinInr K L ≫ g) : f = g := by
  have h (p : interval.{u} ⊗ interval ⟶ interval) : f ≫ p = g ≫ p := by
    apply stdSimplex_hom_ext_on_vertices
    intro z
    rcases HigherToposTheory.simplicialJoin_vertex_mem_range K L z with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact congrArg (fun k : K ⟶ interval ⊗ interval ↦ (k ≫ p).app (op ⦋0⦌) v) hl
    · exact congrArg (fun k : L ⟶ interval ⊗ interval ↦ (k ≫ p).app (op ⦋0⦌) v) hr
  exact CartesianMonoidalCategory.hom_ext _ _ (h (fst _ _)) (h (snd _ _))

private theorem squashSquare_cone :
    coneFaceToOmit standardPoint.{u} ≫ (omitCorner standardPoint).ι ≫ squashSquare =
      cospanConeProductIso.hom := by
  apply squareHom_ext_on_join
  · rw [cospanConeProductIso_apex]
    have h := (isPushout_omitCorner_glue standardPoint.{u}).w
    have e : LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint Λ[2, 2] ≫
        coneFaceToOmit standardPoint ≫ (omitCorner standardPoint).ι ≫ squashSquare =
        (LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint Λ[2, 2] ≫
          coneFace standardPoint ≫ regionAfter standardPoint) ≫ squashSquare := by
      calc
        _ = (LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint Λ[2, 2] ≫
          (coneFaceToOmit standardPoint ≫ (omitCorner standardPoint).ι)) ≫ squashSquare := by
            simp only [Category.assoc]
        _ = _ := by rw [h]
    rw [e, coneApex_at_square]
    let a : standardPoint ⟶ squareShape standardPoint :=
      lift (LeanFormalizations.Quasicategories.simplicialJoinInl standardPoint interval)
        (point standardPoint ≫ stdSimplex.δ (1 : Fin 2))
    change a ≫ squashSquare = _
    have ha : a ≫ pointJoinCoordinate =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) := by
      change lift _ _ ≫ fst _ _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom = _
      rw [lift_fst_assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    have hb : a ≫ snd _ interval = stdSimplex.δ (1 : Fin 2) := by
      change lift _ _ ≫ snd _ _ = _
      rw [lift_snd, stdSimplex.isTerminalObj₀.hom_ext (point (Δ[0] : SSet.{u})) (𝟙 _), Category.id_comp]
    have hs (i : Fin 2) : a ≫ pointJoinCoordinate ≫ stdSimplex.σ i = stdSimplex.δ (1 : Fin 2) := by
      rw [← Category.assoc, ha]
      change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
        stdSimplex.map (SimplexCategory.σ i) = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      fin_cases i <;> decide
    have hmin : lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) ≫ minEdge.{u} =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      rfl
    rw [squashSquare, comp_lift, hs, ← Category.assoc a, comp_lift, hs, hb, hmin]
  · change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      coneFaceToOmit standardPoint ≫ (omitCorner standardPoint).ι ≫ squashSquare = productSquareCospan
    rw [← Category.assoc (coneFaceToOmit _), ← Category.assoc
      (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)]
    change (cornerTail standardPoint ≫ (omitCorner standardPoint).ι) ≫ squashSquare = _
    rw [cornerTail_ι, Category.assoc, squashSquare_tail, Category.comp_id]

private def coneFaceRetraction : (omitCorner standardPoint.{u} : SSet.{u}) ⟶
    LeanFormalizations.Quasicategories.simplicialJoin standardPoint Λ[2, 2] :=
  (omitCorner standardPoint).ι ≫ squashSquare ≫ cospanConeProductIso.inv

private theorem coneFaceRetraction_spec :
    coneFaceToOmit standardPoint.{u} ≫ coneFaceRetraction = 𝟙 _ := by
  rw [coneFaceRetraction, ← Category.assoc (coneFaceToOmit _), ← Category.assoc,
    Category.assoc (coneFaceToOmit _), squashSquare_cone, Iso.hom_inv_id]

private theorem cornerToCospan_surjectiveVertices {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    Function.Surjective ((cornerToCospan F).app (op ⦋0⦌)) := by
  intro x
  let v : standardPoint ⟶ simplicialOvercategory (cospanDiagram F) := yonedaEquiv.symm x
  let chart := simplicialOvercategoryHomEquiv (cospanDiagram F) standardPoint v
  let c := coneFaceRetraction ≫ chart.val
  have hc : coneFaceToOmit standardPoint ≫ c = chart.val := by
    change coneFaceToOmit standardPoint ≫ coneFaceRetraction ≫
      (show LeanFormalizations.Quasicategories.simplicialJoin standardPoint Λ[2, 2] ⟶ X from chart.val) = _
    rw [← Category.assoc, coneFaceRetraction_spec, Category.id_comp]
  have hct : cornerTail standardPoint ≫ c = cospanDiagram F := by
    rw [cornerTail, Category.assoc, hc]
    exact chart.property
  let h₀ := beforeToOmit standardPoint ≫ c
  let h₁ := columnToOmit standardPoint ≫ c
  have hb : LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ h₀ = targetEdge F := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ beforeToOmit _ ≫ c = _
    rw [← Category.assoc, ← cornerTail_first, Category.assoc, hct, cospanDiagram,
      ← Category.assoc, productSquareCospan_first, asCylinder_arrowEndpoint]
  have ha : (LeanFormalizations.Quasicategories.simplicialJoinInr standardPoint Δ[0] ▷ interval) ≫ h₁ =
      asCylinder (lastArrow F) := by
    have h := congrArg (SSet.horn₂₂.ι₁₂ ≫ ·) hct
    rw [← Category.assoc, cornerTail_second, Category.assoc, Category.assoc, cospanDiagram,
      ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second, ← columnParameter_whisker,
      Category.assoc, ← asCylinder_natural] at h
    let : IsIso columnParameter.{u} := columnParameterIso.isIso_hom
    change columnParameter ≫ (LeanFormalizations.Quasicategories.simplicialJoinInr standardPoint Δ[0] ▷ interval) ≫
      h₁ = columnParameter ≫ asCylinder (lastArrow F) at h
    exact (cancel_epi columnParameter).1 h
  have he : beforeRight standardPoint ≫ h₀ = beforeRightToColumn standardPoint ≫ h₁ := by
    change beforeRight standardPoint ≫ beforeToOmit _ ≫ c =
      beforeRightToColumn standardPoint ≫ columnToOmit _ ≫ c
    simpa only [Category.assoc] using
      congrArg (· ≫ c) (isPushout_omitCorner standardPoint).w
  let lift := cornerOfArms F h₀ h₁ hb ha he
  have hLift : lift ≫ cornerToCospan F = v := by
    apply (simplicialOvercategoryHomEquiv (cospanDiagram F) standardPoint).injective
    apply Subtype.ext
    rw [cornerToCospan_chart]
    change coneFaceToOmit standardPoint ≫ cornerChart F (cornerOfArms F h₀ h₁ hb ha he) =
      (show LeanFormalizations.Quasicategories.simplicialJoin standardPoint Λ[2, 2] ⟶ X from chart.val)
    rw [cornerChart_ofArms]
    have eq : (isPushout_omitCorner standardPoint).desc h₀ h₁ he = c := by
      apply (isPushout_omitCorner standardPoint).hom_ext
      · exact (isPushout_omitCorner _).inl_desc _ _ _
      · exact (isPushout_omitCorner _).inr_desc _ _ _
    rw [eq]
    exact hc
  refine ⟨yonedaEquiv lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hLift, Equiv.apply_symm_apply]

private abbrev trivialLifting : MorphismProperty SSet.{u} := (monomorphisms SSet.{u}).rlp

private theorem arrowComparison_trivial_iff {X : SSet.{u}} [X.Quasicategory]
    (F : interval ⟶ arrowObj X) :
    IsCartesianEdge (arrowEndpoint X 1) F ↔ trivialLifting (squareToCospan F) := by
  change SSet.modelCategoryQuillen.I.rlp
      (simplicialOvercategoryRelativeComparison endpoint F (arrowEndpoint X 1)) ↔ _
  rw [← arrowToCorner_comp]
  rw [← SSet.rlp_monomorphisms]
  have pb := arrowComparison_isPullback F
  have h : rightFibrations (squareToCospan F) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRestrict productSquareCospan rfl)
  have hq : rightFibrations (arrowToCorner F) := rightFibrations.of_isPullback pb h
  have he := cornerToCartesian_trivial F
  exact ⟨fun hc ↦ rlp_monomorphisms_of_rightFibrations_of_surjective_vertex_base_change pb h
      (cornerToCospan_surjectiveVertices F)
      (rlp_monomorphisms_of_rightFibrations_of_rlp_comp _ _ hq he hc),
    fun hc ↦ trivialLifting.comp_mem _ _ (trivialLifting.of_isPullback pb hc) he⟩

/-- The actual coherent square of an edge in the simplicial set of arrows. -/
def arrowCoherentSquare {X : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    CoherentSquare X := cospanConeProductIso.hom ≫ asCylinder F

/-- The coherent square is the uncurried edge with the cylinder coordinates in product order. -/
@[reassoc]
theorem arrowCoherentSquare_eq {X : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    arrowCoherentSquare F =
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry F := (rfl)

private theorem squareToCospan_trivial_iff {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    trivialLifting (squareToCospan F) ↔ IsLimitDiagram (arrowCoherentSquare F) := by
  let p := cospanDiagram F
  let s := arrowCoherentSquare F
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨s, Category.assoc _ _ _ |>.symm⟩
  change trivialLifting (squareToCospan F) ↔ IsInfinityLimit p c
  rw [isInfinityLimit_iff_isLimitCone]
  let c' := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  have hc : overcategoryConeDiagram p c' = s := by
    let v : standardPoint ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm c
    let m := v ≫ (simplicialOvercategoryIsoShared p).hom
    let e := (simplicialJoinUnderRightAdjunction (Λ[2, 2] : SSet.{u})).homEquiv standardPoint (Under.mk p)
    let t := e.symm m
    have ht : t.right = (simplicialOvercategoryHomEquiv p standardPoint v).val :=
      simplicialOvercategoryIsoShared_homEquiv p v
    have hv : (simplicialOvercategoryHomEquiv p standardPoint v).val = s := by
      change (simplicialOvercategoryVertexEquiv p c).val = s
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
    have hmt : e t = m := e.apply_symm_apply m
    have hv₀ : (e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 standardPoint)) = c' :=
      calc
        _ = m.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 standardPoint)) :=
          congrArg (fun z : standardPoint ⟶ leftJoinExtensions p ↦
            z.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 standardPoint))) hmt
        _ = c' := congrArg ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌))
          (SSet.yonedaEquiv_symm_app_id c)
    calc
      _ = c'.right := overcategoryConeDiagram_eq_right p c'
      _ = ((e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 standardPoint))).right :=
        congrArg Under.Hom.right hv₀.symm
      _ = joint (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 standardPoint))) (𝟙 (Λ[2, 2] : SSet.{u})) ≫ t.right :=
        simplicialJoinUnderRight_homEquiv_app_right t (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 standardPoint))
      _ = t.right := by
        rw [Equiv.symm_apply_apply, joint, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = s := ht.trans hv

  change trivialLifting (squareToCospan F) ↔ LeanFormalizations.Quasicategories.IsFinal _ c'
  rw [isFinal_iff_rlp_leftJoinExtensionsProjection, ← iteratedOvercategoryIso_hom_comp_restrict]
  change trivialLifting (squareToCospan F) ↔ trivialLifting ((iteratedOvercategoryIso p c').hom ≫
    leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
      (overcategoryConeDiagram p c') ≫
    eqToHom (congrArg leftJoinExtensions (simplicialJoinInr_overcategoryConeDiagram p c')))
  rw [← Category.assoc, trivialLifting.cancel_right_of_respectsIso, trivialLifting.cancel_left_of_respectsIso]
  rw [hc]
  have hCmp := simplicialOvercategoryRestrict_isoShared productSquareCospan (squareDiagram F)
  have hrlp : trivialLifting (squareToCospan F) ↔
      trivialLifting (leftJoinExtensionsRestrict productSquareCospan (squareDiagram F)) := by
    exact trivialLifting.arrow_mk_iso_iff
      (Arrow.isoMk (simplicialOvercategoryIsoShared (squareDiagram F))
        (simplicialOvercategoryIsoShared p) hCmp.symm)
  rw [hrlp, productSquareCospan, leftJoinExtensionsRestrict_comp, ← Category.assoc,
    trivialLifting.cancel_right_of_respectsIso]
  have := isIso_leftJoinExtensionsRestrict cospanConeProductIso.hom (squareDiagram F)
  rw [trivialLifting.cancel_left_of_respectsIso]
  rfl

/-- **HTT Lemma 6.1.1.1, first assertion.** An edge in the actual arrow simplicial
set is Cartesian for target evaluation exactly when its square is a limit cone on
its cospan. -/
theorem isCartesianEdge_arrowTarget_iff_isLimitDiagram {X : SSet.{u}} [X.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    IsCartesianEdge (arrowEndpoint X 1) F ↔ IsLimitDiagram (arrowCoherentSquare F) :=
  (arrowComparison_trivial_iff F).trans (squareToCospan_trivial_iff F)

private theorem cospanDiagram_first {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    SSet.horn₂₂.ι₀₂ ≫ cospanDiagram F = targetEdge F := by
  rw [cospanDiagram, ← Category.assoc, productSquareCospan_first, asCylinder_arrowEndpoint]

private theorem cospanDiagram_second {X : SSet.{u}} (F : interval ⟶ arrowObj X) :
    SSet.horn₂₂.ι₁₂ ≫ cospanDiagram F = columnParameter ≫ asCylinder (lastArrow F) := by
  rw [cospanDiagram, ← Category.assoc, productSquareCospan_second, ← columnParameter_whisker,
    Category.assoc, ← asCylinder_natural]


private theorem endpoint_columnParameter : endpoint.{u} ≫ columnParameter = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [columnParameter, Category.assoc, lift_fst, SSet.ι₁, lift_fst]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [columnParameter, Category.assoc, lift_snd, Category.comp_id, ι₁_snd_eq_endpoint]
    rw [stdSimplex.isTerminalObj₀.hom_ext (point (Δ[0] : SSet.{u})) (𝟙 _), Category.id_comp]

/-- Target evaluation on the arrow simplicial set of a quasicategory is an inner fibration. -/
theorem arrowTarget_innerFibration {X : SSet.{u}} [X.Quasicategory] :
    InnerFibration (arrowEndpoint X 1) := by
  rw [← show arrowEndpoints X ≫ snd X X = arrowEndpoint X 1 from lift_snd _ _, innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_arrowEndpoints X))
    ((innerFibration_iff _).1 (innerFibration_snd X X))

/-- **HTT Lemma 6.1.1.1, second assertion.** The target projection of the arrow
simplicial set is a Cartesian fibration exactly when every cospan admits a
pullback in the sense of HTT Definition 1.2.13.4. -/
theorem isCartesianFibration_arrowTarget_iff_cospanLimits {X : SSet.{u}} [X.Quasicategory] :
    IsCartesianFibration (arrowEndpoint X 1) ↔
      ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c := by
  constructor
  · intro h p
    let g := SSet.horn₂₂.ι₀₂ ≫ p
    let f := SSet.horn₂₂.ι₁₂ ≫ p
    let y := asArrow (snd (Δ[0] : SSet.{u}) interval ≫ f)
    have hy : y ≫ arrowEndpoint X 1 = endpoint ≫ g := by
      change asArrow (snd Δ[0] interval ≫ f) ≫ _ = _
      rw [← asCylinder_arrowEndpoint, asCylinder_asArrow, ← Category.assoc, ι₁_snd_eq_endpoint,
        stdSimplex.isTerminalObj₀.hom_ext (point (Δ[0] : SSet.{u})) (𝟙 _), Category.id_comp]
      change endpoint ≫ SSet.horn₂₂.ι₁₂ ≫ p = endpoint ≫ SSet.horn₂₂.ι₀₂ ≫ p
      rw [← Category.assoc, ← Category.assoc, SSet.horn₂₂.isPushout.w]
    obtain ⟨F, hF₀, hF₁, hF₂⟩ := h.2 g y hy
    have hP : cospanDiagram F = p := by
      apply SSet.horn₂₂.isPushout.hom_ext
      · rw [cospanDiagram_first]
        exact hF₁
      · rw [cospanDiagram_second]
        change columnParameter ≫ asCylinder (endpoint ≫ F) = _
        rw [hF₀]
        change columnParameter ≫ asCylinder (asArrow (snd Δ[0] interval ≫ f)) = _
        rw [asCylinder_asArrow, ← Category.assoc,
          show columnParameter ≫ snd Δ[0] interval = 𝟙 _ from columnParameterIso.hom_inv_id, Category.id_comp]
    have hlim := (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF₂
    change IsInfinityLimit (cospanDiagram F) _ at hlim
    have ex : ∃ c, IsInfinityLimit (cospanDiagram F) c := ⟨_, hlim⟩
    rwa [hP] at ex
  · intro h
    refine ⟨arrowTarget_innerFibration, fun g y hy ↦ ?_⟩
    let p : (Λ[2, 2] : SSet.{u}) ⟶ X :=
      SSet.horn₂₂.isPushout.desc g (columnParameter ≫ asCylinder y) (by
        change endpoint ≫ g = endpoint ≫ columnParameter ≫ asCylinder y
        rw [← Category.assoc, endpoint_columnParameter, asCylinder_arrowEndpoint, hy])
    obtain ⟨c, hc⟩ := h p
    let l := simplicialOvercategoryVertexEquiv p c
    let F := asArrow (cospanConeProductIso.inv ≫ l.val)
    have hS : arrowCoherentSquare F = l.val := by
      change cospanConeProductIso.hom ≫ asCylinder (asArrow _) = _
      rw [asCylinder_asArrow, Iso.hom_inv_id_assoc]
    have hP : cospanDiagram F = p := by
      change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ arrowCoherentSquare F = _
      rw [hS]
      exact l.property
    have hg : targetEdge F = g := by
      rw [← cospanDiagram_first, hP]
      exact SSet.horn₂₂.isPushout.inl_desc _ _ _
    have hf : lastArrow F = y := by
      apply Function.LeftInverse.injective asArrow_asCylinder
      let : IsIso columnParameter.{u} := columnParameterIso.isIso_hom
      apply (cancel_epi columnParameter).1
      rw [← cospanDiagram_second, hP]
      exact SSet.horn₂₂.isPushout.inr_desc _ _ _
    refine ⟨F, hf, hg, (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 ?_⟩
    rw [hS]
    exact (isInfinityLimit_iff_isLimitDiagram p c).1 hc

end SliceComparison

end

end HigherToposTheory
