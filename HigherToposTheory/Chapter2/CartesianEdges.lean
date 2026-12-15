module

public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CartesianEdges

/-!
# Cartesian edges

HTT Definition 2.4.1.1 (April 9, 2017, printed p. 115, PDF p. 133). Let
`p : X ⟶ S` be an inner fibration and `f : x → y` an edge of `X`. Then `f`
is `p`-Cartesian if the comparison `X/f → X/y ×_{S/p(y)} S/p(f)` is a
trivial Kan fibration.

The comparison is the Book relative overcategory comparison of
HTT Proposition 2.1.2.1 for the target-vertex inclusion `{1} ⊆ Δ¹`, the
edge and `p`. We identify the Book comparison with the
[shared comparison](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/OvercategoryRelativeComparison.lean)
as arrows, for every diagram restriction and ambient map in one universe.
Its source component is the identification of the Book and shared
overcategories, and its target component is induced on the pullbacks.
The Book predicate is therefore equivalent to the
[shared Cartesian edge predicate](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/CartesianEdges.lean),
whose lifting against monomorphisms matches boundary lifting.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "sharedOver" => LeanFormalizations.Quasicategories.leftJoinExtensions
local notation "sharedAdj" => LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
local notation "sharedRestrict" => LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict
local notation "sharedPostcomp" => LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp

/-- The join extension classified by a map into the shared overcategory. -/
private def sharedExtension {K C T : SSet.{u}} (p : K ⟶ C) (g : T ⟶ sharedOver p) :
    simplicialJoin T K ⟶ C :=
  (((sharedAdj K).homEquiv T (Under.mk p)).symm g).right

private theorem sharedExtension_injective {K C T : SSet.{u}} (p : K ⟶ C)
    {g g' : T ⟶ sharedOver p} (h : sharedExtension p g = sharedExtension p g') : g = g' :=
  ((sharedAdj K).homEquiv T (Under.mk p)).symm.injective (Under.UnderMorphism.ext h)

private theorem sharedExtension_isoShared {K C T : SSet.{u}} (p : K ⟶ C)
    (f : T ⟶ simplicialOvercategory p) :
    sharedExtension p (f ≫ (simplicialOvercategoryIsoShared p).hom) =
      (simplicialOvercategoryHomEquiv p T f).val :=
  simplicialOvercategoryIsoShared_homEquiv p f

private theorem sharedExtension_isoShared_hom {K C : SSet.{u}} (p : K ⟶ C) :
    sharedExtension p (simplicialOvercategoryIsoShared p).hom =
      (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val :=
  (congrArg (sharedExtension p) (Category.id_comp _).symm).trans
    (sharedExtension_isoShared p (𝟙 _))

private theorem sharedExtension_restrict {A B C T : SSet.{u}} (k : A ⟶ B) (p : B ⟶ C)
    (g : T ⟶ sharedOver p) :
    sharedExtension (k ≫ p) (g ≫ sharedRestrict k p) =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫ sharedExtension p g := by
  obtain ⟨a, rfl⟩ := ((sharedAdj B).homEquiv T (Under.mk p)).surjective g
  have h := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_homEquiv k p a
  refine (congrArg (fun m ↦ (((sharedAdj A).homEquiv T (Under.mk (k ≫ p))).symm m).right)
    h).trans ?_
  change (((sharedAdj A).homEquiv T (Under.mk (k ≫ p))).symm
      (((sharedAdj A).homEquiv T (Under.mk (k ≫ p)))
        (LeanFormalizations.Quasicategories.restrictJoinUnderRight k p a))).right =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫
      (((sharedAdj B).homEquiv T (Under.mk p)).symm
        (((sharedAdj B).homEquiv T (Under.mk p)) a)).right
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem sharedExtension_postcomp {K X Y T : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y)
    (g : T ⟶ sharedOver p) :
    sharedExtension (p ≫ q) (g ≫ sharedPostcomp p q) = sharedExtension p g ≫ q := by
  obtain ⟨a, rfl⟩ := ((sharedAdj K).homEquiv T (Under.mk p)).surjective g
  have h := LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv p q a
  refine (congrArg (fun m ↦ (((sharedAdj K).homEquiv T (Under.mk (p ≫ q))).symm m).right)
    h).trans ?_
  change (((sharedAdj K).homEquiv T (Under.mk (p ≫ q))).symm
      (((sharedAdj K).homEquiv T (Under.mk (p ≫ q)))
        (a ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl))).right =
    (((sharedAdj K).homEquiv T (Under.mk p)).symm
      (((sharedAdj K).homEquiv T (Under.mk p)) a)).right ≫ q
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem sharedExtension_eqToHom {K C T : SSet.{u}} {r r' : K ⟶ C} (h : r = r')
    (g : T ⟶ sharedOver r) :
    sharedExtension r'
        (g ≫ eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions h)) =
      sharedExtension r g := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- Restriction of the diagram commutes with the identification of the Book
and shared overcategories. -/
theorem simplicialOvercategoryRestrict_isoShared {A B C : SSet.{u}} (k : A ⟶ B) (p : B ⟶ C) :
    simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl ≫
        (simplicialOvercategoryIsoShared (k ≫ p)).hom =
      (simplicialOvercategoryIsoShared p).hom ≫ sharedRestrict k p := by
  apply sharedExtension_injective
  have hr := simplicialOvercategoryHomEquiv_restrict (p := p) (r := k ≫ p) k rfl (𝟙 _)
  rw [Category.id_comp] at hr
  rw [sharedExtension_isoShared, sharedExtension_restrict, sharedExtension_isoShared_hom, hr]

/-- Postcomposition with an ambient map commutes with the identification of
the Book and shared overcategories. -/
theorem simplicialOvercategoryPostcomp_isoShared {B X S : SSet.{u}} (p : B ⟶ X) (q : X ⟶ S) :
    simplicialOvercategoryPostcomp p q ≫ (simplicialOvercategoryIsoShared (p ≫ q)).hom =
      (simplicialOvercategoryIsoShared p).hom ≫ sharedPostcomp p q := by
  apply sharedExtension_injective
  have hq := simplicialOvercategoryHomEquiv_postcomp p q (𝟙 _)
  rw [Category.id_comp] at hq
  rw [sharedExtension_isoShared, sharedExtension_postcomp, sharedExtension_isoShared_hom, hq]

private theorem simplicialOvercategoryChange_isoShared {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (h : 𝟙 A ≫ (k ≫ p) ≫ q = k ≫ p ≫ q) :
    simplicialOvercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q h ≫
        (simplicialOvercategoryIsoShared (k ≫ p ≫ q)).hom =
      (simplicialOvercategoryIsoShared (k ≫ p)).hom ≫ sharedPostcomp (k ≫ p) q ≫
        (LeanFormalizations.Quasicategories.leftJoinExtensionsAssocIso k p q).hom := by
  apply sharedExtension_injective
  have hc := simplicialOvercategoryHomEquiv_change (k ≫ p) (𝟙 A) q h (𝟙 _)
  rw [Category.id_comp] at hc
  rw [LeanFormalizations.Quasicategories.leftJoinExtensionsAssocIso_hom_eqToHom,
    ← Category.assoc (simplicialOvercategoryIsoShared (k ≫ p)).hom,
    sharedExtension_eqToHom (Category.assoc k p q),
    sharedExtension_postcomp,
    sharedExtension_isoShared_hom, sharedExtension_isoShared, hc, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

private theorem isPullback_relativeSimplicialOvercategory_shared {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    IsPullback
      (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (k ≫ p)).hom :
        relativeSimplicialOvercategory k p q ⟶ _)
      (pullback.snd _ _ ≫ (simplicialOvercategoryIsoShared (p ≫ q)).hom)
      (sharedPostcomp (k ≫ p) q ≫
        (LeanFormalizations.Quasicategories.leftJoinExtensionsAssocIso k p q).hom)
      (sharedRestrict k (p ≫ q)) :=
  (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (simplicialOvercategoryIsoShared (k ≫ p))
    (simplicialOvercategoryIsoShared (p ≫ q)) (simplicialOvercategoryIsoShared (k ≫ p ≫ q))
    (by simp only [Iso.refl_hom, Category.id_comp]) (by simp only [Iso.refl_hom, Category.id_comp])
    (simplicialOvercategoryChange_isoShared k p q _)
    (simplicialOvercategoryRestrict_isoShared k (p ≫ q))

/-- The Book relative overcategory comparison of HTT Proposition 2.1.2.1 is
isomorphic, as an arrow, to the shared comparison. The source component
identifies the Book and shared overcategories and the target component is
induced on the pullbacks of restriction and postcomposition. -/
def simplicialOvercategoryRelativeComparisonIsoShared {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    Arrow.mk (simplicialOvercategoryRelativeComparison k p q) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison k p q) :=
  Arrow.isoMk (simplicialOvercategoryIsoShared p)
    (isPullback_relativeSimplicialOvercategory_shared k p q).isoPullback (by
      change (simplicialOvercategoryIsoShared p).hom ≫
          LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison k p q =
        simplicialOvercategoryRelativeComparison k p q ≫
          (isPullback_relativeSimplicialOvercategory_shared k p q).isoPullback.hom
      apply pullback.hom_ext
      · rw [Category.assoc (simplicialOvercategoryIsoShared p).hom,
          Category.assoc (simplicialOvercategoryRelativeComparison k p q),
          IsPullback.isoPullback_hom_fst,
          LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison_fst,
          simplicialOvercategoryRelativeComparison_fst_assoc]
        exact (simplicialOvercategoryRestrict_isoShared k p).symm
      · rw [Category.assoc (simplicialOvercategoryIsoShared p).hom,
          Category.assoc (simplicialOvercategoryRelativeComparison k p q),
          IsPullback.isoPullback_hom_snd,
          LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison_snd,
          simplicialOvercategoryRelativeComparison_snd_assoc]
        exact (simplicialOvercategoryPostcomp_isoShared p q).symm)

/-- The source component is the identification of the Book and shared overcategories. -/
@[simp]
theorem simplicialOvercategoryRelativeComparisonIsoShared_hom_left {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    (simplicialOvercategoryRelativeComparisonIsoShared k p q).hom.left =
      (simplicialOvercategoryIsoShared p).hom := by
  unfold simplicialOvercategoryRelativeComparisonIsoShared
  rfl

/-- The target component preserves the restriction leg of the pullbacks. -/
theorem simplicialOvercategoryRelativeComparisonIsoShared_hom_right_fst {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    (simplicialOvercategoryRelativeComparisonIsoShared k p q).hom.right ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (k ≫ p)).hom := by
  unfold simplicialOvercategoryRelativeComparisonIsoShared
  exact IsPullback.isoPullback_hom_fst _

/-- The target component preserves the postcomposition leg of the pullbacks. -/
theorem simplicialOvercategoryRelativeComparisonIsoShared_hom_right_snd {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    (simplicialOvercategoryRelativeComparisonIsoShared k p q).hom.right ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (simplicialOvercategoryIsoShared (p ≫ q)).hom := by
  unfold simplicialOvercategoryRelativeComparisonIsoShared
  exact IsPullback.isoPullback_hom_snd _

/-- An edge `f : x → y` satisfies the Cartesian condition for `p` if the
comparison `X/f → X/y ×_{S/p(y)} S/p(f)` is a trivial Kan fibration. The
diagram is restricted along `δ 0 : Δ[0] ⟶ Δ[1]`, the inclusion of the target
vertex `1`. This predicate is stated for every simplicial map `p`. HTT
Definition 2.4.1.1 uses it only for an inner fibration, as in
`IsPCartesianEdge`. -/
@[expose]
def IsCartesianEdge {X S : SSet.{u}} (p : X ⟶ S) (f : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  trivialKanFibrations
    (simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f p)

/-- HTT Definition 2.4.1.1. Let `p : X ⟶ S` be an inner fibration of
simplicial sets and `f : x → y` an edge of `X`. Then `f` is `p`-Cartesian if
the induced map `X/f → X/y ×_{S/p(y)} S/p(f)` is a trivial Kan fibration.
The instance argument records the inner-fibration hypothesis. -/
abbrev IsPCartesianEdge {X S : SSet.{u}} (p : X ⟶ S) [SSet.InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsCartesianEdge p f

/-- The Book Cartesian edge predicate agrees with the shared one for every
simplicial map, by the arrow isomorphism of relative comparisons and the
equality of the two descriptions of trivial Kan fibrations. -/
theorem isCartesianEdge_iff_shared {X S : SSet.{u}} (p : X ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p f ↔ LeanFormalizations.Quasicategories.IsCartesianEdge p f := by
  change trivialKanFibrations _ ↔ (monomorphisms SSet.{u}).rlp _
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations.arrow_mk_iso_iff
    (simplicialOvercategoryRelativeComparisonIsoShared (SSet.stdSimplex.δ (0 : Fin 2)) f p)

/-- HTT Definition 2.4.1.1 for an inner fibration agrees with the shared predicate. -/
theorem isPCartesianEdge_iff_shared {X S : SSet.{u}} (p : X ⟶ S) [SSet.InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPCartesianEdge p f ↔ LeanFormalizations.Quasicategories.IsCartesianEdge p f :=
  isCartesianEdge_iff_shared p f

end

end HigherToposTheory
