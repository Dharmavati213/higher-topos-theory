/-
The proof of `isPCartesianEdge_const` dualizes that of `isCocartesianEdge_const` in
LeanFormalizations/Quasicategories/CocartesianInverseEdges.lean, and the private
`leftJoinExtensions_eqToHom_app_right` is adapted from the private lemma of the same name in
LeanFormalizations/Quasicategories/RelativeSliceOpposite.lean, both at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import LeanFormalizations.Quasicategories.CartesianFibrations
public import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import LeanFormalizations.Quasicategories.CartesianBaseChange
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CartesianKanFiberCriterion
import LeanFormalizations.Quasicategories.CartesianTriangleCancellation
import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration
import LeanFormalizations.Quasicategories.RightFibrationCartesianCriterion
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation

/-!
# Cartesian edges and Cartesian fibrations

HTT Proposition 2.4.1.3, Remark 2.4.1.4, Proposition 2.4.1.5,
Corollary 2.4.1.6 and Proposition 2.4.1.7 (April 9, 2017, printed
pp. 115–117, [PDF pp. 133–135](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=133)),
and Definition 2.4.2.1 and Propositions 2.4.2.3 and 2.4.2.4 (printed
pp. 121–122, PDF pp. 139–140).

The statements use the Book predicate `IsCartesianEdge` of HTT Definition
2.4.1.1. It agrees with the
[shared Cartesian edge predicate](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/CartesianEdges.lean)
by `isCartesianEdge_iff_shared`. The Book Cartesian fibrations agree with the
[shared Cartesian fibrations](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/CartesianFibrations.lean),
whose theorems we reuse.

The shared library proves only the forward direction of Proposition
2.4.1.3 (3). We prove the converse here with the shared relative
overcategory comparisons, following the source: the comparison for `q ∘ p`
factors through the comparison for `p`, which is a right fibration, followed
by a base change of the comparison for `q`.

In Propositions 2.4.1.5 and 2.4.1.7 and Corollary 2.4.1.6 the source assumes
an inner fibration `p : C ⟶ D` between ∞-categories. We assume that `p` is an
inner fibration and `D` is a quasicategory. Then `C` is a quasicategory by
`SSet.quasicategory_of_innerFibration`, so these hypotheses are equivalent to
the source's.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "SharedCartesianEdge" => LeanFormalizations.Quasicategories.IsCartesianEdge

/-! ### Proposition 2.4.1.3 -/

/-- HTT Proposition 2.4.1.3 (1). Every edge of `X` is Cartesian for an
isomorphism `p : X ⟶ S`. -/
theorem isCartesianEdge_of_isIso {X S : SSet.{u}} (p : X ⟶ S) [IsIso p]
    (f : (Δ[1] : SSet.{u}) ⟶ X) : IsCartesianEdge p f :=
  (isCartesianEdge_iff_shared p f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations p
      (rlp_of_isIso _ p) f)

/-- HTT Proposition 2.4.1.3 (2). For a pullback square with `q : X' ⟶ X` over
`S' ⟶ S`, an edge `f` of `X'` is `p'`-Cartesian if `q(f)` is `p`-Cartesian.
This holds for every pullback square of simplicial sets. -/
theorem isCartesianEdge_of_isPullback {X' X S' S : SSet.{u}}
    {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback q p' p g)
    (f : (Δ[1] : SSet.{u}) ⟶ X') (hf : IsCartesianEdge p (f ≫ q)) : IsCartesianEdge p' f :=
  (isCartesianEdge_iff_shared p' f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_isPullback pb f
      ((isCartesianEdge_iff_shared p (f ≫ q)).1 hf))

/-- The "only if" direction of HTT Proposition 2.4.1.3 (3): if `f` is
`p`-Cartesian and `p(f)` is `q`-Cartesian, then `f` is `(q ∘ p)`-Cartesian.
This holds for all maps of simplicial sets. -/
theorem isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hp : IsCartesianEdge p f)
    (hq : IsCartesianEdge q (f ≫ p)) : IsCartesianEdge (p ≫ q) f :=
  (isCartesianEdge_iff_shared (p ≫ q) f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_comp p q f
      ((isCartesianEdge_iff_shared p f).1 hp) ((isCartesianEdge_iff_shared q (f ≫ p)).1 hq))

section CompositionConverse

open LeanFormalizations.Quasicategories
  (leftJoinExtensions leftJoinExtensionsPostcomp leftJoinExtensionsRestrict
   leftJoinExtensionsAssocIso leftJoinExtensionsRelativeComparison)

variable {C : Type*} [Category C] [HasPullbacks C]

/-- The map from `Ek ×_Fk F` to `Ek ×_Gk G` induced by a second
restriction square `rF ≫ bk = b ≫ rG`. -/
private def pullbackComparisonMap {Ek F Fk G Gk : C} (rF : F ⟶ Fk) (rG : G ⟶ Gk)
    (ak : Ek ⟶ Fk) (b : F ⟶ G) (bk : Fk ⟶ Gk) (hb : rF ≫ bk = b ≫ rG) :
    pullback ak rF ⟶ pullback (ak ≫ bk) rG :=
  pullback.lift (pullback.fst ak rF) (pullback.snd ak rF ≫ b) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, hb, Category.assoc])

private theorem pullbackComparisonMap_fst {Ek F Fk G Gk : C} (rF : F ⟶ Fk) (rG : G ⟶ Gk)
    (ak : Ek ⟶ Fk) (b : F ⟶ G) (bk : Fk ⟶ Gk) (hb : rF ≫ bk = b ≫ rG) :
    pullbackComparisonMap rF rG ak b bk hb ≫ pullback.fst _ _ = pullback.fst ak rF :=
  pullback.lift_fst _ _ _

private theorem pullbackComparisonMap_snd {Ek F Fk G Gk : C} (rF : F ⟶ Fk) (rG : G ⟶ Gk)
    (ak : Ek ⟶ Fk) (b : F ⟶ G) (bk : Fk ⟶ Gk) (hb : rF ≫ bk = b ≫ rG) :
    pullbackComparisonMap rF rG ak b bk hb ≫ pullback.snd _ _ = pullback.snd ak rF ≫ b :=
  pullback.lift_snd _ _ _

/-- The map `Ek ×_Fk F ⟶ Ek ×_Gk G` is a base change of the comparison
`F ⟶ Fk ×_Gk G`. -/
private theorem isPullback_pullbackComparisonMap {Ek F Fk G Gk : C}
    (rF : F ⟶ Fk) (rG : G ⟶ Gk) (ak : Ek ⟶ Fk) (b : F ⟶ G) (bk : Fk ⟶ Gk)
    (hb : rF ≫ bk = b ≫ rG) :
    IsPullback (pullback.snd ak rF) (pullbackComparisonMap rF rG ak b bk hb)
      (pullback.lift rF b hb)
      (pullback.lift (pullback.fst (ak ≫ bk) rG ≫ ak) (pullback.snd (ak ≫ bk) rG) (by
        rw [Category.assoc, pullback.condition])) := by
  have bot : IsPullback
      (pullback.lift (pullback.fst (ak ≫ bk) rG ≫ ak) (pullback.snd (ak ≫ bk) rG) (by
        rw [Category.assoc, pullback.condition]) : pullback (ak ≫ bk) rG ⟶ pullback bk rG)
      (pullback.fst (ak ≫ bk) rG) (pullback.fst bk rG) ak := by
    refine IsPullback.of_right (h₁₂ := pullback.snd bk rG) (h₂₂ := bk) (v₁₃ := rG) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback bk rG).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback (ak ≫ bk) rG).flip
  refine IsPullback.of_bot ?_ ?_ bot
  · rw [pullbackComparisonMap, pullback.lift_fst, pullback.lift_fst]
    exact (IsPullback.of_hasPullback ak rF).flip
  · rw [pullbackComparisonMap]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.condition]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd]

private theorem leftJoinExtensions_eqToHom_app_right {K X : SSet.{u}} {r r' : K ⟶ X}
    (h : r = r') (d : SimplexCategoryᵒᵖ) (t : (leftJoinExtensions r).obj d) :
    ((eqToHom (congrArg leftJoinExtensions h)).app d t).right = t.right := by
  subst h
  rfl

/-- Postcomposition of overcategories is functorial up to reassociation. -/
private theorem leftJoinExtensionsPostcomp_comp {K X Y Z : SSet.{u}} (s : K ⟶ X)
    (p : X ⟶ Y) (q : Y ⟶ Z) :
    leftJoinExtensionsPostcomp s p ≫ leftJoinExtensionsPostcomp (s ≫ p) q =
      leftJoinExtensionsPostcomp s (p ≫ q) ≫
        eqToHom (congrArg leftJoinExtensions (Category.assoc s p q).symm) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  change ((leftJoinExtensionsPostcomp (s ≫ p) q).app d
      ((leftJoinExtensionsPostcomp s p).app d a)).right =
    ((eqToHom (congrArg leftJoinExtensions (Category.assoc s p q).symm)).app d
      ((leftJoinExtensionsPostcomp s (p ≫ q)).app d a)).right
  rw [leftJoinExtensions_eqToHom_app_right (Category.assoc s p q).symm]
  exact Category.assoc _ _ _

/-- The converse of the shared composition law for an inner fibration `p`,
following the source proof. The comparison `ψ` for `q ∘ p` factors as the
comparison `ψ'` for `p` followed by a base change `ψ''` of the comparison for
`q` at `p(f)`. Then `ψ''` lifts against monomorphisms, and `ψ'` is a right
fibration because `p` is an inner fibration, so `ψ'` lifts against
monomorphisms. -/
private theorem sharedCartesianEdge_of_comp {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : SharedCartesianEdge q (e ≫ p)) (hpq : SharedCartesianEdge (p ≫ q) e) :
    SharedCartesianEdge p e := by
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  let rF := leftJoinExtensionsRestrict k (e ≫ p)
  let rG := leftJoinExtensionsRestrict k ((e ≫ p) ≫ q)
  let ak := leftJoinExtensionsPostcomp (k ≫ e) p ≫ (leftJoinExtensionsAssocIso k e p).hom
  let b := leftJoinExtensionsPostcomp (e ≫ p) q
  let bk := leftJoinExtensionsPostcomp (k ≫ e ≫ p) q ≫
    (leftJoinExtensionsAssocIso k (e ≫ p) q).hom
  have hb : rF ≫ bk = b ≫ rG :=
    LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_postcomp k (e ≫ p) q
  let ψ := pullbackComparisonMap rF rG ak b bk hb
  have hψ : (monomorphisms SSet.{u}).rlp ψ :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_pullbackComparisonMap rF rG ak b bk hb) hq
  have h₁ : e ≫ p ≫ q = (e ≫ p) ≫ q := (Category.assoc e p q).symm
  have h₂ : k ≫ e ≫ p ≫ q = k ≫ (e ≫ p) ≫ q := congrArg (k ≫ ·) h₁
  let αpq := leftJoinExtensionsPostcomp (k ≫ e) (p ≫ q) ≫
    (leftJoinExtensionsAssocIso k e (p ≫ q)).hom
  let rGpq := leftJoinExtensionsRestrict k (e ≫ p ≫ q)
  have pb : IsPullback (pullback.fst αpq rGpq)
      (pullback.snd αpq rGpq ≫ eqToHom (congrArg leftJoinExtensions h₁)) (ak ≫ bk) rG := by
    refine (IsPullback.of_hasPullback αpq rGpq).of_iso (Iso.refl _) (Iso.refl _)
      (eqToIso (congrArg leftJoinExtensions h₁)) (eqToIso (congrArg leftJoinExtensions h₂))
      (by simp) (by simp) ?_ ?_
    · simp only [αpq, ak, bk, Iso.refl_hom, Category.id_comp, eqToIso.hom,
        LeanFormalizations.Quasicategories.leftJoinExtensionsAssocIso_hom_eqToHom,
        Category.assoc]
      rw [← Category.assoc (eqToHom _) (leftJoinExtensionsPostcomp (k ≫ e ≫ p) q),
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_eqToHom
          (Category.assoc k e p) q]
      simp only [Category.assoc]
      rw [← Category.assoc (leftJoinExtensionsPostcomp (k ≫ e) p)
        (leftJoinExtensionsPostcomp ((k ≫ e) ≫ p) q), leftJoinExtensionsPostcomp_comp]
      simp only [Category.assoc, eqToHom_trans]
    · simp only [rGpq, eqToIso.hom]
      exact (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_eqToHom k h₁).symm
  have w : 𝟙 _ ≫ (leftJoinExtensionsRelativeComparison k e p ≫ ψ) =
      leftJoinExtensionsRelativeComparison k e (p ≫ q) ≫ pb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [Category.id_comp, Category.assoc, ψ, pullbackComparisonMap_fst,
        IsPullback.isoPullback_hom_fst]
      exact (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison_fst
        k e p).trans
          (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison_fst
            k e (p ≫ q)).symm
    · simp only [Category.id_comp, Category.assoc, ψ, pullbackComparisonMap_snd,
        IsPullback.isoPullback_hom_snd]
      rw [← Category.assoc,
        LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison_snd,
        ← Category.assoc,
        LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison_snd]
      exact leftJoinExtensionsPostcomp_comp e p q
  have hcomp : (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsRelativeComparison k e p ≫ ψ) :=
    ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk (f := Arrow.mk (leftJoinExtensionsRelativeComparison k e (p ≫ q)))
        (g := Arrow.mk (leftJoinExtensionsRelativeComparison k e p ≫ ψ))
        (Iso.refl _) pb.isoPullback w)).1 hpq
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_rightFibrations_of_rlp_comp
    _ ψ (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsRelativeComparison
      k e p) hψ hcomp

end CompositionConverse

/-- The "if" direction of HTT Proposition 2.4.1.3 (3): for an inner fibration
`p`, if `p(f)` is `q`-Cartesian and `f` is `(q ∘ p)`-Cartesian, then `f` is
`p`-Cartesian. The map `q` may be arbitrary. -/
theorem isCartesianEdge_of_isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : IsCartesianEdge q (f ≫ p)) (hpq : IsCartesianEdge (p ≫ q) f) :
    IsPCartesianEdge p f :=
  (isPCartesianEdge_iff_shared p f).2
    (sharedCartesianEdge_of_comp p q f ((isCartesianEdge_iff_shared q (f ≫ p)).1 hq)
      ((isCartesianEdge_iff_shared (p ≫ q) f).1 hpq))

/-- HTT Proposition 2.4.1.3 (3). Let `p : X ⟶ Y` be an inner fibration and
`q : Y ⟶ Z` a map, and let `f` be an edge of `X` such that `p(f)` is
`q`-Cartesian. Then `f` is `p`-Cartesian if and only if `f` is
`(q ∘ p)`-Cartesian. The source also assumes that `q` is an inner fibration. -/
theorem isPCartesianEdge_iff_isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : IsCartesianEdge q (f ≫ p)) :
    IsPCartesianEdge p f ↔ IsCartesianEdge (p ≫ q) f :=
  ⟨fun hp ↦ isCartesianEdge_comp p q f hp hq,
    isCartesianEdge_of_isCartesianEdge_comp p q f hq⟩

/-! ### Remark 2.4.1.4 -/

/-- HTT Remark 2.4.1.4. An edge `f` is `p`-Cartesian if and only if, for
every `n ≥ 2`, every last outer horn `Λⁿₙ ⟶ X` whose edge `Δ^{n-1,n}` is `f`
extends to `Δⁿ` over every given `n`-simplex of `S`. Here the dimension is
`0 + n + 2` for `n : ℕ`, and `LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n`
is the edge between the last two vertices. This holds for every map `p`. -/
theorem isCartesianEdge_iff_hasLift_lastOuterHorn {X S : SSet.{u}} (p : X ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p f ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
        {c : Δ[0 + n + 2] ⟶ S} (sq : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c),
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d = f → sq.HasLift :=
  (isCartesianEdge_iff_shared p f).trans
    (LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn p f)

/-- HTT Remark 2.4.1.4 (∗). Let `C` be an ∞-category and `p : C ⟶ S` a map
to a terminal simplicial set, such as `Δ[0]`. A morphism `f` of `C` is
`p`-Cartesian if and only if it is an equivalence, that is, an isomorphism
in the homotopy category. -/
theorem isCartesianEdge_iff_isIso_homMk_of_isTerminal {C S : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ S) (hS : IsTerminal S) {x y : C _⦋0⦌} (f : Edge x y) :
    IsCartesianEdge p (yonedaEquiv.symm f.edge) ↔ IsIso (HomotopyCategory.homMk f) :=
  (isCartesianEdge_iff_shared p _).trans
    ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal p hS f).trans
      (isIso_homMk_iff_nonempty_invStruct f).symm)

/-! ### Proposition 2.4.1.5, Corollary 2.4.1.6 and Proposition 2.4.1.7 -/

/-- HTT Proposition 2.4.1.5. Let `p : C ⟶ D` be an inner fibration between
∞-categories and `f` a morphism of `C`. Then `f` is an equivalence if and only
if `f` is `p`-Cartesian and `p(f)` is an equivalence in `D`. -/
theorem isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map {C D : SSet.{u}}
    [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] {x y : C _⦋0⦌} (f : Edge x y) :
    IsIso (HomotopyCategory.homMk f) ↔
      IsPCartesianEdge p (yonedaEquiv.symm f.edge) ∧
        IsIso (HomotopyCategory.homMk (f.map p)) := by
  have : C.Quasicategory := quasicategory_of_innerFibration p
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct,
    isPCartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.invStruct_iff_isCartesianEdge_and_invStruct_map p f

/-- HTT Corollary 2.4.1.6. For an inner fibration `p : C ⟶ D` between
∞-categories, every degenerate edge of `C`, that is, every identity morphism,
is `p`-Cartesian. The degenerate edge at `x` is the constant map
`Δ[1] ⟶ C` at `x`. -/
theorem isPCartesianEdge_const {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] (x : C _⦋0⦌) :
    IsPCartesianEdge p (SSet.const (X := Δ[1]) x) := by
  rw [isPCartesianEdge_iff_shared]
  apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  rw [Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

/-- HTT Corollary 2.4.1.6 for the identity morphism `id_x : x ⟶ x`, the
edge `s₀(x)`. -/
theorem isPCartesianEdge_id {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] (x : C _⦋0⦌) :
    IsPCartesianEdge p (yonedaEquiv.symm (Edge.id x).edge) := by
  have h : yonedaEquiv.symm (Edge.id x).edge = SSet.const (X := Δ[1]) x := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, yonedaEquiv_const]
  rw [h]
  exact isPCartesianEdge_const p x

/-- HTT Proposition 2.4.1.7. Let `p : C ⟶ D` be an inner fibration between
∞-categories and `σ : Δ[2] ⟶ C` a 2-simplex with edges `f : C₀ ⟶ C₁`,
`g : C₁ ⟶ C₂` and `h : C₀ ⟶ C₂`, the faces opposite the vertices `2`, `0` and
`1`. If `g` is `p`-Cartesian, then `f` is `p`-Cartesian if and only if `h` is
`p`-Cartesian. The base must be a quasicategory: the shared
`exists_innerFibration_cartesian_triangle_cancellation_counterexample` is an
inner fibration over a base that is not a quasicategory for which the
cancellation fails. -/
theorem isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last {C D : SSet.{u}}
    [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hg : IsPCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsPCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsPCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  rw [isPCartesianEdge_iff_shared, isPCartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCartesianEdge_first_iff_long_of_isCartesianEdge_last
    p σ ((isPCartesianEdge_iff_shared p _).1 hg)

/-! ### Definition 2.4.2.1 -/

/-- HTT Definition 2.4.2.1. A map `p : X ⟶ S` is a Cartesian fibration if
(1) `p` is an inner fibration and (2) for every edge `f : x ⟶ y` of `S` and
every vertex `ỹ` of `X` with `p(ỹ) = y` there is a `p`-Cartesian edge
`f̃ : x̃ ⟶ ỹ` with `p(f̃) = f`. The target of an edge is its restriction along
`δ 0 : Δ[0] ⟶ Δ[1]`. Under (1), `IsCartesianEdge p` is `IsPCartesianEdge p`. -/
def IsCartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  InnerFibration p ∧
    ∀ (f : (Δ[1] : SSet.{u}) ⟶ S) (y : (Δ[0] : SSet.{u}) ⟶ X),
      y ≫ p = stdSimplex.δ (0 : Fin 2) ≫ f →
      ∃ f' : (Δ[1] : SSet.{u}) ⟶ X,
        stdSimplex.δ (0 : Fin 2) ≫ f' = y ∧ f' ≫ p = f ∧ IsCartesianEdge p f'

/-- HTT Definition 2.4.2.1. A map `p` is a coCartesian fibration if its
opposite `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ` is a Cartesian fibration. -/
def IsCocartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  IsCartesianFibration (opFunctor.map p)

/-- The Book Cartesian fibrations are the shared Cartesian fibrations. -/
theorem isCartesianFibration_iff_shared {X S : SSet.{u}} (p : X ⟶ S) :
    IsCartesianFibration p ↔ LeanFormalizations.Quasicategories.cartesianFibrations p := by
  unfold IsCartesianFibration LeanFormalizations.Quasicategories.cartesianFibrations
  simp only [isCartesianEdge_iff_shared, innerFibration_iff]
  exact and_congr_right fun _ ↦ forall_comm

/-- The Book coCartesian fibrations are the shared cocartesian fibrations,
which the shared library defines through outgoing cocartesian lifts. -/
theorem isCocartesianFibration_iff_shared {X S : SSet.{u}} (p : X ⟶ S) :
    IsCocartesianFibration p ↔ LeanFormalizations.Quasicategories.cocartesianFibrations p :=
  (isCartesianFibration_iff_shared _).trans
    (LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations p).symm

/-- A Cartesian fibration is an inner fibration. -/
theorem IsCartesianFibration.innerFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : InnerFibration p :=
  hp.1

/-! ### Proposition 2.4.2.3 -/

/-- HTT Proposition 2.4.2.3 (1). Every isomorphism is a Cartesian fibration. -/
theorem isCartesianFibration_of_isIso {X S : SSet.{u}} (p : X ⟶ S) [IsIso p] :
    IsCartesianFibration p :=
  (isCartesianFibration_iff_shared p).2
    (LeanFormalizations.Quasicategories.cartesianFibrations_of_isIso p)

/-- HTT Proposition 2.4.2.3 (2). Cartesian fibrations are stable under base
change. -/
theorem isCartesianFibration_of_isPullback {X' X S' S : SSet.{u}}
    {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback q p' p g)
    (hp : IsCartesianFibration p) : IsCartesianFibration p' :=
  (isCartesianFibration_iff_shared p').2
    (LeanFormalizations.Quasicategories.cartesianFibrations_of_isPullback pb
      ((isCartesianFibration_iff_shared p).1 hp))

/-- HTT Proposition 2.4.2.3 (3). A composite of Cartesian fibrations is a
Cartesian fibration. -/
theorem isCartesianFibration_comp {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    IsCartesianFibration (p ≫ q) :=
  (isCartesianFibration_iff_shared (p ≫ q)).2
    (LeanFormalizations.Quasicategories.cartesianFibrations_comp p q
      ((isCartesianFibration_iff_shared p).1 hp) ((isCartesianFibration_iff_shared q).1 hq))

/-! ### Proposition 2.4.2.4 -/

/-- HTT Proposition 2.4.2.4, (1) ⇔ (2). A map is a right fibration if and
only if it is a Cartesian fibration and every edge is Cartesian. The source
assumes an inner fibration, which each side implies. -/
theorem isRightFibration_iff_isCartesianFibration_and_isCartesianEdge {X S : SSet.{u}}
    (p : X ⟶ S) :
    IsRightFibration p ↔
      IsCartesianFibration p ∧ ∀ f : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p f := by
  rw [isRightFibration_iff_rightFibrations, isCartesianFibration_iff_shared]
  simp only [isCartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.rightFibrations_iff_cartesianFibrations_and_all_edges p

/-- HTT Proposition 2.4.2.4, (2) ⇔ (3). A map `p : X ⟶ S` is a right
fibration if and only if it is a Cartesian fibration and every fiber
`X ×_S {s}` over a vertex `s` of `S` is a Kan complex. The fiber is the
actual pullback along the vertex `Δ[0] ⟶ S`. -/
theorem isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber {X S : SSet.{u}}
    (p : X ⟶ S) :
    IsRightFibration p ↔
      IsCartesianFibration p ∧
        ∀ s : S _⦋0⦌, (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex := by
  rw [isRightFibration_iff_rightFibrations, isCartesianFibration_iff_shared,
    LeanFormalizations.Quasicategories.rightFibrations_iff_cartesianFibrations_and_kanFibers]
  refine and_congr_right fun _ ↦ ⟨fun h s ↦ h _, fun h y ↦ ?_⟩
  have hy : y = SSet.const (yonedaEquiv y) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact hy ▸ h (yonedaEquiv y)

/-- HTT Proposition 2.4.2.4. For an inner fibration `p : X ⟶ S` the
following are equivalent: (1) `p` is a Cartesian fibration and every edge of
`X` is `p`-Cartesian; (2) `p` is a right fibration; (3) `p` is a Cartesian
fibration and every fiber of `p` over a vertex of `S` is a Kan complex. -/
theorem isCartesianFibration_tfae {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    List.TFAE
      [IsCartesianFibration p ∧ ∀ f : (Δ[1] : SSet.{u}) ⟶ X, IsPCartesianEdge p f,
        IsRightFibration p,
        IsCartesianFibration p ∧
          ∀ s : S _⦋0⦌, (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex] := by
  tfae_have 2 ↔ 1 := isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p
  tfae_have 2 ↔ 3 := isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber p
  tfae_finish

end

end HigherToposTheory
