/-
The construction of `fatOvercategory` and its universal property mirrors `fatUndercategory`
in `HigherToposTheory/Chapter4/FatUndercategory.lean`, reusing the private density helpers
`sliceHomEquiv`, `sliceHomEquiv_naturality`, and `sliceHomEquiv_stdSimplex` from
`HigherToposTheory/Chapter1/SimplicialOvercategories.lean`. The proof of
`fatJoinOpIso_comparison` uses the private helpers `color` and `color_ext` from
LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean, and the proof of
`hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison` uses the private helpers
`hasSimplicialHomotopyInverse_op` and `kanComplex_of_iso` from
LeanFormalizations/Quasicategories/MappingSpaceCylinderOpposite.lean, both at
add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.HFinalInvariance
public import HigherToposTheory.Chapter2.OvercategoryChange
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter4.FatJoinGeneral
public import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
public import HigherToposTheory.Chapter4.FatUndercategoryFibres
public import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

import all HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The fat overcategory

[HTT Remark 4.2.1.9, April 9, 2017, printed p. 242](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=260)
dualizes the fat undercategory construction of §4.2.1: for any map of simplicial sets `p : K ⟶ X`,
there is a simplicial set `X^{/p}` (`fatOvercategory p`) satisfying the universal mapping property
`Hom_{Set_Δ}(K', X^{/p}) ≃ Hom_{(Set_Δ)_{K/}}(K' ⋄ K, X)` (`fatOvercategoryHomEquiv`, naturally in
`K'`).

## Contents

- **Definition and universal property** (`fatJoinOverRight`,
  `fatJoinOverRight_preservesColimitsOfShape`, `fatOvercategory`, `fatOvercategorySimplexEquiv`,
  `fatOvercategoryHomEquiv`, `fatOvercategoryHomEquiv_naturality`,
  `fatOvercategoryHomEquiv_stdSimplex`): `fatOvercategory p` is the presheaf whose `n`-simplices
  are maps `Δⁿ ⋄ K ⟶ X` restricting to `p` on `K`. Since `K' ↦ K' ⋄ K` preserves all small colimits
  into `Under K`, the density argument yields the natural bijection for arbitrary `K'`.
- **Projection and comparison** (`fatOvercategoryProjection`, `fatOvercategoryProjection_homEquiv`,
  `fatOvercategoryComparison`, `fatOvercategoryHomEquiv_comparison`,
  `fatOvercategoryComparison_projection`): restriction to the free left factor gives
  `X^{/p} ⟶ X`, and precomposition with `fatJoinComparison` gives `X_{/p} ⟶ X^{/p}` commuting
  with the projections to `X`.
- **Duality with `fatUndercategory`** (`fatJoinOpIso`, `fatOvercategoryOpIso`,
  `simplicialOvercategoryOpIso`, `fatOvercategoryChange`, `relativeFatOvercategory`,
  `fatOvercategoryRelativeComparison`, `isRightFibration_fatOvercategoryRelativeComparison`,
  `isRightFibration_fatOvercategoryRelativeComparison_of_hasLiftingProperty`,
  `isRightFibration_fatOvercategoryProjection`, `quasicategory_fatOvercategory`,
  `categoricalEquivalences_fatOvercategoryComparison`,
  `isCategoricalEquivalence_fatOvercategoryComparison`, `isHFinal_fatOvercategoryComparison_iff`,
  `exists_isHFinal_simplicialOvercategory_iff`, `fatOvercategoryFiber`,
  `fatOvercategoryFiberComparison`, `kanComplex_simplicialOvercategoryFiber`,
  `kanComplex_fatOvercategoryFiber`, `hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison`):
  passing to simplicial opposites reverses the factors of the fat join (`(X ⋄ Y)ᵒᵖ ≅ Yᵒᵖ ⋄ Xᵒᵖ`)
  and identifies `(X^{/p})ᵒᵖ ≅ (Xᵒᵖ)^{pᵒᵖ/}`, transporting the full duals of Proposition 4.2.1.5
  (including the limit/finality reformulation), Proposition 4.2.1.6 (relative right fibration,
  projection right fibration, and quasicategory fibrancy), and Corollary 4.2.1.7 (Kan fiber
  homotopy equivalence).

All simplicial sets live in a single universe `u`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (simplicialJoinOpIso simplicialJoinOpIso_inl simplicialJoinOpIso_inr
   simplicialJoinOpIso_naturality)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Definition

/-- The fat join with a fixed right factor, under its canonical right inclusion. -/
@[expose]
def fatJoinOverRight (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  Under.lift (fatJoinFixedRight K)
    { app Y := fatJoinInr Y K
      naturality := by
        intro X Y f
        change 𝟙 K ≫ fatJoinInr Y K = fatJoinInr X K ≫ fatJoin.map f (𝟙 K)
        rw [fatJoin.inr_map] }

/-- The fat join with a fixed right factor preserves colimits under that factor. -/
theorem fatJoinOverRight_preservesColimitsOfShape (J : Type u) [Category* J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (fatJoinOverRight K) := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  let R := fatJoinFixedRight K
  have h : @IsIso SSet.{u} _ K (R.obj E) (fatJoinInr E K) :=
    isIso_fatJoinInr_of_isInitial (E := E) initialIsInitial K
  let e : K ≅ R.obj E := @asIso SSet.{u} _ K (R.obj E) (fatJoinInr E K) h
  let A := (Under.equivalenceOfIsInitial (X := E) initialIsInitial).inverse
  let B := Under.post (X := E) R
  let C := Under.map e.hom
  let : IsConnected (WithInitial J) := isConnected_of_isInitial _ WithInitial.starInitial
  let : PreservesColimitsOfShape (WithInitial J) R :=
    fatJoinFixedRight_preservesConnectedColimits K (WithInitial J)
  let i : A ⋙ B ⋙ C ≅ fatJoinOverRight K :=
    NatIso.ofComponents (fun U ↦ Under.isoMk (Iso.refl _) (by
      change fatJoinInr E K ≫ fatJoin.map (initial.to U) (𝟙 K) ≫ 𝟙 _ = fatJoinInr U K
      rw [Category.comp_id, fatJoin.inr_map, Category.id_comp])) (by
      intro X Y f
      apply Under.UnderMorphism.ext
      change R.map f ≫ 𝟙 (R.obj Y) = 𝟙 (R.obj X) ≫ R.map f
      rw [Category.comp_id, Category.id_comp])
  exact preservesColimitsOfShape_of_natIso i

private instance (K : SSet.{u}) : PreservesColimitsOfSize.{0, u} (fatJoinOverRight K) :=
  ⟨fun {J} _ ↦ fatJoinOverRight_preservesColimitsOfShape J K⟩

/-- **HTT Remark 4.2.1.9: the fat overcategory** `X^{/p}` of a diagram `p : K ⟶ X`.
An `n`-simplex is a map `Δⁿ ⋄ K ⟶ X` that restricts to `p` on `K`, and a simplex operator acts
by the fat join with the identity of `K`. -/
@[expose]
def fatOvercategory {K X : SSet.{u}} (p : K ⟶ X) : SSet.{u} :=
  (SSet.stdSimplex.{u} ⋙ fatJoinOverRight K).op ⋙ CategoryTheory.yoneda.obj (Under.mk p)

private def fatJoinOverRightHomEquiv {K X : SSet.{u}} (p : K ⟶ X) (Y : SSet.{u}) :
    ((fatJoinOverRight K).obj Y ⟶ Under.mk p) ≃
      { f : fatJoin Y K ⟶ X // fatJoinInr Y K ≫ f = p } := by
  change (Under.mk (fatJoinInr Y K) ⟶ Under.mk p) ≃ _
  exact
    { toFun α := ⟨α.right, Under.w α⟩
      invFun α := Under.homMk α.val α.property
      left_inv α := Under.UnderMorphism.ext rfl
      right_inv α := Subtype.ext rfl }

/-- An `n`-simplex of `X^{/p}` is a map `Δⁿ ⋄ K ⟶ X` that restricts to `p` on `K`. -/
def fatOvercategorySimplexEquiv {K X : SSet.{u}} (p : K ⟶ X) (n : SimplexCategory) :
    (fatOvercategory p).obj (op n) ≃
      { f : fatJoin (SSet.stdSimplex.obj n) K ⟶ X //
        fatJoinInr (SSet.stdSimplex.obj n) K ≫ f = p } :=
  fatJoinOverRightHomEquiv p (SSet.stdSimplex.obj n)

/-- A simplex operator acts on the free left factor of the fat join. -/
theorem fatOvercategorySimplexEquiv_naturality {K X : SSet.{u}} (p : K ⟶ X)
    {m n : SimplexCategory} (f : m ⟶ n) (x : (fatOvercategory p).obj (op n)) :
    (fatOvercategorySimplexEquiv p m ((fatOvercategory p).map f.op x)).val =
      fatJoin.map (SSet.stdSimplex.map f) (𝟙 K) ≫ (fatOvercategorySimplexEquiv p n x).val := by
  rfl

/-- The map `Δⁿ ⋄ K ⟶ X` of a simplex is its component under `K`. -/
@[simp]
theorem fatOvercategorySimplexEquiv_apply {K X : SSet.{u}} (p : K ⟶ X) (n : SimplexCategory)
    (x : (fatOvercategory p).obj (op n)) :
    (fatOvercategorySimplexEquiv p n x).val =
      Under.Hom.right (f := (fatJoinOverRight K).obj (SSet.stdSimplex.obj n)) (g := Under.mk p)
        x := by
  rfl

/-- The simplex given by a map `Δⁿ ⋄ K ⟶ X` restricting to `p` is that map under `K`. -/
@[simp]
theorem fatOvercategorySimplexEquiv_symm_apply {K X : SSet.{u}} (p : K ⟶ X)
    (n : SimplexCategory) (f : { f : fatJoin (SSet.stdSimplex.obj n) K ⟶ X //
      fatJoinInr (SSet.stdSimplex.obj n) K ≫ f = p }) :
    (fatOvercategorySimplexEquiv p n).symm f =
      Under.homMk (U := (fatJoinOverRight K).obj (SSet.stdSimplex.obj n)) (V := Under.mk p)
        f.val f.property := by
  rfl

/-- **HTT Remark 4.2.1.9 (universal mapping property of `X^{/p}`):**
maps `K' ⟶ X^{/p}` correspond bijectively to maps `K' ⋄ K ⟶ X` restricting to `p` on `K`. -/
def fatOvercategoryHomEquiv {K X : SSet.{u}} (p : K ⟶ X) (K' : SSet.{u}) :
    (K' ⟶ fatOvercategory p) ≃ { f : fatJoin K' K ⟶ X // fatJoinInr K' K ≫ f = p } :=
  (sliceHomEquiv (fatJoinOverRight K) (Under.mk p) K').trans (fatJoinOverRightHomEquiv p K')

/-- The universal property of `X^{/p}` is natural in the test object `K'`. -/
theorem fatOvercategoryHomEquiv_naturality {K X Y Z : SSet.{u}} (p : K ⟶ X)
    (f : Y ⟶ Z) (x : Z ⟶ fatOvercategory p) :
    (fatOvercategoryHomEquiv p Y (f ≫ x)).val =
      fatJoin.map f (𝟙 K) ≫ (fatOvercategoryHomEquiv p Z x).val :=
  congrArg (fun α ↦ α.right) (sliceHomEquiv_naturality (fatJoinOverRight K) (Under.mk p) f x)

/-- On a standard simplex, the universal property is the Yoneda simplex. -/
theorem fatOvercategoryHomEquiv_stdSimplex {K X : SSet.{u}} (p : K ⟶ X) (n : SimplexCategory)
    (f : SSet.stdSimplex.obj n ⟶ fatOvercategory p) :
    (fatOvercategoryHomEquiv p (SSet.stdSimplex.obj n) f).val =
      (fatOvercategorySimplexEquiv p n (SSet.yonedaEquiv f)).val := by
  let r := fatJoinOverRight K
  let f' : SSet.stdSimplex.obj n ⟶ (SSet.stdSimplex ⋙ r).op ⋙ yoneda.obj (Under.mk p) := f
  let e := sliceHomEquiv r (Under.mk p) (SSet.stdSimplex.obj n)
  have h := sliceHomEquiv_stdSimplex r (Under.mk p) n (e f')
  have hf := congrArg SSet.yonedaEquiv ((e.symm_apply_apply f').symm.trans h)
  exact congrArg Under.Hom.right ((Equiv.apply_symm_apply _ _).symm.trans hf.symm)

end Definition

section Maps

/-- The projection `X^{/p} ⟶ X` restricts a fat join extension to the free left factor. -/
def fatOvercategoryProjection {K X : SSet.{u}} (p : K ⟶ X) : fatOvercategory p ⟶ X :=
  fatJoinInl (fatOvercategory p) K ≫ (fatOvercategoryHomEquiv p _ (𝟙 _)).val

/-- The projection of a probe restricts its extension to the free left factor. -/
theorem fatOvercategoryProjection_homEquiv {K X T : SSet.{u}} (p : K ⟶ X)
    (f : T ⟶ fatOvercategory p) :
    f ≫ fatOvercategoryProjection p =
      fatJoinInl T K ≫ (fatOvercategoryHomEquiv p T f).val := by
  have h := fatOvercategoryHomEquiv_naturality p f (𝟙 (fatOvercategory p))
  rw [Category.comp_id] at h
  rw [h, fatJoin.inl_map_assoc]
  rfl

/-- The canonical comparison `X_{/p} ⟶ X^{/p}` (dual of HTT Proposition 4.2.1.5): precompose a
join extension with `K' ⋄ K ⟶ K' ⋆ K`. -/
def fatOvercategoryComparison {K X : SSet.{u}} (p : K ⟶ X) :
    simplicialOvercategory p ⟶ fatOvercategory p :=
  (fatOvercategoryHomEquiv p (simplicialOvercategory p)).symm
    ⟨fatJoinComparison (simplicialOvercategory p) K ≫
      (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val, by
      rw [fatJoinInr_comparison_assoc]
      exact (simplicialOvercategoryHomEquiv p _ (𝟙 _)).property⟩

/-- On every probe, the comparison precomposes with `T ⋄ K ⟶ T ⋆ K`. -/
theorem fatOvercategoryHomEquiv_comparison {K X T : SSet.{u}} (p : K ⟶ X)
    (x : T ⟶ simplicialOvercategory p) :
    (fatOvercategoryHomEquiv p T (x ≫ fatOvercategoryComparison p)).val =
      fatJoinComparison T K ≫ (simplicialOvercategoryHomEquiv p T x).val := by
  have hx := simplicialOvercategoryHomEquiv_naturality p x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [fatOvercategoryHomEquiv_naturality, fatOvercategoryComparison, Equiv.apply_symm_apply,
    fatJoinComparison_naturality_assoc, hx]

/-- The comparison `X_{/p} ⟶ X^{/p}` commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem fatOvercategoryComparison_projection {K X : SSet.{u}} (p : K ⟶ X) :
    fatOvercategoryComparison p ≫ fatOvercategoryProjection p =
      simplicialOvercategoryProjection p := by
  have h := fatOvercategoryHomEquiv_comparison p (𝟙 _)
  rw [Category.id_comp] at h
  rw [fatOvercategoryProjection_homEquiv, h, fatJoinInl_comparison_assoc]
  exact (simplicialOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans (Category.id_comp _)

/-- Restrict a diagram along `i` and change the ambient simplicial set by `q`. -/
def fatOvercategoryChange {A B X S : SSet.{u}} (p : B ⟶ X) {r : A ⟶ S}
    (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    fatOvercategory p ⟶ fatOvercategory r :=
  (fatOvercategoryHomEquiv r _).symm
    ⟨fatJoin.map (𝟙 _) i ≫ (fatOvercategoryHomEquiv p _ (𝟙 _)).val ≫ q, by
      rw [fatJoin.inr_map_assoc, ← Category.assoc (fatJoinInr _ _),
        (fatOvercategoryHomEquiv p _ (𝟙 _)).property, h]⟩

/-- On every probe, the change map restricts in the diagram factor and postcomposes. -/
theorem fatOvercategoryHomEquiv_change {A B X S Y : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r)
    (x : Y ⟶ fatOvercategory p) :
    (fatOvercategoryHomEquiv r Y (x ≫ fatOvercategoryChange p i q h)).val =
      fatJoin.map (𝟙 Y) i ≫ (fatOvercategoryHomEquiv p Y x).val ≫ q := by
  have hx := fatOvercategoryHomEquiv_naturality p x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [fatOvercategoryHomEquiv_naturality, fatOvercategoryChange, Equiv.apply_symm_apply, hx]
  simp only [Category.assoc, ← fatJoin.map_comp_assoc, Category.id_comp, Category.comp_id]

/-- Restricting the diagram and changing the ambient simplicial set commutes with projection. -/
theorem fatOvercategoryChange_projection {K L X Y : SSet.{u}}
    (p : L ⟶ X) {r : K ⟶ Y} (k : K ⟶ L) (q : X ⟶ Y) (h : k ≫ p ≫ q = r) :
    fatOvercategoryChange p k q h ≫ fatOvercategoryProjection r =
      fatOvercategoryProjection p ≫ q := by
  rw [fatOvercategoryProjection_homEquiv]
  have hc := fatOvercategoryHomEquiv_change p k q h (𝟙 (fatOvercategory p))
  rw [Category.id_comp] at hc
  rw [hc, fatJoin.inl_map_assoc, Category.id_comp]
  rfl

/-- The pullback `X^{/p₀} ×_{S^{/r₀}} S^{/r}` (dual of HTT Proposition 4.2.1.6). -/
abbrev relativeFatOvercategory {A B X S : SSet.{u}} (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    SSet.{u} :=
  pullback
    (fatOvercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
    (fatOvercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))

/-- The map `X^{/p} ⟶ X^{/p₀} ×_{S^{/r₀}} S^{/r}` (dual of HTT Proposition 4.2.1.6): restriction
along `i` and composition with `q`. -/
def fatOvercategoryRelativeComparison {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    fatOvercategory p ⟶ relativeFatOvercategory i p q := by
  refine pullback.lift
    (fatOvercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp))
    (fatOvercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp)) ?_
  apply (fatOvercategoryHomEquiv (i ≫ p ≫ q) _).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_change, fatOvercategoryHomEquiv_change,
    ← Category.id_comp (fatOvercategoryChange (r := i ≫ p) p i (𝟙 X) _),
    ← Category.id_comp (fatOvercategoryChange (r := p ≫ q) p (𝟙 B) q _),
    fatOvercategoryHomEquiv_change, fatOvercategoryHomEquiv_change]
  simp only [Category.assoc, Category.comp_id, ← fatJoin.map_comp_assoc, Category.id_comp]

/-- The first leg of the relative fat overcategory comparison restricts along `i`. -/
@[reassoc (attr := simp)]
theorem fatOvercategoryRelativeComparison_fst {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    fatOvercategoryRelativeComparison i p q ≫
        pullback.fst
          (fatOvercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
          (fatOvercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)) =
      fatOvercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp) :=
  pullback.lift_fst _ _ _

/-- The second leg of the relative fat overcategory comparison postcomposes with `q`. -/
@[reassoc (attr := simp)]
theorem fatOvercategoryRelativeComparison_snd {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    fatOvercategoryRelativeComparison i p q ≫
        pullback.snd
          (fatOvercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
          (fatOvercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)) =
      fatOvercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp) :=
  pullback.lift_snd _ _ _

end Maps

section Duality

/-- Double-opposite isomorphism written uniformly with `SSet.opFunctor`. -/
private def opOpIso (X : SSet.{u}) :
    SSet.opFunctor.obj (SSet.opFunctor.obj X) ≅ X :=
  SSet.opEquivalence.{u}.counitIso.app X

private theorem opOpIso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (SSet.opFunctor.map f) ≫ (opOpIso Y).hom = (opOpIso X).hom ≫ f :=
  SSet.opEquivalence.{u}.counitIso.hom.naturality f

private theorem opOpIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ (opOpIso Y).inv = (opOpIso X).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) :=
  (SSet.opEquivalence.{u}.counitIso.inv.naturality f).symm

private theorem opFunctor_map_opOpIso_inv (X : SSet.{u}) :
    SSet.opFunctor.map (opOpIso X).inv = (opOpIso (SSet.opFunctor.obj X)).inv := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl

private theorem opFunctor_map_opOpIso_hom (X : SSet.{u}) :
    SSet.opFunctor.map (opOpIso X).hom = (opOpIso (SSet.opFunctor.obj X)).hom := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl

private theorem opFunctor_map_injective {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : SSet.opFunctor.map f = SSet.opFunctor.map g) : f = g :=
  SSet.opEquivalence.functor.map_injective h

/-- Book-typed wrapper for `simplicialJoinOpIso` using `SSet.opFunctor` and Book `simplicialJoin`. -/
private def bookSimplicialJoinOpIso (X Y : SSet.{u}) :
    SSet.opFunctor.obj (simplicialJoin X Y) ≅
      simplicialJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  simplicialJoinOpIso X Y

private theorem bookSimplicialJoinOpIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl X Y) ≫ (bookSimplicialJoinOpIso X Y).hom =
      simplicialJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  simplicialJoinOpIso_inl X Y

private theorem bookSimplicialJoinOpIso_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr X Y) ≫ (bookSimplicialJoinOpIso X Y).hom =
      simplicialJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  simplicialJoinOpIso_inr X Y

@[reassoc]
private theorem bookSimplicialJoinOpIso_inv_inl (X Y : SSet.{u}) :
    simplicialJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫
        (bookSimplicialJoinOpIso X Y).inv =
      SSet.opFunctor.map (simplicialJoinInr X Y) := by
  rw [Iso.comp_inv_eq, bookSimplicialJoinOpIso_inr]

@[reassoc]
private theorem bookSimplicialJoinOpIso_inv_inr (X Y : SSet.{u}) :
    simplicialJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫
        (bookSimplicialJoinOpIso X Y).inv =
      SSet.opFunctor.map (simplicialJoinInl X Y) := by
  rw [Iso.comp_inv_eq, bookSimplicialJoinOpIso_inl]

private theorem bookSimplicialJoinOpIso_inv_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) ≫
        (bookSimplicialJoinOpIso X' Y').inv =
      (bookSimplicialJoinOpIso X Y).inv ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (simplicialJoinOpIso_naturality f g).symm

private def bookColor (X Y : SSet.{u}) : simplicialJoin X Y ⟶ Δ[1] :=
  LeanFormalizations.Quasicategories.color X Y

private def opTensorIso (X Y : SSet.{u}) :
    SSet.opFunctor.obj (X ⊗ Y) ≅ SSet.opFunctor.obj X ⊗ SSet.opFunctor.obj Y where
  hom := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private def opFlipCylinderIso (X Y : SSet.{u}) :
    SSet.opFunctor.obj ((X ⊗ Y) ⊗ (Δ[1] : SSet.{u})) ≅
      (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ⊗ (Δ[1] : SSet.{u}) :=
  opTensorIso (X ⊗ Y) Δ[1] ≪≫
    ((opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)) ⊗ᵢ
      SSet.stdSimplex.opIso.{u} ⦋1⦌)

private theorem opFlipCylinderIso_hom_ι₀ (X Y : SSet.{u}) :
    SSet.opFunctor.map (SSet.ι₀ (X := X ⊗ Y)) ≫ (opFlipCylinderIso X Y).hom =
      (opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)).hom ≫
        SSet.ι₁ (X := SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext j; rfl

private theorem opFlipCylinderIso_hom_ι₁ (X Y : SSet.{u}) :
    SSet.opFunctor.map (SSet.ι₁ (X := X ⊗ Y)) ≫ (opFlipCylinderIso X Y).hom =
      (opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)).hom ≫
        SSet.ι₀ (X := SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext j; rfl

private theorem rev_rev_simplex {m n : SimplexCategory} (t : m ⟶ n) :
    SimplexCategory.rev.map (SimplexCategory.rev.map t) = t := by
  apply SimplexCategory.Hom.ext
  ext j
  have h : (SimplexCategory.rev.map (SimplexCategory.rev.map t)).toOrderHom j =
      ((t.toOrderHom j.rev.rev).rev).rev := rfl
  rw [h, Fin.rev_rev, Fin.rev_rev]

private def fatJoinOpInv (X Y : SSet.{u}) :
    fatJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ⟶
      SSet.opFunctor.obj (fatJoin X Y) :=
  fatJoin.desc
    (SSet.opFunctor.map (fatJoinInr X Y))
    ((opFlipCylinderIso X Y).inv ≫ SSet.opFunctor.map (fatJoinCylinder X Y))
    (SSet.opFunctor.map (fatJoinInl X Y))
    (by
      have hSnd : (opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)).inv ≫
          SSet.opFunctor.map (snd X Y) = fst (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
      have h1' : (opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)).inv ≫
          SSet.opFunctor.map (SSet.ι₁ (X := X ⊗ Y)) =
          SSet.ι₀ (X := SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ≫
            (opFlipCylinderIso X Y).inv := by
        rw [Iso.eq_comp_inv, Category.assoc, opFlipCylinderIso_hom_ι₁, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← h1', Category.assoc, ← SSet.opFunctor.map_comp,
        ι₁_fatJoinCylinder, SSet.opFunctor.map_comp, ← Category.assoc, hSnd])
    (by
      have hFst : (opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)).inv ≫
          SSet.opFunctor.map (fst X Y) = snd (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
      have h0' : (opTensorIso X Y ≪≫ β_ (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y)).inv ≫
          SSet.opFunctor.map (SSet.ι₀ (X := X ⊗ Y)) =
          SSet.ι₁ (X := SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ≫
            (opFlipCylinderIso X Y).inv := by
        rw [Iso.eq_comp_inv, Category.assoc, opFlipCylinderIso_hom_ι₀, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← h0', Category.assoc, ← SSet.opFunctor.map_comp,
        ι₀_fatJoinCylinder, SSet.opFunctor.map_comp, ← Category.assoc, hFst])

private def fatJoinOpHom (X Y : SSet.{u}) :
    SSet.opFunctor.obj (fatJoin X Y) ⟶
      fatJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  SSet.opFunctor.map (fatJoin.map (opOpIso X).inv (opOpIso Y).inv) ≫
    SSet.opFunctor.map (fatJoinOpInv (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)) ≫
    (opOpIso (fatJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X))).hom

private theorem fatJoinOpInv_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map (SSet.opFunctor.map g) (SSet.opFunctor.map f) ≫ fatJoinOpInv X' Y' =
      fatJoinOpInv X Y ≫ SSet.opFunctor.map (fatJoin.map f g) := by
  dsimp only [fatJoinOpInv]
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, fatJoin.inl_desc_assoc,
      ← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp, fatJoin.inr_map]
  · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, fatJoin.cylinder_desc_assoc,
      Category.assoc, ← SSet.opFunctor.map_comp, fatJoin.cylinder_map, SSet.opFunctor.map_comp,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ SSet.opFunctor.map (fatJoinCylinder X' Y')) ?_
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
  · rw [fatJoin.inr_map_assoc, fatJoin.inr_desc, fatJoin.inr_desc_assoc,
      ← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp, fatJoin.inl_map]

private theorem opFlipCylinderIso_inv_inv (X Y : SSet.{u}) :
    (opFlipCylinderIso X Y).inv ≫
      SSet.opFunctor.map ((((opOpIso X).inv ⊗ₘ (opOpIso Y).inv) ▷ Δ[1]) ≫
        (opFlipCylinderIso (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)).inv) ≫
      (opOpIso ((SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ⊗ Δ[1])).hom =
      𝟙 ((SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ⊗ Δ[1]) := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext
  rintro ⟨⟨y, x⟩, t⟩
  apply Prod.ext
  · apply Prod.ext <;> rfl
  · apply ULift.ext
    exact rev_rev_simplex t.down

private theorem fatJoinOpInv_comp_hom (X Y : SSet.{u}) :
    fatJoinOpInv X Y ≫ fatJoinOpHom X Y =
      𝟙 (fatJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)) := by
  dsimp only [fatJoinOpHom]
  apply fatJoin.hom_ext
  · rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
      show fatJoinInl _ _ ≫ fatJoinOpInv X Y = SSet.opFunctor.map (fatJoinInr X Y) from
        fatJoin.inl_desc _ _ _ _ _,
      ← SSet.opFunctor.map_comp, fatJoin.inr_map, ← SSet.opFunctor.map_comp_assoc,
      Category.assoc,
      show fatJoinInr _ _ ≫ fatJoinOpInv (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) =
        SSet.opFunctor.map (fatJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)) from
        fatJoin.inr_desc _ _ _ _ _,
      SSet.opFunctor.map_comp_assoc, opOpIso_hom_naturality,
      opFunctor_map_opOpIso_inv, Iso.inv_hom_id_assoc]
  · rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
      show fatJoinCylinder _ _ ≫ fatJoinOpInv X Y =
        (opFlipCylinderIso X Y).inv ≫ SSet.opFunctor.map (fatJoinCylinder X Y) from
        fatJoin.cylinder_desc _ _ _ _ _,
      Category.assoc ((opFlipCylinderIso X Y).inv), ← SSet.opFunctor.map_comp,
      fatJoin.cylinder_map, Category.assoc ((opFlipCylinderIso X Y).inv),
      ← SSet.opFunctor.map_comp_assoc, Category.assoc,
      show fatJoinCylinder _ _ ≫ fatJoinOpInv (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) =
        (opFlipCylinderIso (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)).inv ≫
          SSet.opFunctor.map (fatJoinCylinder (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)) from
        fatJoin.cylinder_desc _ _ _ _ _,
      ← Category.assoc (((opOpIso X).inv ⊗ₘ (opOpIso Y).inv) ▷ Δ[1]),
      SSet.opFunctor.map_comp_assoc, opOpIso_hom_naturality]
    have h := reassoc_of% (opFlipCylinderIso_inv_inv X Y)
    simpa only [Category.assoc] using h (fatJoinCylinder (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X))
  · rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
      show fatJoinInr _ _ ≫ fatJoinOpInv X Y = SSet.opFunctor.map (fatJoinInl X Y) from
        fatJoin.inr_desc _ _ _ _ _,
      ← SSet.opFunctor.map_comp, fatJoin.inl_map, ← SSet.opFunctor.map_comp_assoc,
      Category.assoc,
      show fatJoinInl _ _ ≫ fatJoinOpInv (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) =
        SSet.opFunctor.map (fatJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)) from
        fatJoin.inl_desc _ _ _ _ _,
      SSet.opFunctor.map_comp_assoc, opOpIso_hom_naturality,
      opFunctor_map_opOpIso_inv, Iso.inv_hom_id_assoc]

private theorem fatJoinOpHom_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (fatJoinInl X Y) ≫ fatJoinOpHom X Y =
      fatJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
  rw [← show fatJoinInr _ _ ≫ fatJoinOpInv X Y = SSet.opFunctor.map (fatJoinInl X Y) from
      fatJoin.inr_desc _ _ _ _ _,
    Category.assoc, fatJoinOpInv_comp_hom, Category.comp_id]

private theorem fatJoinOpHom_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (fatJoinInr X Y) ≫ fatJoinOpHom X Y =
      fatJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
  rw [← show fatJoinInl _ _ ≫ fatJoinOpInv X Y = SSet.opFunctor.map (fatJoinInr X Y) from
      fatJoin.inl_desc _ _ _ _ _,
    Category.assoc, fatJoinOpInv_comp_hom, Category.comp_id]

private theorem fatJoinOpHom_cylinder (X Y : SSet.{u}) :
    SSet.opFunctor.map (fatJoinCylinder X Y) ≫ fatJoinOpHom X Y =
      (opFlipCylinderIso X Y).hom ≫
        fatJoinCylinder (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
  have h := congrArg ((opFlipCylinderIso X Y).hom ≫ ·)
    (show fatJoinCylinder _ _ ≫ fatJoinOpInv X Y =
      (opFlipCylinderIso X Y).inv ≫ SSet.opFunctor.map (fatJoinCylinder X Y) from
      fatJoin.cylinder_desc _ _ _ _ _)
  rw [Iso.hom_inv_id_assoc] at h
  rw [← h, Category.assoc, Category.assoc, fatJoinOpInv_comp_hom, Category.comp_id]

private theorem fatJoinOpHom_comp_inv (X Y : SSet.{u}) :
    fatJoinOpHom X Y ≫ fatJoinOpInv X Y = 𝟙 (SSet.opFunctor.obj (fatJoin X Y)) := by
  apply opFunctor_map_injective
  rw [SSet.opFunctor.map_id]
  apply (cancel_epi (opOpIso (fatJoin X Y)).inv).1
  rw [Category.comp_id]
  apply fatJoin.hom_ext
  · rw [← Category.assoc, opOpIso_inv_naturality, Category.assoc, ← SSet.opFunctor.map_comp,
      ← Category.assoc, fatJoinOpHom_inl,
      show fatJoinInr _ _ ≫ fatJoinOpInv X Y = SSet.opFunctor.map (fatJoinInl X Y) from
        fatJoin.inr_desc _ _ _ _ _,
      ← opOpIso_inv_naturality]
  · rw [← Category.assoc, opOpIso_inv_naturality, Category.assoc, ← SSet.opFunctor.map_comp,
      ← Category.assoc, fatJoinOpHom_cylinder, Category.assoc,
      show fatJoinCylinder _ _ ≫ fatJoinOpInv X Y =
        (opFlipCylinderIso X Y).inv ≫ SSet.opFunctor.map (fatJoinCylinder X Y) from
        fatJoin.cylinder_desc _ _ _ _ _,
      Iso.hom_inv_id_assoc, ← opOpIso_inv_naturality]
  · rw [← Category.assoc, opOpIso_inv_naturality, Category.assoc, ← SSet.opFunctor.map_comp,
      ← Category.assoc, fatJoinOpHom_inr,
      show fatJoinInl _ _ ≫ fatJoinOpInv X Y = SSet.opFunctor.map (fatJoinInr X Y) from
        fatJoin.inl_desc _ _ _ _ _,
      ← opOpIso_inv_naturality]

/-- Passing to simplicial opposites reverses the factors of the fat join:
`(X ⋄ Y)ᵒᵖ ≅ Yᵒᵖ ⋄ Xᵒᵖ`. -/
def fatJoinOpIso (X Y : SSet.{u}) :
    SSet.opFunctor.obj (fatJoin X Y) ≅
      fatJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) where
  hom := fatJoinOpHom X Y
  inv := fatJoinOpInv X Y
  hom_inv_id := fatJoinOpHom_comp_inv X Y
  inv_hom_id := fatJoinOpInv_comp_hom X Y

theorem fatJoinOpIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (fatJoinInl X Y) ≫ (fatJoinOpIso X Y).hom =
      fatJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  fatJoinOpHom_inl X Y

theorem fatJoinOpIso_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (fatJoinInr X Y) ≫ (fatJoinOpIso X Y).hom =
      fatJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
  fatJoinOpHom_inr X Y

theorem fatJoinOpIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.opFunctor.map (fatJoin.map f g) ≫ (fatJoinOpIso X' Y').hom =
      (fatJoinOpIso X Y).hom ≫ fatJoin.map (SSet.opFunctor.map g) (SSet.opFunctor.map f) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact (fatJoinOpInv_naturality f g).symm

@[reassoc]
private theorem fatJoinOpIso_inv_inl (X Y : SSet.{u}) :
    fatJoinInl (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫ (fatJoinOpIso X Y).inv =
      SSet.opFunctor.map (fatJoinInr X Y) :=
  fatJoin.inl_desc _ _ _ _ _

@[reassoc]
private theorem fatJoinOpIso_inv_inr (X Y : SSet.{u}) :
    fatJoinInr (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫ (fatJoinOpIso X Y).inv =
      SSet.opFunctor.map (fatJoinInl X Y) :=
  fatJoin.inr_desc _ _ _ _ _

@[reassoc]
private theorem fatJoinOpIso_inv_cylinder (X Y : SSet.{u}) :
    fatJoinCylinder (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) ≫ (fatJoinOpIso X Y).inv =
      (opFlipCylinderIso X Y).inv ≫ SSet.opFunctor.map (fatJoinCylinder X Y) :=
  fatJoin.cylinder_desc _ _ _ _ _

/-- The color map `X ⋆ Y ⟶ Δ[1]` reverses orientation under `simplicialJoinOpIso`. -/
private theorem color_simplicialJoinOpIso (X Y : SSet.{u}) :
    (bookSimplicialJoinOpIso X Y).inv ≫
        SSet.opFunctor.map (bookColor X Y) ≫
        (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom =
      bookColor (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
  let std00 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom
  have hStdInl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ std00 = stdSimplex.δ (1 : Fin 2) := by
    refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  have hStdInr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ std00 = stdSimplex.δ (0 : Fin 2) := by
    refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  have h1 : (bookSimplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv ≫
      SSet.opFunctor.map std00 ≫
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom =
      simplicialJoinBifunctor.map
        ((SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ×ₘ (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom) ≫
      std00 := by
    let p0 : SSet.opFunctor.obj (Δ[0] : SSet.{u}) ≅ Δ[0] := SSet.stdSimplex.opIso.{u} ⦋0⦌
    let e : simplicialJoin (SSet.opFunctor.obj (Δ[0] : SSet.{u}))
          (SSet.opFunctor.obj (Δ[0] : SSet.{u})) ≅
        simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
      simplicialJoinBifunctor.mapIso (p0.prod p0)
    apply (cancel_epi e.inv).1
    apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
    · change simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e.inv ≫ _ =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e.inv ≫ _
      have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e.inv =
          p0.inv ≫ simplicialJoinInl (SSet.opFunctor.obj Δ[0]) (SSet.opFunctor.obj Δ[0]) :=
        simplicialJoinInl_naturality p0.inv p0.inv
      have hCancel : e.inv ≫ simplicialJoinBifunctor.map (p0.hom ×ₘ p0.hom) = 𝟙 _ := e.inv_hom_id
      rw [← Category.assoc (simplicialJoinInl _ _), hinl, Category.assoc p0.inv,
        bookSimplicialJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp_assoc, hStdInr,
        ← Category.assoc e.inv, hCancel, Category.id_comp, hStdInl]
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      rfl
    · change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e.inv ≫ _ =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e.inv ≫ _
      have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e.inv =
          p0.inv ≫ simplicialJoinInr (SSet.opFunctor.obj Δ[0]) (SSet.opFunctor.obj Δ[0]) :=
        simplicialJoinInr_naturality p0.inv p0.inv
      have hCancel : e.inv ≫ simplicialJoinBifunctor.map (p0.hom ×ₘ p0.hom) = 𝟙 _ := e.inv_hom_id
      rw [← Category.assoc (simplicialJoinInr _ _), hinr, Category.assoc p0.inv,
        bookSimplicialJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp_assoc, hStdInl,
        ← Category.assoc e.inv, hCancel, Category.id_comp, hStdInr]
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      rfl
  have hColorDef (A B : SSet.{u}) :
      bookColor A B =
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from A ×ₘ stdSimplex.isTerminalObj₀.from B) ≫
        std00 := by
    dsimp only [bookColor, LeanFormalizations.Quasicategories.color, std00]
    refine congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom) ?_
    refine congrArg simplicialJoinBifunctor.map ?_
    apply Prod.ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hColorDef X Y, hColorDef (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X),
    SSet.opFunctor.map_comp, Category.assoc, ← Category.assoc (bookSimplicialJoinOpIso X Y).inv,
    ← bookSimplicialJoinOpIso_inv_naturality, Category.assoc, h1, ← Functor.map_comp_assoc]
  refine congrArg (· ≫ std00) ?_
  refine congrArg simplicialJoinBifunctor.map ?_
  apply Prod.ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The opposite of the fat join comparison `X ⋄ Y ⟶ X ⋆ Y` agrees with the fat join comparison
`Yᵒᵖ ⋄ Xᵒᵖ ⟶ Yᵒᵖ ⋆ Xᵒᵖ` under `fatJoinOpIso` and `simplicialJoinOpIso`. -/
theorem fatJoinOpIso_comparison (X Y : SSet.{u}) :
    (fatJoinOpIso X Y).inv ≫ SSet.opFunctor.map (fatJoinComparison X Y) ≫
        (simplicialJoinOpIso X Y).hom =
      fatJoinComparison (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) := by
  change (fatJoinOpIso X Y).inv ≫ SSet.opFunctor.map (fatJoinComparison X Y) ≫
      (bookSimplicialJoinOpIso X Y).hom =
    fatJoinComparison (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)
  have hCompColor (A B : SSet.{u}) :
      fatJoinComparison A B ≫ bookColor A B = fatJoinProjection A B := by
    have hColorDef :
        bookColor A B =
          simplicialJoinBifunctor.map
            (stdSimplex.isTerminalObj₀.from A ×ₘ stdSimplex.isTerminalObj₀.from B) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom := by
      dsimp only [bookColor, LeanFormalizations.Quasicategories.color]
      refine congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom) ?_
      refine congrArg simplicialJoinBifunctor.map ?_
      apply Prod.ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hColorDef]
    exact fatJoinComparison_comp_projection A B
  apply fatJoin.hom_ext
  · rw [fatJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp_assoc, fatJoinInr_comparison,
      bookSimplicialJoinOpIso_inr, fatJoinInl_comparison]
  · let lhs : (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ⊗ (Δ[1] : SSet.{u}) ⟶
        simplicialJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
      fatJoinCylinder _ _ ≫ (fatJoinOpIso X Y).inv ≫
        SSet.opFunctor.map (fatJoinComparison X Y) ≫ (bookSimplicialJoinOpIso X Y).hom
    let rhs : (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) ⊗ (Δ[1] : SSet.{u}) ⟶
        simplicialJoin (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) :=
      fatJoinCylinder _ _ ≫ fatJoinComparison (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X)
    change lhs = rhs
    have hRhsColor : rhs ≫ bookColor (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) =
        snd (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) Δ[1] := by
      dsimp only [rhs]
      rw [Category.assoc, hCompColor, fatJoinCylinder_projection]
    have hLhsColor : lhs ≫ bookColor (SSet.opFunctor.obj Y) (SSet.opFunctor.obj X) =
        snd (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) Δ[1] := by
      dsimp only [lhs]
      rw [fatJoinOpIso_inv_cylinder_assoc,
        Category.assoc, Category.assoc, Category.assoc, ← color_simplicialJoinOpIso X Y,
        Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp_assoc, ← SSet.opFunctor.map_comp_assoc,
        Category.assoc (fatJoinCylinder X Y), hCompColor, fatJoinCylinder_projection]
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨y, x⟩, t⟩
      apply ULift.ext
      exact rev_rev_simplex t.down
    refine LeanFormalizations.Quasicategories.color_ext lhs rhs (hLhsColor.trans hRhsColor.symm)
      fun k a i ha ↦ ?_
    change a ≫ rhs ≫ bookColor _ _ = _ at ha
    rw [hRhsColor] at ha
    change a ≫ lhs = a ≫ rhs
    fin_cases i
    · have ha0 : a = (a ≫ fst (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) Δ[1]) ≫
          SSet.ι₀ (X := SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
        · rw [Category.assoc, SSet.ι₀_snd]
          exact ha.trans (by
            apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro u
            apply ULift.ext; apply SimplexCategory.Hom.ext; ext j; rfl)
      rw [ha0, Category.assoc (a ≫ fst _ _), Category.assoc (a ≫ fst _ _)]
      congr 1
      dsimp only [lhs, rhs]
      rw [← Category.assoc, ι₀_fatJoinCylinder, Category.assoc,
        fatJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp_assoc, fatJoinInr_comparison,
        bookSimplicialJoinOpIso_inr, ← Category.assoc, ι₀_fatJoinCylinder, Category.assoc,
        fatJoinInl_comparison]
    · have ha1 : a = (a ≫ fst (SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) Δ[1]) ≫
          SSet.ι₁ (X := SSet.opFunctor.obj Y ⊗ SSet.opFunctor.obj X) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
        · rw [Category.assoc, SSet.ι₁_snd]
          exact ha.trans (by
            apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro u
            apply ULift.ext; apply SimplexCategory.Hom.ext; ext j; rfl)
      rw [ha1, Category.assoc (a ≫ fst _ _), Category.assoc (a ≫ fst _ _)]
      congr 1
      dsimp only [lhs, rhs]
      rw [← Category.assoc, ι₁_fatJoinCylinder, Category.assoc,
        fatJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp_assoc, fatJoinInl_comparison,
        bookSimplicialJoinOpIso_inl, ← Category.assoc, ι₁_fatJoinCylinder, Category.assoc,
        fatJoinInr_comparison]
  · rw [fatJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp_assoc, fatJoinInl_comparison,
      bookSimplicialJoinOpIso_inl, fatJoinInr_comparison]

/-- Helper identity for double opposite of `fatJoin`: precomposing with `(opOpIso).inv` cancels
`fatJoinOpIso.inv` twice. -/
@[reassoc]
private theorem fatJoinOpIso_inv_inv (A B : SSet.{u}) :
    fatJoin.map (opOpIso A).inv (opOpIso B).inv ≫
      (fatJoinOpIso (SSet.opFunctor.obj B) (SSet.opFunctor.obj A)).inv ≫
      SSet.opFunctor.map (fatJoinOpIso A B).inv ≫
      (opOpIso (fatJoin A B)).hom = 𝟙 (fatJoin A B) := by
  apply fatJoin.hom_ext
  · rw [Category.comp_id, fatJoin.inl_map_assoc, fatJoinOpIso_inv_inl_assoc,
      ← SSet.opFunctor.map_comp_assoc, fatJoinOpIso_inv_inr,
      opOpIso_hom_naturality, Iso.inv_hom_id_assoc]
  · rw [Category.comp_id, fatJoin.cylinder_map_assoc, fatJoinOpIso_inv_cylinder_assoc,
      ← SSet.opFunctor.map_comp_assoc, fatJoinOpIso_inv_cylinder,
      SSet.opFunctor.map_comp_assoc, opOpIso_hom_naturality]
    have hCyl : (((opOpIso A).inv ⊗ₘ (opOpIso B).inv) ▷ Δ[1]) ≫
        (opFlipCylinderIso (SSet.opFunctor.obj B) (SSet.opFunctor.obj A)).inv ≫
        SSet.opFunctor.map (opFlipCylinderIso A B).inv ≫
        (opOpIso ((A ⊗ B) ⊗ Δ[1])).hom = 𝟙 _ := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext
      rintro ⟨⟨a, b⟩, t⟩
      apply Prod.ext
      · apply Prod.ext <;> rfl
      · apply ULift.ext
        exact rev_rev_simplex t.down
    have hCyl_assoc := reassoc_of% hCyl
    simpa only [Category.assoc] using hCyl_assoc (fatJoinCylinder A B)
  · rw [Category.comp_id, fatJoin.inr_map_assoc, fatJoinOpIso_inv_inr_assoc,
      ← SSet.opFunctor.map_comp_assoc, fatJoinOpIso_inv_inl,
      opOpIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Passing to simplicial opposites identifies the fat overcategory `X^{/p}` with the fat
undercategory `(Xᵒᵖ)^{pᵒᵖ/}`. -/
def fatOvercategoryOpIso {K X : SSet.{u}} (p : K ⟶ X) :
    SSet.opFunctor.obj (fatOvercategory p) ≅ fatUndercategory (SSet.opFunctor.map p) := by
  let φ : SSet.opFunctor.obj (fatOvercategory p) ⟶ fatUndercategory (SSet.opFunctor.map p) :=
    (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _).symm
      ⟨(fatJoinOpIso (fatOvercategory p) K).inv ≫
          SSet.opFunctor.map (fatOvercategoryHomEquiv p _ (𝟙 _)).val, by
        rw [fatJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp,
          (fatOvercategoryHomEquiv p _ (𝟙 _)).property]⟩
  let ψ' : SSet.opFunctor.obj (fatUndercategory (SSet.opFunctor.map p)) ⟶ fatOvercategory p :=
    (fatOvercategoryHomEquiv p _).symm
      ⟨fatJoin.map (𝟙 _) (opOpIso K).inv ≫
          (fatJoinOpIso (SSet.opFunctor.obj K) (fatUndercategory (SSet.opFunctor.map p))).inv ≫
          SSet.opFunctor.map (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _ (𝟙 _)).val ≫
          (opOpIso X).hom, by
        rw [fatJoin.inr_map_assoc, fatJoinOpIso_inv_inr_assoc,
          ← SSet.opFunctor.map_comp_assoc,
          (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _ (𝟙 _)).property,
          opOpIso_hom_naturality, Iso.inv_hom_id_assoc]⟩
  let ψ : fatUndercategory (SSet.opFunctor.map p) ⟶ SSet.opFunctor.obj (fatOvercategory p) :=
    (opOpIso (fatUndercategory (SSet.opFunctor.map p))).inv ≫ SSet.opFunctor.map ψ'
  refine
    { hom := φ
      inv := ψ
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply opFunctor_map_injective
    apply (cancel_epi (opOpIso (fatOvercategory p)).inv).1
    rw [SSet.opFunctor.map_id, Category.comp_id]
    dsimp only [ψ]
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, opFunctor_map_opOpIso_inv,
      ← opOpIso_inv_naturality, ← Category.assoc, ← Category.assoc]
    suffices hEq : (opOpIso (fatOvercategory p)).inv ≫ SSet.opFunctor.map φ ≫ ψ' =
        𝟙 (fatOvercategory p) by
      rw [Category.assoc ((opOpIso (fatOvercategory p)).inv), hEq, Category.id_comp]
    apply (fatOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, fatOvercategoryHomEquiv_naturality]
    dsimp only [ψ']
    rw [Equiv.apply_symm_apply, ← fatJoin.map_comp_assoc, Category.comp_id,
      ← fatJoin.map_comp_assoc, Category.id_comp, Category.comp_id]
    have hNat := fatJoinOpInv_naturality (𝟙 (SSet.opFunctor.obj K)) φ
    rw [SSet.opFunctor.map_id] at hNat
    rw [show fatJoin.map ((opOpIso (fatOvercategory p)).inv ≫ SSet.opFunctor.map φ) (opOpIso K).inv =
        fatJoin.map (opOpIso (fatOvercategory p)).inv (opOpIso K).inv ≫
          fatJoin.map (SSet.opFunctor.map φ) (𝟙 (SSet.opFunctor.obj (SSet.opFunctor.obj K))) from by
        rw [← fatJoin.map_comp, Category.comp_id],
      Category.assoc, ← Category.assoc (fatJoin.map (SSet.opFunctor.map φ) _),
      show fatJoin.map (SSet.opFunctor.map φ) (𝟙 _) ≫
          (fatJoinOpIso (SSet.opFunctor.obj K) (fatUndercategory (SSet.opFunctor.map p))).inv =
        (fatJoinOpIso (SSet.opFunctor.obj K) (SSet.opFunctor.obj (fatOvercategory p))).inv ≫
          SSet.opFunctor.map (fatJoin.map (𝟙 (SSet.opFunctor.obj K)) φ) from hNat,
      Category.assoc, ← SSet.opFunctor.map_comp_assoc,
      show fatJoin.map (𝟙 (SSet.opFunctor.obj K)) φ ≫
          (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _ (𝟙 _)).val =
        (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _ φ).val from by
          have := fatUndercategoryHomEquiv_naturality (SSet.opFunctor.map p) φ (𝟙 _)
          rw [Category.comp_id] at this; exact this.symm]
    dsimp only [φ]
    rw [Equiv.apply_symm_apply, SSet.opFunctor.map_comp_assoc, opOpIso_hom_naturality]
    simpa only [Category.assoc] using
      fatJoinOpIso_inv_inv_assoc (fatOvercategory p) K
        (fatOvercategoryHomEquiv p _ (𝟙 _)).val
  · apply (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_naturality]
    dsimp only [φ, ψ]
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hNat := fatJoinOpInv_naturality ψ' (𝟙 K)
    rw [SSet.opFunctor.map_id] at hNat
    rw [show fatJoin.map (𝟙 (SSet.opFunctor.obj K))
          ((opOpIso _).inv ≫ SSet.opFunctor.map ψ') =
        fatJoin.map (𝟙 (SSet.opFunctor.obj K)) (opOpIso _).inv ≫
          fatJoin.map (𝟙 (SSet.opFunctor.obj K)) (SSet.opFunctor.map ψ') from by
        rw [← fatJoin.map_comp, Category.id_comp],
      Category.assoc, ← Category.assoc (fatJoin.map (𝟙 (SSet.opFunctor.obj K)) (SSet.opFunctor.map ψ')),
      show fatJoin.map (𝟙 (SSet.opFunctor.obj K)) (SSet.opFunctor.map ψ') ≫
          (fatJoinOpIso (fatOvercategory p) K).inv =
        (fatJoinOpIso (SSet.opFunctor.obj (fatUndercategory (SSet.opFunctor.map p))) K).inv ≫
          SSet.opFunctor.map (fatJoin.map ψ' (𝟙 K)) from hNat,
      Category.assoc, ← SSet.opFunctor.map_comp,
      show fatJoin.map ψ' (𝟙 K) ≫ (fatOvercategoryHomEquiv p _ (𝟙 _)).val =
        (fatOvercategoryHomEquiv p _ ψ').val from by
          have := fatOvercategoryHomEquiv_naturality p ψ' (𝟙 _)
          rw [Category.comp_id] at this; exact this.symm]
    dsimp only [ψ']
    rw [Equiv.apply_symm_apply, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom, opOpIso_hom_naturality]
    have hNat2 : (fatJoinOpIso (SSet.opFunctor.obj (fatUndercategory (SSet.opFunctor.map p))) K).inv ≫
        SSet.opFunctor.map (fatJoin.map (𝟙 _) (opOpIso K).inv) =
        fatJoin.map (SSet.opFunctor.map (opOpIso K).inv) (𝟙 _) ≫
        (fatJoinOpIso (SSet.opFunctor.obj (fatUndercategory (SSet.opFunctor.map p)))
          (SSet.opFunctor.obj (SSet.opFunctor.obj K))).inv := by
      have h := fatJoinOpInv_naturality
        (𝟙 (SSet.opFunctor.obj (fatUndercategory (SSet.opFunctor.map p)))) (opOpIso K).inv
      rw [SSet.opFunctor.map_id] at h
      exact h.symm
    have hNat2_assoc := reassoc_of% hNat2
    simp only [hNat2_assoc, ← fatJoin.map_comp_assoc, Category.id_comp,
      Category.comp_id, opFunctor_map_opOpIso_inv, fatJoinOpIso_inv_inv_assoc]

/-- The opposite isomorphism `fatOvercategoryOpIso` intertwines the projections to `X`. -/
theorem fatOvercategoryOpIso_projection {K X : SSet.{u}} (p : K ⟶ X) :
    (fatOvercategoryOpIso p).hom ≫ fatUndercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (fatOvercategoryProjection p) := by
  rw [fatUndercategoryProjection_homEquiv]
  dsimp only [fatOvercategoryOpIso]
  rw [Equiv.apply_symm_apply, fatJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp]
  rfl

/-- Passing to simplicial opposites identifies `simplicialOvercategory p` with
`simplicialUndercategory (op p)`. -/
def simplicialOvercategoryOpIso {K X : SSet.{u}} (p : K ⟶ X) :
    SSet.opFunctor.obj (simplicialOvercategory p) ≅
      simplicialUndercategory (SSet.opFunctor.map p) := by
  let φ : SSet.opFunctor.obj (simplicialOvercategory p) ⟶
      simplicialUndercategory (SSet.opFunctor.map p) :=
    (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) _).symm
      ⟨(bookSimplicialJoinOpIso (simplicialOvercategory p) K).inv ≫
          SSet.opFunctor.map (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val, by
        rw [bookSimplicialJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp,
          (simplicialOvercategoryHomEquiv p _ (𝟙 _)).property]⟩
  let ψ' : SSet.opFunctor.obj (simplicialUndercategory (SSet.opFunctor.map p)) ⟶
      simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p _).symm
      ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ (opOpIso K).inv) ≫
          (bookSimplicialJoinOpIso (SSet.opFunctor.obj K)
            (simplicialUndercategory (SSet.opFunctor.map p))).inv ≫
          SSet.opFunctor.map
            (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) _ (𝟙 _)).val ≫
          (opOpIso X).hom, by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
          bookSimplicialJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp_assoc,
          (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) _ (𝟙 _)).property,
          opOpIso_hom_naturality, Iso.inv_hom_id_assoc]⟩
  let ψ : simplicialUndercategory (SSet.opFunctor.map p) ⟶
      SSet.opFunctor.obj (simplicialOvercategory p) :=
    (opOpIso _).inv ≫ SSet.opFunctor.map ψ'
  have hJoinId (A B : SSet.{u}) :
      simplicialJoinBifunctor.map ((opOpIso A).inv ×ₘ (opOpIso B).inv) ≫
        (bookSimplicialJoinOpIso (SSet.opFunctor.obj B) (SSet.opFunctor.obj A)).inv ≫
        SSet.opFunctor.map (bookSimplicialJoinOpIso A B).inv ≫
        (opOpIso (simplicialJoin A B)).hom = 𝟙 (simplicialJoin A B) := by
    apply LeanFormalizations.Quasicategories.simplicialJoin_endomorphism_eq_id
    · change simplicialJoinInl A B ≫ _ = simplicialJoinInl A B
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        bookSimplicialJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp_assoc,
        bookSimplicialJoinOpIso_inv_inr, opOpIso_hom_naturality, Iso.inv_hom_id_assoc]
    · change simplicialJoinInr A B ≫ _ = simplicialJoinInr A B
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        bookSimplicialJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp_assoc,
        bookSimplicialJoinOpIso_inv_inl, opOpIso_hom_naturality, Iso.inv_hom_id_assoc]
  refine
    { hom := φ
      inv := ψ
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply opFunctor_map_injective
    apply (cancel_epi (opOpIso (simplicialOvercategory p)).inv).1
    rw [SSet.opFunctor.map_id, Category.comp_id]
    dsimp only [ψ]
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, opFunctor_map_opOpIso_inv,
      ← opOpIso_inv_naturality, ← Category.assoc, ← Category.assoc]
    suffices hEq : (opOpIso (simplicialOvercategory p)).inv ≫ SSet.opFunctor.map φ ≫ ψ' =
        𝟙 (simplicialOvercategory p) by
      rw [Category.assoc ((opOpIso (simplicialOvercategory p)).inv), hEq, Category.id_comp]
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality]
    dsimp only [ψ']
    rw [Equiv.apply_symm_apply, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    have hMapSplit :
        simplicialJoinBifunctor.map
            ((((opOpIso (simplicialOvercategory p)).inv ×ₘ 𝟙 K) ≫
              (SSet.opFunctor.map φ ×ₘ 𝟙 K)) ≫ (𝟙 _ ×ₘ (opOpIso K).inv)) =
          simplicialJoinBifunctor.map ((opOpIso (simplicialOvercategory p)).inv ×ₘ (opOpIso K).inv) ≫
            simplicialJoinBifunctor.map (SSet.opFunctor.map φ ×ₘ 𝟙 _) := by
      rw [← Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      apply Prod.ext <;> simp
    have hNat := bookSimplicialJoinOpIso_inv_naturality (𝟙 (SSet.opFunctor.obj K)) φ
    rw [SSet.opFunctor.map_id] at hNat
    rw [hMapSplit, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (SSet.opFunctor.map φ ×ₘ _)),
      hNat, Category.assoc, ← SSet.opFunctor.map_comp_assoc,
      show simplicialJoinBifunctor.map (𝟙 (SSet.opFunctor.obj K) ×ₘ φ) ≫
          (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) _ (𝟙 _)).val =
        (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) _ φ).val from by
          have := simplicialUndercategoryHomEquiv_naturality (SSet.opFunctor.map p) φ (𝟙 _)
          rw [Category.comp_id] at this; exact this.symm]
    dsimp only [φ]
    rw [Equiv.apply_symm_apply, SSet.opFunctor.map_comp_assoc, opOpIso_hom_naturality]
    have hJoinId_assoc := reassoc_of% (hJoinId (simplicialOvercategory p) K)
    simpa only [Category.assoc] using hJoinId_assoc (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val
  · apply (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [φ, ψ]
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hNat := bookSimplicialJoinOpIso_inv_naturality ψ' (𝟙 K)
    rw [SSet.opFunctor.map_id] at hNat
    rw [show simplicialJoinBifunctor.map
          (𝟙 (SSet.opFunctor.obj K) ×ₘ ((opOpIso _).inv ≫ SSet.opFunctor.map ψ')) =
        simplicialJoinBifunctor.map (𝟙 (SSet.opFunctor.obj K) ×ₘ (opOpIso _).inv) ≫
          simplicialJoinBifunctor.map (𝟙 (SSet.opFunctor.obj K) ×ₘ SSet.opFunctor.map ψ') from by
        rw [← Functor.map_comp]
        refine congrArg simplicialJoinBifunctor.map ?_
        apply Prod.ext <;> simp,
      Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.opFunctor.map ψ')),
      hNat, Category.assoc, ← SSet.opFunctor.map_comp,
      show simplicialJoinBifunctor.map (ψ' ×ₘ 𝟙 K) ≫
          (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val =
        (simplicialOvercategoryHomEquiv p _ ψ').val from by
          have := simplicialOvercategoryHomEquiv_naturality p ψ' (𝟙 _)
          rw [Category.comp_id] at this; exact this.symm]
    dsimp only [ψ']
    rw [Equiv.apply_symm_apply, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom, opOpIso_hom_naturality]
    have hNat2 := bookSimplicialJoinOpIso_inv_naturality
      (𝟙 (SSet.opFunctor.obj (simplicialUndercategory (SSet.opFunctor.map p)))) (opOpIso K).inv
    rw [SSet.opFunctor.map_id] at hNat2
    have hNat2_assoc := reassoc_of% hNat2.symm
    have hJoinId_assoc := reassoc_of% (hJoinId (SSet.opFunctor.obj K) (simplicialUndercategory (SSet.opFunctor.map p)))
    have hProd : (𝟙 (SSet.opFunctor.obj K) ×ₘ (opOpIso (simplicialUndercategory (SSet.opFunctor.map p))).inv) ≫
        (SSet.opFunctor.map (opOpIso K).inv ×ₘ 𝟙 _) =
      (opOpIso (SSet.opFunctor.obj K)).inv ×ₘ (opOpIso (simplicialUndercategory (SSet.opFunctor.map p))).inv := by
      apply Prod.ext <;> simp [opFunctor_map_opOpIso_inv]
    simp only [hNat2_assoc, ← simplicialJoinBifunctor.map_comp_assoc, hProd, hJoinId_assoc]

/-- The opposite isomorphisms intertwine `fatOvercategoryComparison p` with
`fatUndercategoryComparison (op p)`. -/
theorem fatOvercategoryOpIso_comparison {K X : SSet.{u}} (p : K ⟶ X) :
    SSet.opFunctor.map (fatOvercategoryComparison p) ≫ (fatOvercategoryOpIso p).hom =
      (simplicialOvercategoryOpIso p).hom ≫ fatUndercategoryComparison (SSet.opFunctor.map p) := by
  apply (fatUndercategoryHomEquiv (SSet.opFunctor.map p) _).injective
  apply Subtype.ext
  rw [fatUndercategoryHomEquiv_naturality, fatUndercategoryHomEquiv_comparison]
  dsimp only [fatOvercategoryOpIso, simplicialOvercategoryOpIso]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hNat := fatJoinOpInv_naturality (fatOvercategoryComparison p) (𝟙 K)
  rw [SSet.opFunctor.map_id] at hNat
  have hComp : (fatJoinOpIso (simplicialOvercategory p) K).inv ≫
      SSet.opFunctor.map (fatJoinComparison (simplicialOvercategory p) K) ≫
      (bookSimplicialJoinOpIso (simplicialOvercategory p) K).hom =
      fatJoinComparison (SSet.opFunctor.obj K) (SSet.opFunctor.obj (simplicialOvercategory p)) :=
    fatJoinOpIso_comparison (simplicialOvercategory p) K
  rw [← Category.assoc,
    show fatJoin.map (𝟙 (SSet.opFunctor.obj K)) (SSet.opFunctor.map (fatOvercategoryComparison p)) ≫
        (fatJoinOpIso (fatOvercategory p) K).inv =
      (fatJoinOpIso (simplicialOvercategory p) K).inv ≫
        SSet.opFunctor.map (fatJoin.map (fatOvercategoryComparison p) (𝟙 K)) from hNat,
    Category.assoc, ← SSet.opFunctor.map_comp,
    show fatJoin.map (fatOvercategoryComparison p) (𝟙 K) ≫
        (fatOvercategoryHomEquiv p _ (𝟙 _)).val =
      (fatOvercategoryHomEquiv p _ (fatOvercategoryComparison p)).val from by
        have := fatOvercategoryHomEquiv_naturality p (fatOvercategoryComparison p) (𝟙 _)
        rw [Category.comp_id] at this; exact this.symm,
    show (fatOvercategoryHomEquiv p _ (fatOvercategoryComparison p)).val =
      fatJoinComparison (simplicialOvercategory p) K ≫
        (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val from by
          have := fatOvercategoryHomEquiv_comparison p (𝟙 _)
          rw [Category.id_comp] at this; exact this,
    SSet.opFunctor.map_comp, ← Category.assoc, ← hComp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Dual of HTT Proposition 4.2.1.6 (projection case): for any diagram `p : K ⟶ C` in a
quasicategory `C`, the projection `C^{/p} ⟶ C` is a right fibration. -/
theorem isRightFibration_fatOvercategoryProjection {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    IsRightFibration (fatOvercategoryProjection p) := by
  have : (SSet.opFunctor.obj C).Quasicategory := quasicategory_op
  have hLeft : IsLeftFibration (fatUndercategoryProjection (SSet.opFunctor.map p)) :=
    isLeftFibration_fatUndercategoryProjection (SSet.opFunctor.map p)
  rw [isRightFibration_iff_op_isLeftFibration, ← fatOvercategoryOpIso_projection p,
    isLeftFibration_iff_leftFibrations]
  exact LeanFormalizations.Quasicategories.leftFibrations.comp_mem _ _
    (LeanFormalizations.Quasicategories.leftFibrations.of_isIso _)
    ((isLeftFibration_iff_leftFibrations _).1 hLeft)

/-- For any diagram `p : K ⟶ C` in a quasicategory `C`, the fat overcategory `C^{/p}` is a
quasicategory. -/
theorem quasicategory_fatOvercategory {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    (fatOvercategory p).Quasicategory := by
  have : InnerFibration (fatOvercategoryProjection p) :=
    ⟨fun _ _ _ hi ↦ by
      cases hi with
      | intro k h0 _ =>
        exact isRightFibration_fatOvercategoryProjection p _ k h0⟩
  exact quasicategory_of_innerFibration (fatOvercategoryProjection p)

/-- Dual of HTT Proposition 4.2.1.5 (shared test): for any diagram `p : K ⟶ C` in a quasicategory
`C`, the canonical comparison `C_{/p} ⟶ C^{/p}` lies in `SSet.categoricalEquivalences`. -/
theorem categoricalEquivalences_fatOvercategoryComparison {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    SSet.categoricalEquivalences (fatOvercategoryComparison p) := by
  have : (SSet.opFunctor.obj C).Quasicategory := quasicategory_op
  rw [← SSet.categoricalEquivalences_op_iff]
  have hUnd : SSet.categoricalEquivalences (fatUndercategoryComparison (SSet.opFunctor.map p)) :=
    categoricalEquivalences_fatUndercategoryComparison (SSet.opFunctor.map p)
  have hEq : SSet.opFunctor.map (fatOvercategoryComparison p) =
      (simplicialOvercategoryOpIso p).hom ≫
        fatUndercategoryComparison (SSet.opFunctor.map p) ≫
        (fatOvercategoryOpIso p).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact fatOvercategoryOpIso_comparison p
  rw [hEq]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hUnd (SSet.categoricalEquivalences.of_isIso _))

/-- Dual of HTT Proposition 4.2.1.5 (Definition 1.1.5.14): for any diagram `p : K ⟶ C` in a
quasicategory `C`, the canonical comparison `C_{/p} ⟶ C^{/p}` is a categorical equivalence. -/
theorem isCategoricalEquivalence_fatOvercategoryComparison {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence (fatOvercategoryComparison p) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_fatOvercategoryComparison p)

/-- Dual of the paragraph after HTT Proposition 4.2.1.5: for a quasicategory `C`, a vertex of
`C_{/p}` is final in the sense of Definition 1.2.12.1 (making it a limit of `p` by Definition
1.2.13.4) exactly when its image in `C^{/p}` is final. -/
theorem isHFinal_fatOvercategoryComparison_iff {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    SimplicialMap.IsHFinal ((fatOvercategoryComparison p).app (op ⦋0⦌) c) ↔
      SimplicialMap.IsHFinal c :=
  SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_fatOvercategoryComparison p) c

/-- Dual of the paragraph after HTT Proposition 4.2.1.5, read as a change of definition: `p` has a
limit (Definition 1.2.13.4) exactly when `C^{/p}` has a final vertex. -/
theorem exists_isHFinal_simplicialOvercategory_iff {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    (∃ c : (simplicialOvercategory p) _⦋0⦌, SimplicialMap.IsHFinal c) ↔
      ∃ v : (fatOvercategory p) _⦋0⦌, SimplicialMap.IsHFinal v := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isHFinal_fatOvercategoryComparison_iff p c).2 hc⟩
  · rintro ⟨v, hv⟩
    let G := mapHomotopyCategory (fatOvercategoryComparison p)
    have : G.IsEquivalence := (isCategoricalEquivalence_fatOvercategoryComparison p)
      |>.isEquivalence_mapHomotopyCategory
    let c := HomotopyCategory.objEquiv (G.objPreimage (HomotopyCategory.mk v))
    have hc : HomotopyCategory.mk c = G.objPreimage (HomotopyCategory.mk v) :=
      HomotopyCategory.objEquiv.symm_apply_apply _
    let e : HomotopyCategory.mk ((fatOvercategoryComparison p).app (op ⦋0⦌) c) ≅
        HomotopyCategory.mk v :=
      eqToIso (congrArg G.obj hc) ≪≫ G.objObjPreimageIso (HomotopyCategory.mk v)
    exact ⟨c, (isHFinal_fatOvercategoryComparison_iff p c).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2 hv)⟩

/-- Helper: transporting a pullback along `SSet.opFunctor` and isomorphisms of the cospan. -/
private def opPullbackIso {A B C A' B' C' : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ B} {f' : A' ⟶ B'} {g' : C' ⟶ B'}
    (eA : SSet.opFunctor.obj A ≅ A') (eB : SSet.opFunctor.obj B ≅ B')
    (eC : SSet.opFunctor.obj C ≅ C')
    (hf : SSet.opFunctor.map f ≫ eB.hom = eA.hom ≫ f')
    (hg : SSet.opFunctor.map g ≫ eB.hom = eC.hom ≫ g') :
    SSet.opFunctor.obj (pullback f g) ≅ pullback f' g' := by
  have hCone : IsLimit (PullbackCone.mk
      (SSet.opFunctor.map (pullback.fst f g) ≫ eA.hom)
      (SSet.opFunctor.map (pullback.snd f g) ≫ eC.hom)
      (by
        rw [Category.assoc, ← hf, ← SSet.opFunctor.map_comp_assoc, pullback.condition,
          SSet.opFunctor.map_comp_assoc, hg, Category.assoc])) := by
    let P := pullback f g
    refine PullbackCone.isLimitAux' _ fun s ↦ ?_
    let s1 : SSet.opFunctor.obj s.pt ⟶ A := SSet.opFunctor.map (s.fst ≫ eA.inv) ≫ (opOpIso A).hom
    let s2 : SSet.opFunctor.obj s.pt ⟶ C := SSet.opFunctor.map (s.snd ≫ eC.inv) ≫ (opOpIso C).hom
    have hs1 : SSet.opFunctor.map s1 = (opOpIso s.pt).hom ≫ s.fst ≫ eA.inv := by
      dsimp only [s1]
      rw [SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom, opOpIso_hom_naturality]
    have hs2 : SSet.opFunctor.map s2 = (opOpIso s.pt).hom ≫ s.snd ≫ eC.inv := by
      dsimp only [s2]
      rw [SSet.opFunctor.map_comp, opFunctor_map_opOpIso_hom, opOpIso_hom_naturality]
    have hs : s1 ≫ f = s2 ≫ g := by
      apply opFunctor_map_injective
      apply (cancel_mono eB.hom).1
      rw [SSet.opFunctor.map_comp s1 f, SSet.opFunctor.map_comp s2 g, hs1, hs2]
      simp only [Category.assoc, hf, hg, Iso.inv_hom_id_assoc, s.condition]
    let l : SSet.opFunctor.obj s.pt ⟶ P := pullback.lift s1 s2 hs
    let l' : s.pt ⟶ SSet.opFunctor.obj P := (opOpIso s.pt).inv ≫ SSet.opFunctor.map l
    refine ⟨l', ?_, ?_, ?_⟩
    · change l' ≫ SSet.opFunctor.map (pullback.fst f g) ≫ eA.hom = s.fst
      dsimp only [l', l]
      rw [Category.assoc, ← SSet.opFunctor.map_comp_assoc, pullback.lift_fst, hs1]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    · change l' ≫ SSet.opFunctor.map (pullback.snd f g) ≫ eC.hom = s.snd
      dsimp only [l', l]
      rw [Category.assoc, ← SSet.opFunctor.map_comp_assoc, pullback.lift_snd, hs2]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    · intro m hm1 hm2
      let m' : s.pt ⟶ SSet.opFunctor.obj P := m
      have hm1' : m' ≫ SSet.opFunctor.map (pullback.fst f g) ≫ eA.hom = s.fst := hm1
      have hm2' : m' ≫ SSet.opFunctor.map (pullback.snd f g) ≫ eC.hom = s.snd := hm2
      change m' = l'
      apply opFunctor_map_injective
      apply (cancel_mono (opOpIso P).hom).1
      dsimp only [l']
      rw [SSet.opFunctor.map_comp (opOpIso s.pt).inv (SSet.opFunctor.map l),
        opFunctor_map_opOpIso_inv, Category.assoc, opOpIso_hom_naturality, Iso.inv_hom_id_assoc]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        dsimp only [s1]
        rw [Category.assoc, ← opOpIso_hom_naturality, ← SSet.opFunctor.map_comp_assoc,
          ← hm1', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · rw [pullback.lift_snd]
        dsimp only [s2]
        rw [Category.assoc, ← opOpIso_hom_naturality, ← SSet.opFunctor.map_comp_assoc,
          ← hm2', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hCone.conePointUniqueUpToIso (limit.isLimit _)

@[reassoc]
private theorem opPullbackIso_hom_fst {A B C A' B' C' : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ B} {f' : A' ⟶ B'} {g' : C' ⟶ B'}
    (eA : SSet.opFunctor.obj A ≅ A') (eB : SSet.opFunctor.obj B ≅ B')
    (eC : SSet.opFunctor.obj C ≅ C')
    (hf : SSet.opFunctor.map f ≫ eB.hom = eA.hom ≫ f')
    (hg : SSet.opFunctor.map g ≫ eB.hom = eC.hom ≫ g') :
    (opPullbackIso eA eB eC hf hg).hom ≫ pullback.fst f' g' =
      SSet.opFunctor.map (pullback.fst f g) ≫ eA.hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc]
private theorem opPullbackIso_hom_snd {A B C A' B' C' : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ B} {f' : A' ⟶ B'} {g' : C' ⟶ B'}
    (eA : SSet.opFunctor.obj A ≅ A') (eB : SSet.opFunctor.obj B ≅ B')
    (eC : SSet.opFunctor.obj C ≅ C')
    (hf : SSet.opFunctor.map f ≫ eB.hom = eA.hom ≫ f')
    (hg : SSet.opFunctor.map g ≫ eB.hom = eC.hom ≫ g') :
    (opPullbackIso eA eB eC hf hg).hom ≫ pullback.snd f' g' =
      SSet.opFunctor.map (pullback.snd f g) ≫ eC.hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- The opposite isomorphism `fatOvercategoryOpIso` is natural with respect to `fatOvercategoryChange`. -/
theorem fatOvercategoryOpIso_change {A B X S : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    SSet.opFunctor.map (fatOvercategoryChange p i q h) ≫ (fatOvercategoryOpIso r).hom =
      (fatOvercategoryOpIso p).hom ≫
        fatUndercategoryChange (SSet.opFunctor.map p) (SSet.opFunctor.map i)
          (SSet.opFunctor.map q) (by rw [← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp, h]) := by
  apply (fatUndercategoryHomEquiv (SSet.opFunctor.map r) _).injective
  apply Subtype.ext
  rw [fatUndercategoryHomEquiv_naturality, fatUndercategoryHomEquiv_change]
  dsimp only [fatOvercategoryOpIso]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hNat1 := fatJoinOpInv_naturality (fatOvercategoryChange p i q h) (𝟙 A)
  rw [SSet.opFunctor.map_id] at hNat1
  have hNat2 := fatJoinOpInv_naturality (𝟙 (fatOvercategory p)) i
  rw [SSet.opFunctor.map_id] at hNat2
  rw [← Category.assoc,
    show fatJoin.map (𝟙 (SSet.opFunctor.obj A))
        (SSet.opFunctor.map (fatOvercategoryChange p i q h)) ≫
        (fatJoinOpIso (fatOvercategory r) A).inv =
      (fatJoinOpIso (fatOvercategory p) A).inv ≫
        SSet.opFunctor.map (fatJoin.map (fatOvercategoryChange p i q h) (𝟙 A)) from hNat1,
    Category.assoc, ← SSet.opFunctor.map_comp,
    show fatJoin.map (fatOvercategoryChange p i q h) (𝟙 A) ≫
        (fatOvercategoryHomEquiv r _ (𝟙 _)).val =
      (fatOvercategoryHomEquiv r _ (fatOvercategoryChange p i q h)).val from by
        have := fatOvercategoryHomEquiv_naturality r (fatOvercategoryChange p i q h) (𝟙 _)
        rw [Category.comp_id] at this; exact this.symm,
    show (fatOvercategoryHomEquiv r _ (fatOvercategoryChange p i q h)).val =
      fatJoin.map (𝟙 (fatOvercategory p)) i ≫ (fatOvercategoryHomEquiv p _ (𝟙 _)).val ≫ q from by
        have := fatOvercategoryHomEquiv_change p i q h (𝟙 _)
        rw [Category.id_comp] at this; exact this,
    SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc,
    show (fatJoinOpIso (fatOvercategory p) A).inv ≫
        SSet.opFunctor.map (fatJoin.map (𝟙 (fatOvercategory p)) i) =
      fatJoin.map (SSet.opFunctor.map i) (𝟙 (SSet.opFunctor.obj (fatOvercategory p))) ≫
        (fatJoinOpIso (fatOvercategory p) B).inv from hNat2.symm]
  simp only [Category.assoc]

private theorem fatOvercategoryOpIso_change_eq {A B X S : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r)
    {p' : SSet.opFunctor.obj B ⟶ SSet.opFunctor.obj X} (hp : SSet.opFunctor.map p = p')
    {r' : SSet.opFunctor.obj A ⟶ SSet.opFunctor.obj S} (hr : SSet.opFunctor.map r = r')
    {i' : SSet.opFunctor.obj A ⟶ SSet.opFunctor.obj B} (hi : SSet.opFunctor.map i = i')
    {q' : SSet.opFunctor.obj X ⟶ SSet.opFunctor.obj S} (hq : SSet.opFunctor.map q = q')
    (h' : i' ≫ p' ≫ q' = r') :
    SSet.opFunctor.map (fatOvercategoryChange p i q h) ≫
        (fatOvercategoryOpIso r ≪≫ eqToIso (congrArg fatUndercategory hr)).hom =
      (fatOvercategoryOpIso p ≪≫ eqToIso (congrArg fatUndercategory hp)).hom ≫
        fatUndercategoryChange p' i' q' h' := by
  subst hp; subst hr; subst hi; subst hq
  simpa using fatOvercategoryOpIso_change p i q h

private theorem categoricalFibrations_op {X S : SSet.{u}} {q : X ⟶ S}
    (hq : SSet.categoricalFibrations q) :
    SSet.categoricalFibrations (SSet.opFunctor.map q) := by
  intro A B i hi
  rcases hi with ⟨hiMono, hiCat⟩
  have hMono : Mono (SSet.opFunctor.map i) := SSet.opEquivalence.functor.map_mono i
  have hCat : SSet.categoricalEquivalences (SSet.opFunctor.map i) :=
    (SSet.categoricalEquivalences_op_iff i).2 hiCat
  have hLift : HasLiftingProperty (SSet.opFunctor.map i) q := hq _ ⟨hMono, hCat⟩
  have hOp := (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence
    (SSet.opFunctor.map i) q).2 hLift
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoOfNatIso SSet.opFunctorCompOpFunctorIso (Arrow.mk i)) _).1 hOp

/-- Dual of HTT Proposition 4.2.1.6: for a monomorphism `i : K₀ ⟶ K`, a diagram `p : K ⟶ X`, and
a categorical fibration `q : X ⟶ S` (without any quasicategory hypothesis on `X` or `S`), the
relative comparison `X^{/p} ⟶ X^{/p₀} ×_{S^{/r₀}} S^{/r}` is a right fibration. -/
theorem isRightFibration_fatOvercategoryRelativeComparison {K₀ K X S : SSet.{u}}
    (i : K₀ ⟶ K) [Mono i] (p : K ⟶ X) (q : X ⟶ S) (hq : SSet.categoricalFibrations q) :
    IsRightFibration (fatOvercategoryRelativeComparison i p q) := by
  have hMono : Mono (SSet.opFunctor.map i) := SSet.opEquivalence.functor.map_mono i
  have hLeft : IsLeftFibration
      (fatUndercategoryRelativeComparison
        (SSet.opFunctor.map i) (SSet.opFunctor.map p) (SSet.opFunctor.map q)) :=
    isLeftFibration_fatUndercategoryRelativeComparison
      (SSet.opFunctor.map i) (SSet.opFunctor.map p) (SSet.opFunctor.map q)
      (categoricalFibrations_op hq)
  have h1 : SSet.opFunctor.map (i ≫ p) = SSet.opFunctor.map i ≫ SSet.opFunctor.map p :=
    SSet.opFunctor.map_comp i p
  have h2 : SSet.opFunctor.map (i ≫ p ≫ q) =
      SSet.opFunctor.map i ≫ SSet.opFunctor.map p ≫ SSet.opFunctor.map q := by
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]
  have h3 : SSet.opFunctor.map (p ≫ q) = SSet.opFunctor.map p ≫ SSet.opFunctor.map q :=
    SSet.opFunctor.map_comp p q
  let e1 : SSet.opFunctor.obj (fatOvercategory (i ≫ p)) ≅
      fatUndercategory (SSet.opFunctor.map i ≫ SSet.opFunctor.map p) :=
    fatOvercategoryOpIso (i ≫ p) ≪≫ eqToIso (congrArg fatUndercategory h1)
  let e2 : SSet.opFunctor.obj (fatOvercategory (i ≫ p ≫ q)) ≅
      fatUndercategory (SSet.opFunctor.map i ≫ SSet.opFunctor.map p ≫ SSet.opFunctor.map q) :=
    fatOvercategoryOpIso (i ≫ p ≫ q) ≪≫ eqToIso (congrArg fatUndercategory h2)
  let e3 : SSet.opFunctor.obj (fatOvercategory (p ≫ q)) ≅
      fatUndercategory (SSet.opFunctor.map p ≫ SSet.opFunctor.map q) :=
    fatOvercategoryOpIso (p ≫ q) ≪≫ eqToIso (congrArg fatUndercategory h3)
  have hf : SSet.opFunctor.map
        (fatOvercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 K₀) q (by simp)) ≫ e2.hom =
      e1.hom ≫ fatUndercategoryChange
        (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map p ≫ SSet.opFunctor.map q)
        (SSet.opFunctor.map i ≫ SSet.opFunctor.map p) (𝟙 _) (SSet.opFunctor.map q) (by simp) :=
    fatOvercategoryOpIso_change_eq (i ≫ p) (𝟙 K₀) q (by simp) h1 h2 (SSet.opFunctor.map_id K₀) rfl
      (by simp)
  have hg : SSet.opFunctor.map
        (fatOvercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)) ≫ e2.hom =
      e3.hom ≫ fatUndercategoryChange
        (r := SSet.opFunctor.map i ≫ SSet.opFunctor.map p ≫ SSet.opFunctor.map q)
        (SSet.opFunctor.map p ≫ SSet.opFunctor.map q) (SSet.opFunctor.map i) (𝟙 _) (by simp) :=
    fatOvercategoryOpIso_change_eq (p ≫ q) i (𝟙 S) (by simp) h3 h2 rfl (SSet.opFunctor.map_id S)
      (by simp)
  let eRel : SSet.opFunctor.obj (relativeFatOvercategory i p q) ≅
      relativeFatUndercategory
        (SSet.opFunctor.map i) (SSet.opFunctor.map p) (SSet.opFunctor.map q) :=
    opPullbackIso e1 e2 e3 hf hg
  have hSq : SSet.opFunctor.map (fatOvercategoryRelativeComparison i p q) ≫ eRel.hom =
      (fatOvercategoryOpIso p).hom ≫
        fatUndercategoryRelativeComparison
          (SSet.opFunctor.map i) (SSet.opFunctor.map p) (SSet.opFunctor.map q) := by
    apply pullback.hom_ext
    · rw [Category.assoc, opPullbackIso_hom_fst, ← SSet.opFunctor.map_comp_assoc,
        fatOvercategoryRelativeComparison_fst, Category.assoc,
        fatUndercategoryRelativeComparison_fst]
      simpa [e1] using fatOvercategoryOpIso_change_eq p i (𝟙 X) (by simp) rfl h1 rfl
        (SSet.opFunctor.map_id X) (by simp)
    · rw [Category.assoc, opPullbackIso_hom_snd, ← SSet.opFunctor.map_comp_assoc,
        fatOvercategoryRelativeComparison_snd, Category.assoc,
        fatUndercategoryRelativeComparison_snd]
      simpa [e3] using fatOvercategoryOpIso_change_eq p (𝟙 K) q (by simp) rfl h3
        (SSet.opFunctor.map_id K) rfl (by simp)
  rw [isRightFibration_iff_op_isLeftFibration, isLeftFibration_iff_leftFibrations]
  have hEq : SSet.opFunctor.map (fatOvercategoryRelativeComparison i p q) =
      (fatOvercategoryOpIso p).hom ≫
        fatUndercategoryRelativeComparison
          (SSet.opFunctor.map i) (SSet.opFunctor.map p) (SSet.opFunctor.map q) ≫ eRel.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hSq
  rw [hEq]
  exact LeanFormalizations.Quasicategories.leftFibrations.comp_mem _ _
    (LeanFormalizations.Quasicategories.leftFibrations.of_isIso _)
    (LeanFormalizations.Quasicategories.leftFibrations.comp_mem _ _
      ((isLeftFibration_iff_leftFibrations _).1 hLeft)
      (LeanFormalizations.Quasicategories.leftFibrations.of_isIso _))

/-- Dual of HTT Proposition 4.2.1.6 with the printed hypothesis: `q` has the right lifting
property against every monomorphism that is a categorical equivalence in the sense of HTT
Definition 1.1.5.14. -/
theorem isRightFibration_fatOvercategoryRelativeComparison_of_hasLiftingProperty
    {K₀ K X S : SSet.{u}} (i : K₀ ⟶ K) [Mono i] (p : K ⟶ X) (q : X ⟶ S)
    (hq : ∀ ⦃A B : SSet.{u}⦄ (v : A ⟶ B) [Mono v],
      SimplicialMap.IsCategoricalEquivalence v → HasLiftingProperty v q) :
    IsRightFibration (fatOvercategoryRelativeComparison i p q) :=
  isRightFibration_fatOvercategoryRelativeComparison i p q fun _ _ v hv ↦
    have : Mono v := hv.1
    hq v (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences v hv.2)

section Fibers

/-- The strict fibre `C^{/p} ×_C {x}` of the fat overcategory over a vertex `x`. -/
abbrev fatOvercategoryFiber {K C : SSet.{u}} (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) : SSet.{u} :=
  pullback (fatOvercategoryProjection p) x

/-- The map `C_{/p} ×_C {x} ⟶ C^{/p} ×_C {x}` (dual of HTT Corollary 4.2.1.7): the comparison
`C_{/p} ⟶ C^{/p}` on the strict fibres over `x`. -/
def fatOvercategoryFiberComparison {K C : SSet.{u}} (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber p x ⟶ fatOvercategoryFiber p x :=
  LeanFormalizations.Quasicategories.kanPullbackMapOver
    (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) x

/-- On the total spaces, the fibre comparison is `fatOvercategoryComparison p`. -/
@[reassoc (attr := simp)]
theorem fatOvercategoryFiberComparison_fst {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    fatOvercategoryFiberComparison p x ≫ pullback.fst (fatOvercategoryProjection p) x =
      pullback.fst (simplicialOvercategoryProjection p) x ≫ fatOvercategoryComparison p :=
  pullback.lift_fst _ _ _

/-- The fibre comparison lies over the vertex `x`. -/
@[reassoc (attr := simp)]
theorem fatOvercategoryFiberComparison_snd {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    fatOvercategoryFiberComparison p x ≫ pullback.snd (fatOvercategoryProjection p) x =
      pullback.snd (simplicialOvercategoryProjection p) x :=
  pullback.lift_snd _ _ _

/-- Over an ∞-category, the fibre `C^{/p} ×_C {x}` is a Kan complex. -/
theorem kanComplex_fatOvercategoryFiber {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (fatOvercategoryFiber p x).KanComplex :=
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p)) x

/-- The opposite overcategory comparison reverses the actual join
extension of a family of cones. -/
theorem simplicialOvercategoryOpIso_homEquiv {K X T : SSet.{u}} (p : K ⟶ X)
    (f : T ⟶ simplicialOvercategory p) :
    (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) T.op
      (SSet.opFunctor.map f ≫ (simplicialOvercategoryOpIso p).hom)).val =
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso T K).inv ≫
      SSet.opFunctor.map (simplicialOvercategoryHomEquiv p T f).val := by
  rw [simplicialUndercategoryHomEquiv_naturality]
  dsimp only [simplicialOvercategoryOpIso]
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  have h := bookSimplicialJoinOpIso_inv_naturality f (𝟙 K)
  rw [SSet.opFunctor.map_id] at h
  rw [h, Category.assoc, ← SSet.opFunctor.map_comp, ← simplicialOvercategoryHomEquiv_naturality,
    Category.comp_id]
  rfl

private theorem simplicialOvercategoryOpIso_projection {K X : SSet.{u}} (p : K ⟶ X) :
    (simplicialOvercategoryOpIso p).hom ≫ simplicialUndercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialOvercategoryProjection p) := by
  rw [simplicialUndercategoryProjection_homEquiv]
  dsimp only [simplicialOvercategoryOpIso]
  rw [Equiv.apply_symm_apply, bookSimplicialJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp]
  exact congrArg SSet.opFunctor.map
    ((simplicialOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans (Category.id_comp _))

/-- Dual of HTT Corollary 4.2.1.7: for an ∞-category `C`, a diagram `p : K ⟶ C`, and a vertex
`x : Δ⁰ ⟶ C`, the map `C_{/p} ×_C {x} ⟶ C^{/p} ×_C {x}` has a simplicial homotopy inverse. Both
fibres are Kan complexes (`kanComplex_simplicialOvercategoryFiber`,
`kanComplex_fatOvercategoryFiber`). -/
theorem hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison {K C : SSet.{u}}
    [C.Quasicategory] (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (fatOvercategoryFiberComparison p x) := by
  let : (SSet.opFunctor.obj C).Quasicategory := quasicategory_op
  let p0 : SSet.opFunctor.obj (Δ[0] : SSet.{u}) ≅ Δ[0] := SSet.stdSimplex.opIso.{u} ⦋0⦌
  let x' : (Δ[0] : SSet.{u}) ⟶ SSet.opFunctor.obj C := p0.inv ≫ SSet.opFunctor.map x
  let eSimp : SSet.opFunctor.obj (simplicialOvercategoryFiber p x) ≅
      simplicialUndercategoryFiber (SSet.opFunctor.map p) x' :=
    opPullbackIso (simplicialOvercategoryOpIso p) (Iso.refl _) p0
      (by simp only [Iso.refl_hom, Category.comp_id]; exact (simplicialOvercategoryOpIso_projection p).symm)
      (by dsimp only [x']; simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
  let eFat : SSet.opFunctor.obj (fatOvercategoryFiber p x) ≅
      fatUndercategoryFiber (SSet.opFunctor.map p) x' :=
    opPullbackIso (fatOvercategoryOpIso p) (Iso.refl _) p0
      (by simp only [Iso.refl_hom, Category.comp_id]; exact (fatOvercategoryOpIso_projection p).symm)
      (by dsimp only [x']; simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
  have hSq : SSet.opFunctor.map (fatOvercategoryFiberComparison p x) ≫ eFat.hom =
      eSimp.hom ≫ fatUndercategoryFiberComparison (SSet.opFunctor.map p) x' := by
    apply pullback.hom_ext
    · rw [Category.assoc, opPullbackIso_hom_fst, ← SSet.opFunctor.map_comp_assoc,
        fatOvercategoryFiberComparison_fst, SSet.opFunctor.map_comp_assoc,
        fatOvercategoryOpIso_comparison, Category.assoc, fatUndercategoryFiberComparison_fst,
        opPullbackIso_hom_fst_assoc]
    · rw [Category.assoc, opPullbackIso_hom_snd, ← SSet.opFunctor.map_comp_assoc,
        fatOvercategoryFiberComparison_snd, Category.assoc, fatUndercategoryFiberComparison_snd,
        opPullbackIso_hom_snd]
  let : (simplicialOvercategoryFiber p x).KanComplex := kanComplex_simplicialOvercategoryFiber p x
  let : (fatOvercategoryFiber p x).KanComplex := kanComplex_fatOvercategoryFiber p x
  let : (simplicialUndercategoryFiber (SSet.opFunctor.map p) x').KanComplex :=
    kanComplex_simplicialUndercategoryFiber (SSet.opFunctor.map p) x'
  let : (fatUndercategoryFiber (SSet.opFunctor.map p) x').KanComplex :=
    kanComplex_fatUndercategoryFiber (SSet.opFunctor.map p) x'
  let : (SSet.opFunctor.obj (simplicialOvercategoryFiber p x)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_of_iso eSimp.hom
  let : (SSet.opFunctor.obj (fatOvercategoryFiber p x)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_of_iso eFat.hom
  let : (SSet.opFunctor.obj (SSet.opFunctor.obj (simplicialOvercategoryFiber p x))).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_of_iso (opOpIso _).hom
  let : (SSet.opFunctor.obj (SSet.opFunctor.obj (fatOvercategoryFiber p x))).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_of_iso (opOpIso _).hom
  have hUnd : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (fatUndercategoryFiberComparison (SSet.opFunctor.map p) x') :=
    hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison (SSet.opFunctor.map p) x'
  have hOp : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (SSet.opFunctor.map (fatOvercategoryFiberComparison p x)) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _
      eSimp.inv eFat.inv
      (by rw [Iso.comp_inv_eq, Category.assoc, hSq, Iso.inv_hom_id_assoc]) hUnd
  have hOpOp : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (SSet.opFunctor.map (SSet.opFunctor.map (fatOvercategoryFiberComparison p x))) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_op hOp
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _
    (opOpIso _).hom (opOpIso _).hom (opOpIso_hom_naturality _) hOpOp

end Fibers

end Duality

end

end HigherToposTheory
