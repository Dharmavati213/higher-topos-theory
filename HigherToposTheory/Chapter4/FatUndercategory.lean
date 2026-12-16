/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The following pieces are adapted from Keima Akasaka's files in lean-formalizations at revision
261fbe0d5ea05b761b6a225f94ef5c19ac00d99f. The adaptation replaces the join by the fat join.
* `relativeFatUndercategory_lift`, from the lifting argument in
  `LeanFormalizations/Quasicategories/UndercategoryRelativeLifting.lean`, through its Book
  adaptation `relativeUndercategory_lift_of_join` in
  `HigherToposTheory/Chapter2/RelativeUndercategoryLifting.lean`.
* `mono_fatJoinPushoutMap`, from `mono_of_isPushout_join`, and the statement of
  `fatJoin_range_inf`, from `simplicialJoin_range_inf`, both in
  `LeanFormalizations/Quasicategories/SimplicialJoinSubcomplexPushout.lean`.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.FatJoinGeneral
import all HigherToposTheory.Chapter1.SimplicialOvercategories
import all HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# The fat undercategory

[HTT §4.2.1, printed p. 241](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=259) defines,
in the paragraph before Proposition 4.2.1.5, a simplicial set `C^{p/}` for every diagram
`p : K ⟶ C`, by a natural bijection between maps `Y ⟶ C^{p/}` and maps `K ⋄ Y ⟶ C` under `K`.
Here `fatUndercategory p` is the presheaf whose `n`-simplices are the maps `K ⋄ Δⁿ ⟶ C` that
restrict to `p` (`fatUndercategorySimplexEquiv`), with simplex operators acting through
`fatJoin.map (𝟙 K) (stdSimplex.map _)`. The functor `Y ↦ K ⋄ Y` into simplicial sets under `K`
preserves colimits (`fatJoinUnderLeft_preservesColimitsOfShape`), so the density argument used
for `simplicialUndercategory` gives the bijection for every `Y` (`fatUndercategoryHomEquiv`),
naturally in `Y` (`fatUndercategoryHomEquiv_naturality`). That argument is reused here: the
private `sliceHomEquiv` of `HigherToposTheory.Chapter1.SimplicialOvercategories` is reached
through `import all`, as are the normal forms of fat join simplices in `FatJoinGeneral`.

The projection `fatUndercategoryProjection p : C^{p/} ⟶ C` restricts an extension to the free
factor. The comparison `fatUndercategoryComparison p : C_{p/} ⟶ C^{p/}` of Proposition 4.2.1.5
precomposes with `fatJoinComparison K Y : K ⋄ Y ⟶ K ⋆ Y`, and it commutes with the two
projections (`fatUndercategoryComparison_projection`).

## Proposition 4.2.1.6

Let `i : K₀ ⟶ K` be a monomorphism, `p : K ⟶ X` a diagram and `q : X ⟶ S` a categorical
fibration. Restriction along `i` and composition with `q` give the map
`fatUndercategoryRelativeComparison i p q : X^{p/} ⟶ X^{p₀/} ×_{S^{r₀/}} S^{r/}`, which is a
left fibration (`isLeftFibration_fatUndercategoryRelativeComparison`). The proof is the printed
one. A lifting problem against a left horn `j : A ⟶ B` becomes a lifting problem of `q` against
`fatJoinPushoutMap i j : (K ⋄ A) ⨿_{K₀ ⋄ A} (K₀ ⋄ B) ⟶ K ⋄ B` (`relativeFatUndercategory_lift`).
This map is a monomorphism (`mono_fatJoinPushoutMap`): inside `K ⋄ B`, the images of `K ⋄ A`
and `K₀ ⋄ B` intersect in the image of `K₀ ⋄ A` (`fatJoin_range_inf`, from the normal forms of
the simplices of a fat join in `FatJoinGeneral`). It is also a categorical equivalence
(`categoricalEquivalences_fatJoinPushoutMap`). Left properness
(`SSet.categoricalEquivalences_pushout_map_of_mono_left`) and Proposition 4.2.1.2 reduce this to
the corresponding map for the ordinary join, which is inner anodyne by HTT Lemma 2.1.2.3
(`LeanFormalizations.Quasicategories.innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne`).

Categorical fibrations are the shared `SSet.categoricalFibrations`: right lifting against the
monomorphisms in the shared test `SSet.categoricalEquivalences`. A categorical fibration in the
printed sense lifts against more maps, because the shared test implies HTT Definition 1.1.5.14.
The printed hypothesis is therefore covered too
(`isLeftFibration_fatUndercategoryRelativeComparison_of_hasLiftingProperty`).

The printed proof lists the factors of both pushouts in the other order, so that the left
anodyne map sits in the first factor. Unwinding the universal property above puts it in the
second factor. That is the case of Lemma 2.1.2.3 stated for left anodyne maps.

For `K₀` empty and `S` a point the comparison is the projection, up to isomorphism, and
`C ⟶ Δ⁰` is a categorical fibration for a quasicategory `C`
(`SSet.quasicategory_iff_categoricalFibrations_terminal_from`). So `C^{p/} ⟶ C` is a left
fibration for every quasicategory `C`
(`isLeftFibration_fatUndercategoryProjection`), and `C^{p/}` is a quasicategory
(`quasicategory_fatUndercategory`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftAnodyneExtensions leftHornInclusions
  innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Definition

/-- The fat join with a fixed left factor, under its canonical inclusion. -/
@[expose]
def fatJoinUnderLeft (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  Under.lift (fatJoinFixedLeft K)
    { app Y := fatJoinInl K Y
      naturality := by
        intro X Y f
        change 𝟙 K ≫ fatJoinInl K Y = fatJoinInl K X ≫ fatJoin.map (𝟙 K) f
        rw [fatJoin.inl_map] }

/-- The fat join with a fixed left factor preserves colimits under that factor. -/
theorem fatJoinUnderLeft_preservesColimitsOfShape (J : Type u) [Category* J] (K : SSet.{u}) :
    PreservesColimitsOfShape J (fatJoinUnderLeft K) := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  let L := fatJoinFixedLeft K
  have h : @IsIso SSet.{u} _ K (L.obj E) (fatJoinInl K E) :=
    isIso_fatJoinInl_of_isInitial (E := E) initialIsInitial K
  let e : K ≅ L.obj E := @asIso SSet.{u} _ K (L.obj E) (fatJoinInl K E) h
  let A := (Under.equivalenceOfIsInitial (X := E) initialIsInitial).inverse
  let B := Under.post (X := E) L
  let C := Under.map e.hom
  let : IsConnected (WithInitial J) := isConnected_of_isInitial _ WithInitial.starInitial
  let : PreservesColimitsOfShape (WithInitial J) L :=
    fatJoinFixedLeft_preservesConnectedColimits K (WithInitial J)
  let i : A ⋙ B ⋙ C ≅ fatJoinUnderLeft K :=
    NatIso.ofComponents (fun U ↦ Under.isoMk (Iso.refl _) (by
      change fatJoinInl K E ≫ fatJoin.map (𝟙 K) (initial.to U) ≫ 𝟙 _ = fatJoinInl K U
      rw [Category.comp_id, fatJoin.inl_map, Category.id_comp])) (by
      intro X Y f
      apply Under.UnderMorphism.ext
      change L.map f ≫ 𝟙 (L.obj Y) = 𝟙 (L.obj X) ≫ L.map f
      rw [Category.comp_id, Category.id_comp])
  exact preservesColimitsOfShape_of_natIso i

private instance (K : SSet.{u}) : PreservesColimitsOfSize.{0, u} (fatJoinUnderLeft K) :=
  ⟨fun {J} _ ↦ fatJoinUnderLeft_preservesColimitsOfShape J K⟩

/-- **The fat undercategory** `C^{p/}` of a diagram `p : K ⟶ C` (HTT §4.2.1, in the paragraph
before Proposition 4.2.1.5). An `n`-simplex is a map `K ⋄ Δⁿ ⟶ C` that restricts to `p` on `K`,
and a simplex operator acts by the fat join with the identity of `K`. -/
@[expose]
def fatUndercategory {K C : SSet.{u}} (p : K ⟶ C) : SSet.{u} :=
  (SSet.stdSimplex.{u} ⋙ fatJoinUnderLeft K).op ⋙ CategoryTheory.yoneda.obj (Under.mk p)

private def fatJoinUnderLeftHomEquiv {K C : SSet.{u}} (p : K ⟶ C) (Y : SSet.{u}) :
    ((fatJoinUnderLeft K).obj Y ⟶ Under.mk p) ≃
      { f : fatJoin K Y ⟶ C // fatJoinInl K Y ≫ f = p } := by
  change (Under.mk (fatJoinInl K Y) ⟶ Under.mk p) ≃ _
  exact
    { toFun α := ⟨α.right, Under.w α⟩
      invFun α := Under.homMk α.val α.property
      left_inv α := Under.UnderMorphism.ext rfl
      right_inv α := Subtype.ext rfl }

/-- An `n`-simplex of `C^{p/}` is a map `K ⋄ Δⁿ ⟶ C` that restricts to `p`. -/
def fatUndercategorySimplexEquiv {K C : SSet.{u}} (p : K ⟶ C) (n : SimplexCategory) :
    (fatUndercategory p).obj (op n) ≃
      { f : fatJoin K (SSet.stdSimplex.obj n) ⟶ C //
        fatJoinInl K (SSet.stdSimplex.obj n) ≫ f = p } :=
  fatJoinUnderLeftHomEquiv p (SSet.stdSimplex.obj n)

/-- A simplex operator acts on the free factor of the fat join. -/
theorem fatUndercategorySimplexEquiv_naturality {K C : SSet.{u}} (p : K ⟶ C)
    {m n : SimplexCategory} (f : m ⟶ n) (x : (fatUndercategory p).obj (op n)) :
    (fatUndercategorySimplexEquiv p m ((fatUndercategory p).map f.op x)).val =
      fatJoin.map (𝟙 K) (SSet.stdSimplex.map f) ≫ (fatUndercategorySimplexEquiv p n x).val := by
  rfl

/-- **The universal property of `C^{p/}`** (HTT §4.2.1, before Proposition 4.2.1.5): maps
`Y ⟶ C^{p/}` are the maps `K ⋄ Y ⟶ C` that restrict to `p` on `K`. -/
def fatUndercategoryHomEquiv {K C : SSet.{u}} (p : K ⟶ C) (Y : SSet.{u}) :
    (Y ⟶ fatUndercategory p) ≃ { f : fatJoin K Y ⟶ C // fatJoinInl K Y ≫ f = p } :=
  (sliceHomEquiv (fatJoinUnderLeft K) (Under.mk p) Y).trans (fatJoinUnderLeftHomEquiv p Y)

/-- The universal property of `C^{p/}` is natural in the test object. -/
theorem fatUndercategoryHomEquiv_naturality {K C Y Z : SSet.{u}} (p : K ⟶ C)
    (f : Y ⟶ Z) (x : Z ⟶ fatUndercategory p) :
    (fatUndercategoryHomEquiv p Y (f ≫ x)).val =
      fatJoin.map (𝟙 K) f ≫ (fatUndercategoryHomEquiv p Z x).val :=
  congrArg (fun α ↦ α.right) (sliceHomEquiv_naturality (fatJoinUnderLeft K) (Under.mk p) f x)

/-- On a standard simplex, the universal property is the Yoneda simplex. -/
theorem fatUndercategoryHomEquiv_stdSimplex {K C : SSet.{u}} (p : K ⟶ C) (n : SimplexCategory)
    (f : SSet.stdSimplex.obj n ⟶ fatUndercategory p) :
    (fatUndercategoryHomEquiv p (SSet.stdSimplex.obj n) f).val =
      (fatUndercategorySimplexEquiv p n (SSet.yonedaEquiv f)).val := by
  let l := fatJoinUnderLeft K
  let f' : SSet.stdSimplex.obj n ⟶ (SSet.stdSimplex ⋙ l).op ⋙ yoneda.obj (Under.mk p) := f
  let e := sliceHomEquiv l (Under.mk p) (SSet.stdSimplex.obj n)
  have h := sliceHomEquiv_stdSimplex l (Under.mk p) n (e f')
  have hf := congrArg SSet.yonedaEquiv ((e.symm_apply_apply f').symm.trans h)
  exact congrArg Under.Hom.right ((Equiv.apply_symm_apply _ _).symm.trans hf.symm)

end Definition

section Maps

/-- The projection `C^{p/} ⟶ C` restricts a fat join extension to the free factor. -/
def fatUndercategoryProjection {K C : SSet.{u}} (p : K ⟶ C) : fatUndercategory p ⟶ C :=
  fatJoinInr K (fatUndercategory p) ≫ (fatUndercategoryHomEquiv p _ (𝟙 _)).val

/-- The projection of a probe restricts its extension to the free factor. -/
theorem fatUndercategoryProjection_homEquiv {K C T : SSet.{u}} (p : K ⟶ C)
    (f : T ⟶ fatUndercategory p) :
    f ≫ fatUndercategoryProjection p =
      fatJoinInr K T ≫ (fatUndercategoryHomEquiv p T f).val := by
  have h := fatUndercategoryHomEquiv_naturality p f (𝟙 (fatUndercategory p))
  rw [Category.comp_id] at h
  rw [h, fatJoin.inr_map_assoc]
  rfl

/-- The comparison `C_{p/} ⟶ C^{p/}` of HTT Proposition 4.2.1.5: precompose a join extension
with `K ⋄ Y ⟶ K ⋆ Y`. -/
def fatUndercategoryComparison {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialUndercategory p ⟶ fatUndercategory p :=
  (fatUndercategoryHomEquiv p (simplicialUndercategory p)).symm
    ⟨fatJoinComparison K (simplicialUndercategory p) ≫
      (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val, by
      rw [fatJoinInl_comparison_assoc]
      exact (simplicialUndercategoryHomEquiv p _ (𝟙 _)).property⟩

/-- On every probe, the comparison precomposes with `K ⋄ Y ⟶ K ⋆ Y`. -/
theorem fatUndercategoryHomEquiv_comparison {K C T : SSet.{u}} (p : K ⟶ C)
    (x : T ⟶ simplicialUndercategory p) :
    (fatUndercategoryHomEquiv p T (x ≫ fatUndercategoryComparison p)).val =
      fatJoinComparison K T ≫ (simplicialUndercategoryHomEquiv p T x).val := by
  have hx := simplicialUndercategoryHomEquiv_naturality p x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [fatUndercategoryHomEquiv_naturality, fatUndercategoryComparison, Equiv.apply_symm_apply,
    fatJoinComparison_naturality_assoc, hx]

/-- The comparison `C_{p/} ⟶ C^{p/}` commutes with the projections to `C`. -/
@[reassoc (attr := simp)]
theorem fatUndercategoryComparison_projection {K C : SSet.{u}} (p : K ⟶ C) :
    fatUndercategoryComparison p ≫ fatUndercategoryProjection p =
      simplicialUndercategoryProjection p := by
  have h := fatUndercategoryHomEquiv_comparison p (𝟙 _)
  rw [Category.id_comp] at h
  rw [fatUndercategoryProjection_homEquiv, h, fatJoinInr_comparison_assoc,
    ← Category.id_comp (simplicialUndercategoryProjection p),
    simplicialUndercategoryProjection_homEquiv]

/-- Restrict a diagram along `i` and change the ambient simplicial set by `q`. -/
def fatUndercategoryChange {A B X S : SSet.{u}} (p : B ⟶ X) {r : A ⟶ S}
    (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    fatUndercategory p ⟶ fatUndercategory r :=
  (fatUndercategoryHomEquiv r _).symm
    ⟨fatJoin.map i (𝟙 _) ≫ (fatUndercategoryHomEquiv p _ (𝟙 _)).val ≫ q, by
      rw [fatJoin.inl_map_assoc, ← Category.assoc (fatJoinInl _ _),
        (fatUndercategoryHomEquiv p _ (𝟙 _)).property, h]⟩

/-- On every probe, the change map restricts in the diagram factor and postcomposes. -/
theorem fatUndercategoryHomEquiv_change {A B X S Y : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r)
    (x : Y ⟶ fatUndercategory p) :
    (fatUndercategoryHomEquiv r Y (x ≫ fatUndercategoryChange p i q h)).val =
      fatJoin.map i (𝟙 Y) ≫ (fatUndercategoryHomEquiv p Y x).val ≫ q := by
  have hx := fatUndercategoryHomEquiv_naturality p x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [fatUndercategoryHomEquiv_naturality, fatUndercategoryChange, Equiv.apply_symm_apply, hx]
  simp only [Category.assoc, ← fatJoin.map_comp_assoc, Category.id_comp, Category.comp_id]

/-- Restricting the diagram and changing the ambient simplicial set commutes with projection. -/
theorem fatUndercategoryChange_projection {K L X Y : SSet.{u}}
    (p : L ⟶ X) {r : K ⟶ Y} (k : K ⟶ L) (q : X ⟶ Y) (h : k ≫ p ≫ q = r) :
    fatUndercategoryChange p k q h ≫ fatUndercategoryProjection r =
      fatUndercategoryProjection p ≫ q := by
  rw [fatUndercategoryProjection_homEquiv]
  have hc := fatUndercategoryHomEquiv_change p k q h (𝟙 (fatUndercategory p))
  rw [Category.id_comp] at hc
  rw [hc, fatJoin.inr_map_assoc, Category.id_comp]
  rfl

/-- The pullback `X^{p₀/} ×_{S^{r₀/}} S^{r/}` of HTT Proposition 4.2.1.6. -/
abbrev relativeFatUndercategory {A B X S : SSet.{u}} (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    SSet.{u} :=
  pullback
    (fatUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
    (fatUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))

/-- The map `X^{p/} ⟶ X^{p₀/} ×_{S^{r₀/}} S^{r/}` of HTT Proposition 4.2.1.6: restriction
along `i` and composition with `q`. -/
def fatUndercategoryRelativeComparison {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    fatUndercategory p ⟶ relativeFatUndercategory i p q := by
  refine pullback.lift
    (fatUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp))
    (fatUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp)) ?_
  apply (fatUndercategoryHomEquiv (i ≫ p ≫ q) (fatUndercategory p)).injective
  apply Subtype.ext
  let U := fatUndercategory p
  have changeIdentity {C T : SSet.{u}} {r : C ⟶ T} (j : C ⟶ B) (v : X ⟶ T)
      (h : j ≫ p ≫ v = r) :
      (fatUndercategoryHomEquiv r U (fatUndercategoryChange p j v h)).val =
        fatJoin.map j (𝟙 U) ≫ (fatUndercategoryHomEquiv p U (𝟙 U)).val ≫ v := by
    simpa only [Category.id_comp] using fatUndercategoryHomEquiv_change p j v h (𝟙 U)
  rw [fatUndercategoryHomEquiv_change, fatUndercategoryHomEquiv_change,
    changeIdentity (r := i ≫ p) i (𝟙 X) (by simp),
    changeIdentity (r := p ≫ q) (𝟙 B) q (by simp)]
  simp only [U, fatJoin.map_id, Category.id_comp, Category.comp_id, Category.assoc]

/-- The first pullback leg restricts the diagram and fixes the ambient simplicial set. -/
@[reassoc (attr := simp)]
theorem fatUndercategoryRelativeComparison_fst {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    fatUndercategoryRelativeComparison i p q ≫ pullback.fst _ _ =
      fatUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp) := by
  unfold fatUndercategoryRelativeComparison
  simp only [pullback.lift_fst]

/-- The second pullback leg postcomposes with `q` and fixes the diagram. -/
@[reassoc (attr := simp)]
theorem fatUndercategoryRelativeComparison_snd {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    fatUndercategoryRelativeComparison i p q ≫ pullback.snd _ _ =
      fatUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp) := by
  unfold fatUndercategoryRelativeComparison
  simp only [pullback.lift_snd]

end Maps

section Lifting

/-- A lifting problem of the relative comparison against `j` is one of `q` against the map out
of the fat joined pushout `(L ⋄ A) ⨿_{K ⋄ A} (K ⋄ B)`. -/
theorem relativeFatUndercategory_lift
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    {s : fatJoin L A ⟶ Q} {t : fatJoin K B ⟶ Q}
    (po : IsPushout (fatJoin.map k (𝟙 A)) (fatJoin.map (𝟙 K) j) s t)
    {v : Q ⟶ fatJoin L B}
    (hs : s ≫ v = fatJoin.map (𝟙 L) j) (ht : t ≫ v = fatJoin.map k (𝟙 B))
    (h : HasLiftingProperty v q) :
    HasLiftingProperty j (fatUndercategoryRelativeComparison k p q) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let a := fatUndercategoryHomEquiv p A f
  let b := fatUndercategoryHomEquiv (k ≫ p) B (g ≫ pullback.fst _ _)
  let c := fatUndercategoryHomEquiv (p ≫ q) B (g ≫ pullback.snd _ _)
  have hfst : f ≫ fatUndercategoryChange (r := k ≫ p) p k (𝟙 X) (by simp) =
      j ≫ (g ≫ pullback.fst _ _) := by
    rw [← fatUndercategoryRelativeComparison_fst (q := q), ← Category.assoc, sq.w,
      Category.assoc]
  have hsnd : f ≫ fatUndercategoryChange (r := p ≫ q) p (𝟙 L) q (by simp) =
      j ≫ (g ≫ pullback.snd _ _) := by
    rw [← fatUndercategoryRelativeComparison_snd (i := k), ← Category.assoc, sq.w,
      Category.assoc]
  have hbase :
      (g ≫ pullback.fst _ _) ≫
        fatUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 K) q (by simp) =
      (g ≫ pullback.snd _ _) ≫
        fatUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 Y) (by simp) := by
    rw [Category.assoc g, Category.assoc g]
    exact congrArg (g ≫ ·) pullback.condition
  have agree : fatJoin.map k (𝟙 A) ≫ a.val = fatJoin.map (𝟙 K) j ≫ b.val := by
    have hLeg := congrArg (fun z ↦ (fatUndercategoryHomEquiv (k ≫ p) A z).val) hfst
    rw [fatUndercategoryHomEquiv_change, fatUndercategoryHomEquiv_naturality,
      Category.comp_id] at hLeg
    exact hLeg
  have ha : fatJoin.map (𝟙 L) j ≫ c.val = a.val ≫ q := by
    have hLeg := congrArg (fun z ↦ (fatUndercategoryHomEquiv (p ≫ q) A z).val) hsnd
    rw [fatUndercategoryHomEquiv_change, fatUndercategoryHomEquiv_naturality, fatJoin.map_id,
      Category.id_comp] at hLeg
    exact hLeg.symm
  have hb : fatJoin.map k (𝟙 B) ≫ c.val = b.val ≫ q := by
    have hLeg := congrArg (fun z ↦ (fatUndercategoryHomEquiv (k ≫ p ≫ q) B z).val) hbase
    simpa only [fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
      Category.comp_id, b, c] using hLeg.symm
  let d := po.desc a.val b.val agree
  have hw : d ≫ q = v ≫ c.val := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ← Category.assoc, hs, ha]
    · rw [← Category.assoc, po.inr_desc, ← Category.assoc, ht, hb]
  let ambient : CommSq d v q c.val := ⟨hw⟩
  let : ambient.HasLift := h.sq_hasLift ambient
  let l := ambient.lift
  have hl : fatJoin.map (𝟙 L) j ≫ l = a.val := by
    rw [← hs, Category.assoc, ambient.fac_left]
    exact po.inl_desc _ _ _
  have hr : fatJoin.map k (𝟙 B) ≫ l = b.val := by
    rw [← ht, Category.assoc, ambient.fac_left]
    exact po.inr_desc _ _ _
  have hp : fatJoinInl L B ≫ l = p := by
    have hincl := fatJoin.inl_map (𝟙 L) j
    rw [Category.id_comp] at hincl
    rw [← hincl, Category.assoc, hl]
    exact a.property
  let m := (fatUndercategoryHomEquiv p B).symm ⟨l, hp⟩
  have hm : (fatUndercategoryHomEquiv p B m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (fatUndercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_naturality, hm]
    exact hl
  · apply pullback.hom_ext
    · rw [Category.assoc, fatUndercategoryRelativeComparison_fst]
      apply (fatUndercategoryHomEquiv (k ≫ p) B).injective
      apply Subtype.ext
      rw [fatUndercategoryHomEquiv_change, hm, Category.comp_id]
      exact hr
    · rw [Category.assoc, fatUndercategoryRelativeComparison_snd]
      apply (fatUndercategoryHomEquiv (p ≫ q) B).injective
      apply Subtype.ext
      rw [fatUndercategoryHomEquiv_change, hm, fatJoin.map_id, Category.id_comp]
      exact ambient.fac_right

end Lifting

section PushoutMap

/-- The two fat joins of a pair of maps with identities commute. -/
@[reassoc]
theorem fatJoin_map_comm {K₀ K A B : SSet.{u}} (i : K₀ ⟶ K) (j : A ⟶ B) :
    fatJoin.map i (𝟙 A) ≫ fatJoin.map (𝟙 K) j = fatJoin.map (𝟙 K₀) j ≫ fatJoin.map i (𝟙 B) := by
  rw [← fatJoin.map_comp, ← fatJoin.map_comp, Category.comp_id, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- The images of `X ⋄ B` and `A ⋄ Y` in `X ⋄ Y` meet in the image of `A ⋄ B`. -/
theorem fatJoin_range_inf {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y) :
    Subcomplex.range (fatJoin.map k (𝟙 Y)) ⊓ Subcomplex.range (fatJoin.map (𝟙 X) j) =
      Subcomplex.range (fatJoin.map k j) := by
  apply le_antisymm
  · rintro n z ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have h := congrArg (code X Y n) hb
    rw [code_map, code_map] at h
    obtain ⟨ca, hca⟩ : ∃ ca, code A Y n a = ca := ⟨_, rfl⟩
    obtain ⟨cb, hcb⟩ : ∃ cb, code X B n b = cb := ⟨_, rfl⟩
    have ha := decode_code a
    rw [hca] at ha h
    rw [hcb] at h
    subst ha
    rcases ca with x | y | c
    · exact ⟨(fatJoinInl A B).app n x, (app_apply_of_eq (fatJoin.inl_map k j) x).trans
        (app_apply_of_eq (fatJoin.inl_map k (𝟙 Y)) x).symm⟩
    · rcases cb with x' | y' | c'
      · cases h
      · have hy : (𝟙 Y : Y ⟶ Y).app n y = j.app n y' := by
          simpa only [Sum.map_inr, Sum.map_inl, Sum.inr.injEq, Sum.inl.injEq] using h.symm
        exact ⟨(fatJoinInr A B).app n y', (app_apply_of_eq (fatJoin.inr_map k j) y').trans
          (hy ▸ (app_apply_of_eq (fatJoin.inr_map k (𝟙 Y)) y).symm)⟩
      · cases h
    · rcases cb with x' | y' | c'
      · cases h
      · cases h
      · have hc : ((k ⊗ₘ 𝟙 Y) ▷ Δ[1]).app n c = ((𝟙 X ⊗ₘ j) ▷ Δ[1]).app n c' := by
          simpa only [Sum.map_inr, Sum.inr.injEq] using h.symm
        refine ⟨(fatJoinCylinder A B).app n ((c.1.1, c'.1.2), c.2),
          (app_apply_of_eq (fatJoin.cylinder_map k j) _).trans
            (Eq.trans ?_ (app_apply_of_eq (fatJoin.cylinder_map k (𝟙 Y)) c).symm)⟩
        have h₂ := congrArg (fun w : ((X ⊗ Y) ⊗ Δ[1] : SSet.{u}).obj n ↦ w.1.2) hc
        change (fatJoinCylinder X Y).app n ((k.app n c.1.1, j.app n c'.1.2), c.2) =
          (fatJoinCylinder X Y).app n ((k.app n c.1.1, (𝟙 Y : Y ⟶ Y).app n c.1.2), c.2)
        rw [show (𝟙 Y : Y ⟶ Y).app n c.1.2 = j.app n c'.1.2 from h₂]
  · rintro n z ⟨w, rfl⟩
    refine ⟨⟨(fatJoin.map (𝟙 A) j).app n w, ?_⟩, ⟨(fatJoin.map k (𝟙 B)).app n w, ?_⟩⟩
    · exact app_apply_of_eq (show fatJoin.map (𝟙 A) j ≫ fatJoin.map k (𝟙 Y) =
        𝟙 _ ≫ fatJoin.map k j by rw [← fatJoin.map_comp]; simp) w
    · exact app_apply_of_eq (show fatJoin.map k (𝟙 B) ≫ fatJoin.map (𝟙 X) j =
        𝟙 _ ≫ fatJoin.map k j by rw [← fatJoin.map_comp]; simp) w

/-- The map `(K ⋄ A) ⨿_{K₀ ⋄ A} (K₀ ⋄ B) ⟶ K ⋄ B` in the proof of HTT Proposition 4.2.1.6. -/
abbrev fatJoinPushoutMap {K₀ K A B : SSet.{u}} (i : K₀ ⟶ K) (j : A ⟶ B) :
    pushout (fatJoin.map i (𝟙 A)) (fatJoin.map (𝟙 K₀) j) ⟶ fatJoin K B :=
  pushout.desc (fatJoin.map (𝟙 K) j) (fatJoin.map i (𝟙 B)) (fatJoin_map_comm i j)

/-- For monomorphisms `i` and `j`, the map out of the fat joined pushout is a monomorphism. -/
instance mono_fatJoinPushoutMap {K₀ K A B : SSet.{u}} (i : K₀ ⟶ K) [Mono i] (j : A ⟶ B)
    [Mono j] : Mono (fatJoinPushoutMap i j) := by
  let f := fatJoin.map i (𝟙 A)
  let g := fatJoin.map (𝟙 K₀) j
  let a := fatJoin.map (𝟙 K) j
  let b := fatJoin.map i (𝟙 B)
  let W := Subcomplex.range a ⊔ Subcomplex.range b
  have hfa : f ≫ a = fatJoin.map i j := by
    simp only [f, a, ← fatJoin.map_comp, Category.comp_id, Category.id_comp]
  have : Mono (f ≫ a) := by rw [hfa]; infer_instance
  have hp : IsPushout f g (W.lift a le_sup_left) (W.lift b le_sup_right) :=
    Subcomplex.isPushout_of_range_sup_inf ⟨fatJoin_map_comm i j⟩ rfl (by
      rw [hfa, inf_comm]
      exact fatJoin_range_inf i j)
  let e := (IsPushout.of_hasPushout f g).isoIsPushout _ _ hp
  have he : fatJoinPushoutMap i j = e.hom ≫ W.ι := by
    apply pushout.hom_ext
    · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, Subcomplex.lift_ι, pushout.inl_desc]
    · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, Subcomplex.lift_ι, pushout.inr_desc]
  rw [he]
  infer_instance

/-- For a monomorphism `i` and a left anodyne `j`, the map out of the fat joined pushout is a
categorical equivalence. Proposition 4.2.1.2 and left properness compare it with the map out
of the joined pushout, which is inner anodyne by HTT Lemma 2.1.2.3. -/
theorem categoricalEquivalences_fatJoinPushoutMap {K₀ K A B : SSet.{u}} (i : K₀ ⟶ K) [Mono i]
    (j : A ⟶ B) (hj : leftAnodyneExtensions j) :
    categoricalEquivalences (fatJoinPushoutMap i j) := by
  let f' := simplicialJoinBifunctor.map (i ×ₘ 𝟙 A)
  let g' := simplicialJoinBifunctor.map (𝟙 K₀ ×ₘ j)
  have : Mono f' := simplicialJoin_map_mono i (𝟙 A)
  have eb := fatJoinComparison_naturality i (𝟙 A)
  have ec := fatJoinComparison_naturality (𝟙 K₀) j
  have hm := categoricalEquivalences_pushout_map_of_mono_left _ _ f' g' _ _ _ eb ec
    (categoricalEquivalences_fatJoinComparison K₀ A)
    (categoricalEquivalences_fatJoinComparison K A)
    (categoricalEquivalences_fatJoinComparison K₀ B)
  have w : f' ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ j) =
      g' ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) := by
    simp only [f', g', ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  let v := pushout.desc _ _ w
  have hv := innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne j hj i
    (IsPushout.of_hasPushout f' g') (pushout.inl_desc _ _ w) (pushout.inr_desc _ _ w)
  have hcomp : fatJoinPushoutMap i j ≫ fatJoinComparison K B =
      pushout.map _ _ f' g' _ _ _ eb ec ≫ v := by
    apply pushout.hom_ext
    · simp [v, fatJoinComparison_naturality]
    · simp [v, fatJoinComparison_naturality]
  refine categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_fatJoinComparison K B) ?_
  rw [hcomp]
  exact categoricalEquivalences.comp_mem _ _ hm hv.categoricalEquivalence

/-- For a monomorphism `i` and a left anodyne monomorphism `j`, the map out of the fat joined
pushout is categorical anodyne. -/
theorem categoricalAnodyneExtensions_fatJoinPushoutMap {K₀ K A B : SSet.{u}} (i : K₀ ⟶ K)
    [Mono i] (j : A ⟶ B) [Mono j]
    (hj : leftAnodyneExtensions j) :
    categoricalAnodyneExtensions (fatJoinPushoutMap i j) :=
  ⟨mono_fatJoinPushoutMap i j, categoricalEquivalences_fatJoinPushoutMap i j hj⟩

end PushoutMap

section Fibration

/-- **HTT Proposition 4.2.1.6.** For a monomorphism `i : K₀ ⟶ K`, a diagram `p : K ⟶ X` and a
categorical fibration `q : X ⟶ S`, the map `X^{p/} ⟶ X^{p₀/} ×_{S^{r₀/}} S^{r/}` is a left
fibration. Here `p₀ = i ≫ p`, `r = p ≫ q` and `r₀ = i ≫ r`. -/
theorem isLeftFibration_fatUndercategoryRelativeComparison {K₀ K X S : SSet.{u}}
    (i : K₀ ⟶ K) [Mono i] (p : K ⟶ X) (q : X ⟶ S) (hq : categoricalFibrations q) :
    IsLeftFibration (fatUndercategoryRelativeComparison i p q) := by
  intro n k hk
  let j := (horn (n + 1) k).ι
  have hj : leftAnodyneExtensions j := fun _ _ _ hp ↦ hp _ (leftHornInclusions.intro k hk)
  exact relativeFatUndercategory_lift j i p q (IsPushout.of_hasPushout _ _)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
    (hq _ (categoricalAnodyneExtensions_fatJoinPushoutMap i j hj))

/-- **HTT Proposition 4.2.1.6** with the printed hypothesis: `q` has the right lifting property
against every monomorphism that is a categorical equivalence in the sense of HTT Definition
1.1.5.14. -/
theorem isLeftFibration_fatUndercategoryRelativeComparison_of_hasLiftingProperty
    {K₀ K X S : SSet.{u}} (i : K₀ ⟶ K) [Mono i] (p : K ⟶ X) (q : X ⟶ S)
    (hq : ∀ ⦃A B : SSet.{u}⦄ (v : A ⟶ B) [Mono v],
      SimplicialMap.IsCategoricalEquivalence v → HasLiftingProperty v q) :
    IsLeftFibration (fatUndercategoryRelativeComparison i p q) :=
  isLeftFibration_fatUndercategoryRelativeComparison i p q fun _ _ v hv ↦
    have : Mono v := hv.1
    hq v (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences v hv.2)


/-- With an initial diagram shape, the projection `C^{p/} ⟶ C` is an isomorphism. -/
theorem isIso_fatUndercategoryProjection_of_isInitial {K C : SSet.{u}} (hK : IsInitial K)
    (p : K ⟶ C) : IsIso (fatUndercategoryProjection p) := by
  have := isIso_fatJoinInr_of_isInitial hK C
  let f : C ⟶ fatUndercategory p :=
    (fatUndercategoryHomEquiv p C).symm ⟨inv (fatJoinInr K C), hK.hom_ext _ _⟩
  have hinv : f ≫ fatUndercategoryProjection p = 𝟙 C := by
    rw [fatUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact IsIso.hom_inv_id _
  refine ⟨⟨f, ?_, hinv⟩⟩
  let Z := fatUndercategory p
  have := isIso_fatJoinInr_of_isInitial hK Z
  apply (fatUndercategoryHomEquiv p Z).injective
  apply Subtype.ext
  apply (cancel_epi (fatJoinInr K Z)).1
  rw [← fatUndercategoryProjection_homEquiv, ← fatUndercategoryProjection_homEquiv,
    Category.assoc, hinv, Category.comp_id, Category.id_comp]

private def isTerminal_fatUndercategory_of_terminal {K : SSet.{u}} (p : K ⟶ ⊤_ SSet.{u}) :
    IsTerminal (fatUndercategory p) := by
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (fatUndercategoryHomEquiv p T).symm
      ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) fun T z ↦ ?_
  apply (fatUndercategoryHomEquiv p T).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact terminalIsTerminal.hom_ext _ _

private theorem isIso_terminalRelativeFatUndercategoryFst {A B C : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ C) :
    IsIso (pullback.fst
      (fatUndercategoryChange (r := k ≫ p ≫ terminal.from C) (k ≫ p) (𝟙 A) (terminal.from C)
        (by simp))
      (fatUndercategoryChange (r := k ≫ p ≫ terminal.from C) (p ≫ terminal.from C) k (𝟙 _)
        (by simp))) := by
  let q := terminal.from C
  let r := fatUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 _) (by simp)
  let : IsIso r := isIso_of_isTerminal
    (isTerminal_fatUndercategory_of_terminal (p ≫ q))
    (isTerminal_fatUndercategory_of_terminal (k ≫ p ≫ q)) r
  change IsIso (pullback.fst _ r)
  infer_instance

/-- The projection `C^{p/} ⟶ C` from the fat undercategory of a diagram in a quasicategory is a
left fibration: the case of HTT Proposition 4.2.1.6 with `K₀` empty and `S` a point. -/
theorem isLeftFibration_fatUndercategoryProjection {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) : IsLeftFibration (fatUndercategoryProjection p) := by
  let k := (⊥ : K.Subcomplex).ι
  let q := terminal.from C
  let post := fatUndercategoryProjection (k ≫ p)
  let : Mono k := inferInstanceAs (Mono (⊥ : K.Subcomplex).ι)
  let : IsIso post :=
    isIso_fatUndercategoryProjection_of_isInitial Subcomplex.isInitialBot (k ≫ p)
  let : IsIso (pullback.fst
      (fatUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 _) q (by simp))
      (fatUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 _) (by simp))) :=
    isIso_terminalRelativeFatUndercategoryFst k p
  intro n i hi
  let j := (horn (n + 1) i).ι
  let : HasLiftingProperty j (fatUndercategoryRelativeComparison k p q) :=
    isLeftFibration_fatUndercategoryRelativeComparison k p q
      ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance) n i hi
  have h := (fatUndercategoryChange_projection (r := k ≫ p) p k (𝟙 C) (by simp)).trans
    (Category.comp_id _)
  rw [← fatUndercategoryRelativeComparison_fst k p q] at h
  rw [← h]
  change HasLiftingProperty j ((fatUndercategoryRelativeComparison k p q ≫
      pullback.fst _ _) ≫ post)
  infer_instance

/-- The fat undercategory of a diagram in a quasicategory is a quasicategory. -/
theorem quasicategory_fatUndercategory {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    (fatUndercategory p).Quasicategory := by
  have h := isLeftFibration_fatUndercategoryProjection p
  let : SSet.InnerFibration (fatUndercategoryProjection p) :=
    ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ h _ i hi⟩
  exact SSet.quasicategory_of_innerFibration (fatUndercategoryProjection p)

end Fibration

end

end HigherToposTheory
