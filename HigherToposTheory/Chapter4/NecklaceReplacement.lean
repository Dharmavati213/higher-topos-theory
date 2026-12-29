/-
`HigherToposTheory.innerReplacement` and `HigherToposTheory.innerReplacementUnit` follow the
construction of `SSet.quasicategoryReplacement` and `SSet.quasicategoryReplacementUnit` in
LeanFormalizations/Quasicategories/QuasicategoryReplacement.lean at
196e5d653bad65d020346d2adf1568ccaca0bd6b: the middle object and the first map of the shared
functorial inner factorization, composed with a functor into arrows.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.CategoricalIntervals
public import HigherToposTheory.Chapter4.NecklaceRightMapping
public import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# HHR Proposition 6.9 by functorial inner replacement

This module proves Proposition 6.9 of Hebestreit, Heuts and Ruit, *A short proof of the
straightening theorem* (arXiv:2111.00069), for an arbitrary family of shapes subject to explicit
hypotheses. For a quasicategory `S` with vertices `s` and `t`, the forgetful functor
`necklaceRightForget real S s t : Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}` of
`HigherToposTheory.Chapter4.NecklaceRightMapping`, `(NL ⟶ Iⁿ ⟶ S) ↦ (NL ⟶ S)`, is a weak
homotopy equivalence on nerves (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget`).
It is unit U5d of the HHR §6 route to HTT Proposition 2.2.4.1 and is not a statement of HTT.

**The proof is not the source's proof.** HHR compare both categories with the large category
`G/S_{s,t}` of categorical intervals over `S`. They show that `Nec/S_{s,t} ⥤ G/S_{s,t}` is a weak
homotopy equivalence (Lemma 6.12(a)), and that `I•/S_{s,t} ⥤ G/S_{s,t}` is one (Proposition 6.13).
The latter uses a Reedy fibrant replacement of the cosimplicial object `I•`, Hirschhorn's
Proposition 17.1.6 and the passage to fibrant intervals (Lemma 6.14). None of this is available in
the Book. Here the large category is replaced by a small category `𝒢` of codes, and fibrant
replacement by functorial inner replacement.

## The generic replacement lemma

Let `R` be an endofunctor of `Over B`, for an object `B` of any category, with a natural
transformation `η : 𝟭 ⟶ R`. The codes `(k, c)` with `c : Code` and `base : Code → Over B` index
the iterates `R^{k + 1}(base c)`; they form the small full subcategory `ReplacementCodes R base`
of `Over B`, closed under `R`. Let `I : C ⥤ 𝒟` be a functor from a small category, and suppose
that every costructured arrow `z : I c ⟶ B` has a code `code z` with `base (code z) ≅ z`. The
replacement functor `replacementFunctor : CostructuredArrow I B ⥤ 𝒢` sends `z` to `R z`.

`simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor`: if `CostructuredArrow I X` has
a weakly contractible nerve for every coded iterate `X`, the replacement functor is a weak
homotopy equivalence on nerves. The functor `F = CostructuredArrow I (−)` on `𝒢` has the total
category `∫_𝒢 F`, which Mathlib models as the comma category `ReplacementTotal`. It has two
projections.

* `π₁ : ∫_𝒢 F ⥤ 𝒢` is a weak homotopy equivalence because its fibres are weakly contractible
  (`simplicialGeometricWeakEquivalences_nerveMap_commaSnd`, from the fibre criterion
  `simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget`).
* `π₂ : ∫_𝒢 F ⥤ CostructuredArrow I B` composes with the structure maps to `B`. Its section
  `s` sends `z` to the code of `R z` with the map `η : z ⟶ R z`. Then `s ⋙ π₂` is isomorphic
  to the identity. The shift `Ψ (X, x) = (R X, η ∘ x)` receives natural transformations from
  the identity (by `η`) and from `π₂ ⋙ s` (by `R` of the map `x` over `B`). The zigzag lemma
  `toKanHomotopyCategory_map_nerveMap_eq_of_zigzag` makes `N(s)` and `N(π₂)` mutually inverse
  in the homotopy category of Kan complexes, with no hypothesis on the fibres.

The replacement functor is `s ⋙ π₁`.

## Inner replacement

`innerReplacement S s t` is the endofunctor of `PtdOver S s t` given by the functorial
factorization of the structure map `X ⟶ S` into an inner anodyne map followed by an inner
fibration (Mathlib's `functorialFactorizationData` for the shared instance
`SSet.hasFunctorialFactorization_innerAnodyne_innerFibration`). Its unit `X ⟶ R X` is inner
anodyne, so `R` preserves categorical intervals (`IsCategoricalInterval.map`). Its structure map
`R X ⟶ S` is an inner fibration, so `R X` is a quasicategory when `S` is.

## The codes and the assembly

The codes `NecklaceCode real S s t` are the shaped objects `real a ⟶ (S, s, t)` and the doubly
pointed maps `Iⁿ ⟶ (S, s, t)`. Every coded iterate is obtained by applying `R` at least once.
This matters: `Δ/Hom^R_X(0, 1)` need not be weakly contractible for a categorical interval `X`
that is not a quasicategory. For example, the horn `Λ²₁` is a categorical interval at its outer
vertices, since its inclusion into `Δ[2]` is inner anodyne, but it has no edge from `0` to `2`,
so its right mapping space and `Δ/Hom^R` are empty. For quasicategories, such as the inner
replacements, it is weakly contractible
(`IsCategoricalInterval.isWeaklyContractible_nerve_categoryOfSimplices`).

Shaped objects and simplices of `Hom^R_S(s, t)` are costructured arrows of the inclusion of the
shapes and of the cosimplicial interval `rightMappingIntervalFunctor`, by the equivalences
`shapedOverToCostructuredArrow` and `rightMappingSimplexFunctor`. The generic lemma then gives
two weak homotopy equivalences into the code category `𝒢 = NecklaceReplacementCodes real S s t`:
`necklaceReplacement : Nec/S_{s,t} ⥤ 𝒢` and `intervalReplacement : Δ/Hom^R_S(s, t) ⥤ 𝒢`.
Inner replacement of the maps `NL ⟶ Iⁿ` over `S` is a natural transformation
`necklaceReplacementSquare` from `necklaceRightForget ⋙ necklaceReplacement` to
`necklaceRightProjection ⋙ intervalReplacement`; this is HHR's transformation between the two
composites of their square, after replacement. Lemma 6.12(b)
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection`) and two-out-of-three in
the homotopy category of Kan complexes finish the proof.

## Hypotheses on the shapes

* `hreal`: every shape is a categorical interval. It is needed because `Δ/Hom^R` must be
  contractible over the replaced shapes, which lie in `𝒢`.
* `hNec`: the shaped objects over every quasicategory that is a categorical interval have a
  weakly contractible nerve. It is needed over the codes of `𝒢`, which are such quasicategories.
* `hfib`: the shaped objects over each `Iⁿ` have a weakly contractible nerve, the hypothesis of
  Lemma 6.12(b). For `n ≥ 1` the interval `Iⁿ` is not a quasicategory: its `Hom^R(0, 1)` is
  `Δ[n]`, which is not a Kan complex. So `hNec` says nothing about `Iⁿ`, and `hfib` is a
  hypothesis independent of `hNec`.

## The two shape families

`HigherToposTheory.Chapter4.IntervalNecklaceReplacement` specializes the proposition.

* For the family `intervalShape` of the intervals `Iⁿ` all three hypotheses hold, so the
  proposition holds unconditionally
  (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape`).
  `HigherToposTheory.Chapter4.IntervalMappingSpaces` identifies the doubly pointed maps
  `Iᵐ ⟶ Iⁿ` with the maps `Δ[m] ⟶ Δ[n]`, hence `ShapedOver intervalShape X` with
  `Δ/Hom^R_X(0, 1)`; this gives `hNec`. Over `Iⁿ` the identity is a terminal shaped object,
  which gives `hfib`. For the intervals the conclusion is elementary and holds for every
  simplicial set
  (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape'`), so this
  case only shows that the three hypotheses can all be met.
* For the family `necklaceShape` of genuine necklaces, `hreal` holds:
  `HigherToposTheory.Chapter4.Necklaces` proves that the inclusion
  `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ] ⟶ Δ[n₀ + ⋯ + nₖ]` is inner anodyne, the first half of the proof of HHR
  Lemma 6.11, so every necklace is a categorical interval (`isCategoricalInterval_necklaceShape`).
  `simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape` keeps `hNec`
  and `hfib` as hypotheses. Both need unit U4, the Dugger–Spivak comparison of `N(Nec/X_{a,b})`
  with `C[X](a, b)` (HHR Remark 6.8), which is not proved here.
  `simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom` takes that
  input in the form of U4's corollary and derives both hypotheses from it.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet LeanFormalizations
open scoped Simplicial
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Iterated replacement codes -/

section Codes

variable {𝒟 : Type*} [Category.{u} 𝒟] {B : 𝒟} (R : Over B ⥤ Over B)

/-- The iterates `R^{k + 1} X` of an endofunctor `R` of `Over B`, indexed so that `k = 0` gives
`R X`. Applying `R` to the `k`-th iterate gives the `(k + 1)`-st by definition. -/
abbrev replacementIter (X : Over B) (k : ℕ) : Over B :=
  Nat.rec (R.obj X) (fun _ Y ↦ R.obj Y) k

variable {Code : Type u} (base : Code → Over B)

/-- The small category of replacement codes. A code `(k, c)` stands for the iterate
`R^{k + 1}(base c)`, and the morphisms are all maps over `B`. Its objects and morphisms lie in
`Type u`. Every object is in the image of `R`, and the category is closed under `R`
(`ReplacementCodes.succ`). -/
abbrev ReplacementCodes : Type u :=
  InducedCategory (Over B) (fun g : ℕ × Code ↦ replacementIter R (base g.2) g.1)

namespace ReplacementCodes

variable {R base}

/-- The object `R^{k + 1}(base c)` of `Over B` coded by `(k, c)`. -/
abbrev obj (g : ReplacementCodes R base) : Over B :=
  replacementIter R (base g.2) g.1

variable (R base)

/-- The underlying objects of `𝒟` of the replacement codes. -/
abbrev toBase : ReplacementCodes R base ⥤ 𝒟 :=
  inducedFunctor _ ⋙ Over.forget B

/-- The endofunctor `R` restricted to the codes: `(k, c) ↦ (k + 1, c)`. -/
@[expose, reducible]
def succ : ReplacementCodes R base ⥤ ReplacementCodes R base where
  obj g := (g.1 + 1, g.2)
  map f := InducedCategory.homMk (R.map f.hom)
  map_id g := InducedCategory.hom_ext (R.map_id (obj g))
  map_comp f g := InducedCategory.hom_ext (R.map_comp f.hom g.hom)

/-- The code of `R` applied to `(k, c)` is `(k + 1, c)`. -/
theorem obj_succ_obj (g : ReplacementCodes R base) : ((succ R base).obj g).obj = R.obj g.obj :=
  rfl

end ReplacementCodes

end Codes

/-! ### The generic replacement lemma -/

section Generic

variable {𝒟 : Type*} [Category.{u} 𝒟] {B : 𝒟} (R : Over B ⥤ Over B) (η : 𝟭 (Over B) ⟶ R)
  {Code : Type u} (base : Code → Over B) {C : Type u} [Category.{u} C] (I : C ⥤ 𝒟)
  (code : CostructuredArrow I B → Code) (e : ∀ z, base (code z) ≅ Over.mk z.hom)

/-- The naturality of a transformation into `R`, on underlying maps. -/
@[reassoc]
private theorem unit_left_naturality {X Y : Over B} (m : X ⟶ Y) :
    (η.app X).left ≫ (R.map m).left = m.left ≫ (η.app Y).left := by
  rw [← Over.comp_left, ← η.naturality m]
  rfl

/-- The map between the coded objects of two costructured arrows, induced by a map of
costructured arrows `ψ : z ⟶ z'` through the identifications `e`. -/
@[expose]
def replacementCodeHom {z z' : CostructuredArrow I B} (ψ : z ⟶ z') :
    base (code z) ⟶ base (code z') :=
  (e z).hom ≫ Over.homMk (U := Over.mk z.hom) (V := Over.mk z'.hom) (I.map ψ.left)
    (CostructuredArrow.w ψ) ≫ (e z').inv

/-- On underlying maps, `replacementCodeHom` is `I ψ` conjugated by the identifications. -/
theorem replacementCodeHom_left {z z' : CostructuredArrow I B} (ψ : z ⟶ z') :
    (replacementCodeHom base I code e ψ).left =
      (e z).hom.left ≫ I.map ψ.left ≫ (e z').inv.left := by
  simp [replacementCodeHom]

/-- `replacementCodeHom` preserves identities. -/
theorem replacementCodeHom_id (z : CostructuredArrow I B) :
    replacementCodeHom base I code e (𝟙 z) = 𝟙 _ := by
  ext
  simp [replacementCodeHom_left]

/-- `replacementCodeHom` preserves composition. -/
theorem replacementCodeHom_comp {z z' z'' : CostructuredArrow I B} (ψ : z ⟶ z') (ψ' : z' ⟶ z'') :
    replacementCodeHom base I code e (ψ ≫ ψ') =
      replacementCodeHom base I code e ψ ≫ replacementCodeHom base I code e ψ' := by
  ext
  simp [replacementCodeHom_left]

/-- **The replacement functor** `Φ : CostructuredArrow I B ⥤ 𝒢`. It sends `z : I c ⟶ B` to the
code `(0, code z)` of `R(base (code z)) ≅ R(I c ⟶ B)`, and a map `ψ` to `R` of the induced map
over `B`. -/
@[expose]
def replacementFunctor : CostructuredArrow I B ⥤ ReplacementCodes R base where
  obj z := (0, code z)
  map ψ := InducedCategory.homMk (R.map (replacementCodeHom base I code e ψ))
  map_id z := InducedCategory.hom_ext (by
    rw [InducedCategory.homMk_hom, replacementCodeHom_id, R.map_id]
    rfl)
  map_comp ψ ψ' := InducedCategory.hom_ext (by
    rw [InducedCategory.homMk_hom, replacementCodeHom_comp, R.map_comp]
    rfl)

/-- The replacement functor sends `z` to the code `(0, code z)`. -/
@[simp]
theorem replacementFunctor_obj (z : CostructuredArrow I B) :
    (replacementFunctor R base I code e).obj z = (0, code z) :=
  rfl

/-- The replacement functor sends a map to `R` of the induced map over `B`. -/
@[simp]
theorem replacementFunctor_map_hom {z z' : CostructuredArrow I B} (ψ : z ⟶ z') :
    ((replacementFunctor R base I code e).map ψ).hom = R.map (replacementCodeHom base I code e ψ) :=
  rfl

/-- The total category `∫_𝒢 F` of the functor `F = CostructuredArrow I (−)` on the codes, as
the comma category of `I` and the underlying objects of the codes. An object is a code `g`
with an object `c` of `C` and a map `I c ⟶ R^{k + 1}(base c')` in `𝒟`. -/
abbrev ReplacementTotal : Type u :=
  Comma I (ReplacementCodes.toBase R base)

/-- The projection `π₂ : ∫_𝒢 F ⥤ CostructuredArrow I B`, which composes with the structure map
of the code to `B`. -/
@[expose]
def replacementTotalProj : ReplacementTotal R base I ⥤ CostructuredArrow I B where
  obj X := CostructuredArrow.mk (X.hom ≫ X.right.obj.hom)
  map {X Y} f := CostructuredArrow.homMk f.left (by
    have hw : I.map f.left ≫ Y.hom = X.hom ≫ f.right.hom.left := f.w
    change I.map f.left ≫ Y.hom ≫ Y.right.obj.hom = X.hom ≫ X.right.obj.hom
    rw [← Category.assoc, hw, Category.assoc, Over.w f.right.hom])

/-- The section `s : CostructuredArrow I B ⥤ ∫_𝒢 F`. It sends `z : I c ⟶ B` to the code
`(0, code z)` with the composite `I c ≅ base (code z) ⟶ R(base (code z))` of `e` and `η`. -/
@[expose]
def replacementSection : CostructuredArrow I B ⥤ ReplacementTotal R base I where
  obj z := ⟨z.left, (0, code z), (e z).inv.left ≫ (η.app (base (code z))).left⟩
  map {z z'} ψ := ⟨ψ.left, (replacementFunctor R base I code e).map ψ, by
    change I.map ψ.left ≫ (e z').inv.left ≫ (η.app (base (code z'))).left =
      ((e z).inv.left ≫ (η.app (base (code z))).left) ≫
        (R.map (replacementCodeHom base I code e ψ)).left
    rw [Category.assoc, unit_left_naturality, replacementCodeHom_left]
    simp⟩
  map_id z := Comma.hom_ext _ _ rfl ((replacementFunctor R base I code e).map_id z)
  map_comp ψ ψ' := Comma.hom_ext _ _ rfl ((replacementFunctor R base I code e).map_comp ψ ψ')

/-- The replacement functor is the section followed by the projection to the codes. -/
theorem replacementSection_comp_snd :
    replacementSection R η base I code e ⋙ Comma.snd _ _ = replacementFunctor R base I code e :=
  rfl

/-- The section followed by the projection `π₂` is the identity, up to the identifications. -/
@[expose]
def replacementSectionProjIso :
    replacementSection R η base I code e ⋙ replacementTotalProj R base I ≅ 𝟭 _ :=
  NatIso.ofComponents (fun z ↦ CostructuredArrow.isoMk (Iso.refl _) (by
    change I.map (𝟙 z.left) ≫ z.hom =
      ((e z).inv.left ≫ (η.app (base (code z))).left) ≫ (R.obj (base (code z))).hom
    rw [Category.assoc, Over.w (η.app (base (code z))), I.map_id, Category.id_comp]
    exact (Over.w (e z).inv).symm)) (fun ψ ↦ by
      ext
      simp [replacementTotalProj, replacementSection])

/-- The shift `Ψ : ∫_𝒢 F ⥤ ∫_𝒢 F`, which applies `R` to the code and `η` to the map. -/
@[expose]
def replacementShift : ReplacementTotal R base I ⥤ ReplacementTotal R base I where
  obj X := ⟨X.left, (ReplacementCodes.succ R base).obj X.right,
    X.hom ≫ (η.app X.right.obj).left⟩
  map {X Y} f := ⟨f.left, (ReplacementCodes.succ R base).map f.right, by
    have hw : I.map f.left ≫ Y.hom = X.hom ≫ f.right.hom.left := f.w
    change I.map f.left ≫ Y.hom ≫ (η.app Y.right.obj).left =
      (X.hom ≫ (η.app X.right.obj).left) ≫ (R.map f.right.hom).left
    rw [← Category.assoc, hw, Category.assoc, Category.assoc, unit_left_naturality]⟩
  map_id X := Comma.hom_ext _ _ rfl ((ReplacementCodes.succ R base).map_id X.right)
  map_comp f g := Comma.hom_ext _ _ rfl ((ReplacementCodes.succ R base).map_comp f.right g.right)

/-- The transformation `𝟭 ⟶ Ψ` with components `η` on the codes and the identity of `C`. -/
@[expose]
def replacementShiftUnit : 𝟭 (ReplacementTotal R base I) ⟶ replacementShift R η base I where
  app X := ⟨𝟙 X.left, InducedCategory.homMk (η.app X.right.obj), by
    change I.map (𝟙 X.left) ≫ X.hom ≫ (η.app X.right.obj).left = X.hom ≫ (η.app X.right.obj).left
    rw [I.map_id, Category.id_comp]⟩
  naturality X Y f := Comma.hom_ext _ _ (by
      change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
      rw [Category.comp_id, Category.id_comp])
    (InducedCategory.hom_ext (η.naturality f.right.hom))

/-- The map `e ≫ x : base (code z) ⟶ X.right.obj` over `B`, for an object `X` of `∫_𝒢 F` with
map `x : I c ⟶ X.right.obj` and `z = π₂ X`: the identification `e z`, followed by `x` as a map
over `B`. It does not involve `R`; its image under `R` is the component of `s ∘ π₂ ⟶ Ψ` at
`X`. -/
@[expose]
def replacementTotalCodeHom (X : ReplacementTotal R base I) :
    base (code ((replacementTotalProj R base I).obj X)) ⟶ X.right.obj :=
  (e _).hom ≫ Over.homMk X.hom rfl

/-- The transformation `s ∘ π₂ ⟶ Ψ` with components `R(e ≫ x)` on the codes and the identity
of `C`. -/
@[expose]
def replacementSectionToShift :
    replacementTotalProj R base I ⋙ replacementSection R η base I code e ⟶
      replacementShift R η base I where
  app X := ⟨𝟙 X.left, InducedCategory.homMk (R.map (replacementTotalCodeHom R base I code e X)), by
    change I.map (𝟙 X.left) ≫ X.hom ≫ (η.app X.right.obj).left =
      ((e _).inv.left ≫ (η.app _).left) ≫ (R.map (replacementTotalCodeHom R base I code e X)).left
    rw [Category.assoc, unit_left_naturality, replacementTotalCodeHom]
    simp
    rfl⟩
  naturality X Y f := Comma.hom_ext _ _ (by
      change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
      rw [Category.comp_id, Category.id_comp])
    (InducedCategory.hom_ext (by
      change R.map (replacementCodeHom base I code e _) ≫
          R.map (replacementTotalCodeHom R base I code e Y) =
        R.map (replacementTotalCodeHom R base I code e X) ≫ R.map f.right.hom
      rw [← R.map_comp, ← R.map_comp]
      congr 1
      ext
      have hw : I.map f.left ≫ Y.hom = X.hom ≫ f.right.hom.left := f.w
      simp only [Over.comp_left, replacementCodeHom_left, replacementTotalCodeHom,
        Category.assoc, Over.inv_left_hom_left_assoc]
      exact congrArg ((e _).hom.left ≫ ·) hw))

/-- In the homotopy category of Kan complexes, the nerve of the section `s` is inverse to the
nerve of the projection `π₂`: `s ⋙ π₂` is isomorphic to the identity, and `π₂ ⋙ s` is joined to
the identity by the zigzag `𝟭 ⟶ Ψ ⟵ π₂ ⋙ s` of the shift `Ψ`. -/
theorem toKanHomotopyCategory_map_nerveMap_replacementSection_comp :
    toKanHomotopyCategory.map (nerveMap (replacementSection R η base I code e)) ≫
        toKanHomotopyCategory.map (nerveMap (replacementTotalProj R base I)) = 𝟙 _ ∧
      toKanHomotopyCategory.map (nerveMap (replacementTotalProj R base I)) ≫
        toKanHomotopyCategory.map (nerveMap (replacementSection R η base I code e)) = 𝟙 _ := by
  constructor
  · rw [← Functor.map_comp]
    exact (toKanHomotopyCategory_map_nerveMap_eq_of_zigzag
      (Zigzag.of_hom (replacementSectionProjIso R η base I code e).hom)).trans
        (CategoryTheory.Functor.map_id _ _)
  · rw [← Functor.map_comp]
    exact (toKanHomotopyCategory_map_nerveMap_eq_of_zigzag
      ((Zigzag.of_hom (replacementShiftUnit R η base I)).trans
        (Zigzag.of_inv (replacementSectionToShift R η base I code e)))).symm.trans
          (CategoryTheory.Functor.map_id _ _)

/-- The section `s : CostructuredArrow I B ⥤ ∫_𝒢 F` is a weak homotopy equivalence on nerves,
with no hypothesis on the fibres. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_replacementSection :
    simplicialGeometricWeakEquivalences (nerveMap (replacementSection R η base I code e)) := by
  obtain ⟨hsp, hps⟩ := toKanHomotopyCategory_map_nerveMap_replacementSection_comp R η base I code e
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 ⟨_, hsp, hps⟩

-- `η` and the coding do not occur in the statement, but the section built from them is the
-- homotopy inverse.
include η code e in
/-- The projection `π₂ : ∫_𝒢 F ⥤ CostructuredArrow I B` is a weak homotopy equivalence on nerves,
with no hypothesis on the fibres: the section `s` is its inverse in the homotopy category. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_replacementTotalProj :
    simplicialGeometricWeakEquivalences (nerveMap (replacementTotalProj R base I)) := by
  obtain ⟨hsp, hps⟩ := toKanHomotopyCategory_map_nerveMap_replacementSection_comp R η base I code e
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 ⟨_, hps, hsp⟩

/-- The projection `π₁ : ∫_𝒢 F ⥤ 𝒢` to the codes is a weak homotopy equivalence on nerves if
every fibre `CostructuredArrow I X`, for `X` a coded iterate, has a weakly contractible nerve. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_replacementTotalSnd
    (h : ∀ g : ReplacementCodes R base,
      IsWeaklyContractible (nerve (CostructuredArrow I g.obj.left))) :
    simplicialGeometricWeakEquivalences (nerveMap (Comma.snd I (ReplacementCodes.toBase R base))) :=
  simplicialGeometricWeakEquivalences_nerveMap_commaSnd I _ h

-- `η` does not occur in the statement, but the statement is false without it.
-- For `𝒟 = Type`, `I` a point, `B = {1, 2}` and `R` constant at `{1}`, `𝒢` and the fibres are
-- contractible, but `CostructuredArrow I B` is two points.
include η in
/-- **The generic replacement lemma.** Let `R` be an endofunctor of `Over B` with a natural
transformation `η : 𝟭 ⟶ R`, and let `I : C ⥤ 𝒟` be a functor from a small category. Suppose that
the costructured arrows `CostructuredArrow I B` are coded by `code`, with identifications
`e z : base (code z) ≅ (z : I c ⟶ B)`. If `CostructuredArrow I X` has a weakly contractible nerve
for every coded iterate `X = R^{k + 1}(base c)`, then the replacement functor
`CostructuredArrow I B ⥤ ReplacementCodes R base`, `z ↦ R z`, is a weak homotopy equivalence on
nerves.

The replacement functor is the section `s` followed by the projection `π₁ : ∫_𝒢 F ⥤ 𝒢` of the
total category (`replacementSection_comp_snd`). Both are weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor
    (h : ∀ g : ReplacementCodes R base,
      IsWeaklyContractible (nerve (CostructuredArrow I g.obj.left))) :
    simplicialGeometricWeakEquivalences (nerveMap (replacementFunctor R base I code e)) := by
  have hs := simplicialGeometricWeakEquivalences_nerveMap_replacementSection R η base I code e
  have h₁ := simplicialGeometricWeakEquivalences_nerveMap_replacementTotalSnd R base I h
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hs h₁ ⊢
  rw [← replacementSection_comp_snd R η base I code e]
  change IsIso (toKanHomotopyCategory.map
    (nerveMap (replacementSection R η base I code e) ≫ nerveMap (Comma.snd _ _)))
  rw [Functor.map_comp]
  infer_instance

end Generic

/-! ### Inner replacement over `(S, s, t)` -/

section InnerReplacement

/-- The functorial factorization of maps of simplicial sets into an inner anodyne map followed
by an inner fibration, chosen by Mathlib's `functorialFactorizationData` from the shared
instance `SSet.hasFunctorialFactorization_innerAnodyne_innerFibration`. -/
abbrev innerReplacementData :
    FunctorialFactorizationData innerAnodyneExtensions.{u} innerFibrations.{u} :=
  functorialFactorizationData _ _

variable (S : SSet.{u}) (s t : S _⦋0⦌)

/-- The arrow of simplicial sets underlying a doubly pointed object over `(S, s, t)`, as a
functor. -/
@[expose, simps]
def ptdOverToArrow : PtdOver S s t ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk X.hom.hom
  map {X Y} f := Arrow.homMk f.left.hom (𝟙 S) (by
    change f.left.hom ≫ Y.hom.hom = X.hom.hom ≫ 𝟙 S
    rw [Category.comp_id, ← DoublyPointedSSet.comp_hom, Over.w f])

/-- The vertex `0` of a factorization: the first map sends `0` to a vertex over `s`. -/
theorem innerReplacement_src (X : PtdOver S s t) :
    (innerReplacementData.p.app ((ptdOverToArrow S s t).obj X)).app (op ⦋0⦌)
      ((innerReplacementData.i.app ((ptdOverToArrow S s t).obj X)).app (op ⦋0⦌) X.left.src) =
        s :=
  (congrArg (fun g ↦ g.app (op ⦋0⦌) X.left.src)
    (innerReplacementData.fac_app (f := (ptdOverToArrow S s t).obj X))).trans X.hom.map_src

/-- The vertex `1` of a factorization: the first map sends `1` to a vertex over `t`. -/
theorem innerReplacement_tgt (X : PtdOver S s t) :
    (innerReplacementData.p.app ((ptdOverToArrow S s t).obj X)).app (op ⦋0⦌)
      ((innerReplacementData.i.app ((ptdOverToArrow S s t).obj X)).app (op ⦋0⦌) X.left.tgt) =
        t :=
  (congrArg (fun g ↦ g.app (op ⦋0⦌) X.left.tgt)
    (innerReplacementData.fac_app (f := (ptdOverToArrow S s t).obj X))).trans X.hom.map_tgt

/-- The doubly pointed simplicial set `R X`: the middle object of the inner factorization of
`X ⟶ S`, pointed by the images of the points of `X`. -/
@[expose]
def innerReplacementObj (X : PtdOver S s t) : DoublyPointedSSet.{u} :=
  ⟨innerReplacementData.Z.obj ((ptdOverToArrow S s t).obj X),
    (innerReplacementData.i.app ((ptdOverToArrow S s t).obj X)).app (op ⦋0⦌) X.left.src,
    (innerReplacementData.i.app ((ptdOverToArrow S s t).obj X)).app (op ⦋0⦌) X.left.tgt⟩

/-- The maps of factorizations preserve the vertex `0`. -/
theorem innerReplacement_map_src {X Y : PtdOver S s t} (f : X ⟶ Y) :
    (innerReplacementData.Z.map ((ptdOverToArrow S s t).map f)).app (op ⦋0⦌)
      (innerReplacementObj S s t X).src = (innerReplacementObj S s t Y).src :=
  (congrArg (fun g ↦ g.app (op ⦋0⦌) X.left.src)
    (innerReplacementData.i.naturality ((ptdOverToArrow S s t).map f))).symm.trans
      (congrArg ((innerReplacementData.i.app ((ptdOverToArrow S s t).obj Y)).app (op ⦋0⦌))
        f.left.map_src)

/-- The maps of factorizations preserve the vertex `1`. -/
theorem innerReplacement_map_tgt {X Y : PtdOver S s t} (f : X ⟶ Y) :
    (innerReplacementData.Z.map ((ptdOverToArrow S s t).map f)).app (op ⦋0⦌)
      (innerReplacementObj S s t X).tgt = (innerReplacementObj S s t Y).tgt :=
  (congrArg (fun g ↦ g.app (op ⦋0⦌) X.left.tgt)
    (innerReplacementData.i.naturality ((ptdOverToArrow S s t).map f))).symm.trans
      (congrArg ((innerReplacementData.i.app ((ptdOverToArrow S s t).obj Y)).app (op ⦋0⦌))
        f.left.map_tgt)

/-- **Inner replacement over `(S, s, t)`.** The functorial factorization of the structure map
`X ⟶ S` of a doubly pointed object into an inner anodyne map `X ⟶ R X` and an inner fibration
`R X ⟶ S`, with `R X` pointed by the images of the points of `X`. HHR use a Joyal fibrant
replacement here (proof of Lemma 6.14); the inner fibration suffices because `S` is a
quasicategory. -/
@[expose]
def innerReplacement : PtdOver S s t ⥤ PtdOver S s t where
  obj X := Over.mk (Y := innerReplacementObj S s t X)
    (DoublyPointedSSet.homMk (innerReplacementData.p.app ((ptdOverToArrow S s t).obj X))
      (innerReplacement_src S s t X) (innerReplacement_tgt S s t X))
  map {X Y} f := Over.homMk
    (DoublyPointedSSet.homMk (innerReplacementData.Z.map ((ptdOverToArrow S s t).map f))
      (innerReplacement_map_src S s t f) (innerReplacement_map_tgt S s t f)) (by
        ext : 1
        exact (innerReplacementData.p.naturality ((ptdOverToArrow S s t).map f)).trans
          (Category.comp_id _))
  map_id X := by
    ext : 2
    exact ((congrArg innerReplacementData.Z.map ((ptdOverToArrow S s t).map_id X)).trans
      (innerReplacementData.Z.map_id _))
  map_comp f g := by
    ext : 2
    exact ((congrArg innerReplacementData.Z.map ((ptdOverToArrow S s t).map_comp f g)).trans
      (innerReplacementData.Z.map_comp _ _))

/-- The underlying doubly pointed simplicial set of `R X`. -/
theorem innerReplacement_obj_left (X : PtdOver S s t) :
    ((innerReplacement S s t).obj X).left = innerReplacementObj S s t X :=
  rfl

/-- **The unit of inner replacement**, the inner anodyne map `X ⟶ R X` over `(S, s, t)`. -/
@[expose]
def innerReplacementUnit : 𝟭 (PtdOver S s t) ⟶ innerReplacement S s t where
  app X := Over.homMk
    (DoublyPointedSSet.homMk (innerReplacementData.i.app ((ptdOverToArrow S s t).obj X)) rfl rfl)
      (by
        ext : 1
        exact innerReplacementData.fac_app)
  naturality X Y f := by
    ext : 2
    exact innerReplacementData.i.naturality ((ptdOverToArrow S s t).map f)

/-- The unit `X ⟶ R X` is inner anodyne. -/
theorem innerAnodyneExtensions_innerReplacementUnit (X : PtdOver S s t) :
    innerAnodyneExtensions ((innerReplacementUnit S s t).app X).left.hom :=
  innerReplacementData.hi _

/-- The structure map `R X ⟶ S` is an inner fibration. -/
theorem innerFibrations_innerReplacement_hom (X : PtdOver S s t) :
    innerFibrations ((innerReplacement S s t).obj X).hom.hom :=
  innerReplacementData.hp _

/-- Over a quasicategory, every inner replacement is a quasicategory. -/
instance quasicategory_innerReplacement [S.Quasicategory] (X : PtdOver S s t) :
    ((innerReplacement S s t).obj X).left.toSSet.Quasicategory :=
  have : InnerFibration ((innerReplacement S s t).obj X).hom.hom :=
    ⟨innerFibrations_innerReplacement_hom S s t X⟩
  quasicategory_of_innerFibration ((innerReplacement S s t).obj X).hom.hom

/-- Inner replacement carries categorical intervals to categorical intervals
(`IsCategoricalInterval.map` along the inner anodyne unit). -/
theorem isCategoricalInterval_innerReplacement {X : PtdOver S s t}
    (h : IsCategoricalInterval X.left.toSSet X.left.src X.left.tgt) :
    IsCategoricalInterval ((innerReplacement S s t).obj X).left.toSSet
      ((innerReplacement S s t).obj X).left.src ((innerReplacement S s t).obj X).left.tgt :=
  h.map (innerAnodyneExtensions_innerReplacementUnit S s t X) rfl rfl

/-- Every iterate `R^{k + 1} X` of inner replacement over a quasicategory is a quasicategory. -/
instance quasicategory_replacementIter_innerReplacement [S.Quasicategory] (X : PtdOver S s t)
    (k : ℕ) : (replacementIter (innerReplacement S s t) X k).left.toSSet.Quasicategory := by
  cases k <;> exact quasicategory_innerReplacement S s t _

/-- The iterates `R^{k + 1} X` of inner replacement of a categorical interval are categorical
intervals. -/
theorem isCategoricalInterval_replacementIter_innerReplacement {X : PtdOver S s t}
    (h : IsCategoricalInterval X.left.toSSet X.left.src X.left.tgt) (k : ℕ) :
    IsCategoricalInterval (replacementIter (innerReplacement S s t) X k).left.toSSet
      (replacementIter (innerReplacement S s t) X k).left.src
      (replacementIter (innerReplacement S s t) X k).left.tgt := by
  induction k with
  | zero => exact isCategoricalInterval_innerReplacement S s t h
  | succ k ih => exact isCategoricalInterval_innerReplacement S s t ih

end InnerReplacement

/-! ### Shaped objects and simplices as costructured arrows -/

section Comparisons

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u})

/-- Shaped objects over `X` are the costructured arrows of the inclusion of the shapes: an
object `(a, real a ⟶ X)` is the same on both sides, and so is a morphism. -/
-- Reducible: the objects of `C` of the image must unfold to the shapes.
@[expose, reducible]
def shapedOverToCostructuredArrow (X : DoublyPointedSSet.{u}) :
    ShapedOver real X ⥤ CostructuredArrow (inducedFunctor real) X where
  obj x := CostructuredArrow.mk (C := InducedCategory DoublyPointedSSet.{u} real)
    (S := inducedFunctor real) (Y := x.shape) x.arrow
  map f := CostructuredArrow.homMk (InducedCategory.homMk f.hom.left) (ShapedOver.w f)

/-- The identification of shaped objects with costructured arrows is an equivalence; it is in
fact an isomorphism of categories. -/
instance (X : DoublyPointedSSet.{u}) : (shapedOverToCostructuredArrow real X).IsEquivalence where
  faithful := ⟨fun h ↦ ShapedOver.hom_ext (congrArg (fun φ ↦ φ.left.hom) h)⟩
  full := ⟨fun φ ↦ ⟨ShapedOver.homMk φ.left.hom (CostructuredArrow.w φ),
    CostructuredArrow.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun z ↦ ⟨⟨z.left, z.hom⟩, ⟨CostructuredArrow.isoMk (Iso.refl _) (by simp)⟩⟩⟩

/-- Weak contractibility of the shaped objects over `X` carries over to the costructured
arrows. -/
theorem isWeaklyContractible_nerve_costructuredArrow_inducedFunctor {X : DoublyPointedSSet.{u}}
    (h : IsWeaklyContractible (nerve (ShapedOver real X))) :
    IsWeaklyContractible (nerve (CostructuredArrow (inducedFunctor real) X)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (shapedOverToCostructuredArrow real X))).1 h

/-- The standard simplices `Δ[n]` as a small category: the full subcategory of `SSet.{u}`
indexed by `ULift ℕ`, so that its objects lie in `Type u`. The type `ULift ℕ` also carries its
order category, so give the category explicitly, as in
`CostructuredArrow.mk (C := StdSimplexIndex)`, when an object is elaborated from its index. -/
abbrev StdSimplexIndex : Type u :=
  InducedCategory SSet.{u} (fun n : ULift.{u} ℕ ↦ (Δ[n.down] : SSet.{u}))

/-- The cosimplicial interval `Δ[n] ↦ Iⁿ` on the standard simplices, with
`rightMappingIntervalMap` on maps. -/
-- Reducible: the intervals of the image must unfold to `rightMappingInterval`.
@[expose, reducible]
def rightMappingIntervalFunctor : StdSimplexIndex.{u} ⥤ DoublyPointedSSet.{u} where
  obj n := rightMappingInterval n.down
  map f := rightMappingIntervalMap f.hom
  map_id n := rightMappingIntervalMap_id n.down
  map_comp f g := rightMappingIntervalMap_comp f.hom g.hom

variable (S : SSet.{u}) (s t : S _⦋0⦌)

/-- The category of simplices `Δ/Hom^R_S(s, t)` as the costructured arrows of the cosimplicial
interval over `(S, s, t)`. A simplex `σ` goes to its doubly pointed map
`rightMappingSimplexHom σ : Iⁿ ⟶ (S, s, t)`, and a map of simplices keeps its map of standard
simplices. This is the identification of `Δ/Hom^R_S(s, t)` with `I•/S_{s,t}` in HHR §6.2. -/
-- Reducible: the dimensions of the image must unfold to those of the simplices.
@[expose, reducible]
def rightMappingSimplexFunctor :
    CategoryOfSimplices (rightMappingSpace s t) ⥤
      CostructuredArrow rightMappingIntervalFunctor (DoublyPointedSSet.mk S s t) where
  obj x := CostructuredArrow.mk (C := StdSimplexIndex.{u}) (S := rightMappingIntervalFunctor)
    (Y := ULift.up x.dim) (rightMappingSimplexHom x.simplex)
  map {x y} f := CostructuredArrow.homMk (InducedCategory.homMk f.hom.left) (by
    change rightMappingIntervalMap f.hom.left ≫ rightMappingSimplexHom y.simplex =
      rightMappingSimplexHom x.simplex
    rw [rightMappingIntervalMap_comp_rightMappingSimplexHom, CategoryOfSimplices.w])

/-- The identification of `Δ/Hom^R_S(s, t)` with `I•/S_{s,t}` is an equivalence; it is in fact
an isomorphism of categories, by `rightMappingSimplexEquiv`. -/
instance : (rightMappingSimplexFunctor S s t).IsEquivalence where
  faithful := ⟨fun h ↦ CategoryOfSimplices.hom_ext (congrArg (fun φ ↦ φ.left.hom) h)⟩
  full := ⟨fun {x y} φ ↦ ⟨CategoryOfSimplices.homMk φ.left.hom
    ((rightMappingSimplexEquiv _).injective (by
      rw [rightMappingSimplexEquiv_apply, rightMappingSimplexEquiv_apply,
        ← rightMappingIntervalMap_comp_rightMappingSimplexHom]
      exact CostructuredArrow.w φ)), CostructuredArrow.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun z ↦ ⟨CategoryOfSimplices.mk ((rightMappingSimplexEquiv z.left.down).symm z.hom),
    ⟨CostructuredArrow.isoMk (Iso.refl _) (by
      change rightMappingIntervalMap (𝟙 _) ≫ z.hom =
        rightMappingSimplexEquiv _ ((rightMappingSimplexEquiv z.left.down).symm z.hom)
      rw [Equiv.apply_symm_apply, rightMappingIntervalMap_id, Category.id_comp])⟩⟩⟩

/-- For a categorical interval `X` that is a quasicategory, the costructured arrows of the
cosimplicial interval over `X` have a weakly contractible nerve. They form the category
`I•/X_{0,1}`, which is `Δ/Hom^R_X(0, 1)`
(`IsCategoricalInterval.isWeaklyContractible_nerve_categoryOfSimplices`). -/
theorem isWeaklyContractible_nerve_costructuredArrow_rightMappingIntervalFunctor
    (X : DoublyPointedSSet.{u}) [X.toSSet.Quasicategory]
    (h : IsCategoricalInterval X.toSSet X.src X.tgt) :
    IsWeaklyContractible (nerve (CostructuredArrow rightMappingIntervalFunctor X)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (rightMappingSimplexFunctor X.toSSet X.src X.tgt))).1
    h.isWeaklyContractible_nerve_categoryOfSimplices

end Comparisons

/-! ### The necklace codes and HHR Proposition 6.9 -/

section Necklace

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (S : SSet.{u}) (s t : S _⦋0⦌)

/-- The codes of the replacement argument for HHR Proposition 6.9: the shaped objects
`real a ⟶ (S, s, t)` and the doubly pointed maps `Iⁿ ⟶ (S, s, t)` from intervals, which are
the simplices of `Hom^R_S(s, t)`. -/
abbrev NecklaceCode : Type u :=
  (Σ a : Shape, real a ⟶ DoublyPointedSSet.mk S s t) ⊕
    (Σ n : ℕ, rightMappingInterval.{u} n ⟶ DoublyPointedSSet.mk S s t)

/-- The doubly pointed object over `(S, s, t)` of a code. -/
abbrev necklaceCodeBase : NecklaceCode real S s t → PtdOver S s t :=
  Sum.elim (fun x ↦ Over.mk x.2) (fun x ↦ Over.mk x.2)

/-- The code category `𝒢` of HHR Proposition 6.9: the iterates `R^{k + 1}` of inner
replacement over `(S, s, t)` applied to shaped objects and to intervals over `(S, s, t)`. It is
a small full subcategory of `PtdOver S s t`, closed under inner replacement. It replaces HHR's
large category `G/S_{s,t}` of categorical intervals over `S`. -/
abbrev NecklaceReplacementCodes : Type u :=
  ReplacementCodes (innerReplacement S s t) (necklaceCodeBase real S s t)

/-- Every code is a categorical interval, provided the shapes are. -/
theorem isCategoricalInterval_necklaceCodeBase
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (c : NecklaceCode real S s t) :
    IsCategoricalInterval (necklaceCodeBase real S s t c).left.toSSet
      (necklaceCodeBase real S s t c).left.src (necklaceCodeBase real S s t c).left.tgt := by
  rcases c with ⟨a, _⟩ | ⟨n, _⟩
  · exact hreal a
  · exact isCategoricalInterval_rightMappingWeight n

/-- Every object of the code category is a quasicategory over a quasicategory `S`. -/
instance quasicategory_necklaceReplacementCodes [S.Quasicategory]
    (g : NecklaceReplacementCodes real S s t) : g.obj.left.toSSet.Quasicategory :=
  quasicategory_replacementIter_innerReplacement S s t _ g.1

/-- Every object of the code category is a categorical interval, provided the shapes are. -/
theorem isCategoricalInterval_necklaceReplacementCodes
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (g : NecklaceReplacementCodes real S s t) :
    IsCategoricalInterval g.obj.left.toSSet g.obj.left.src g.obj.left.tgt :=
  isCategoricalInterval_replacementIter_innerReplacement S s t
    (isCategoricalInterval_necklaceCodeBase real S s t hreal g.2) g.1

/-- The replacement functor `Φ_Nec : Nec/S_{s,t} ⥤ 𝒢`, sending `real a ⟶ (S, s, t)` to its
inner replacement. -/
@[expose]
def necklaceReplacement :
    ShapedOver real (DoublyPointedSSet.mk S s t) ⥤ NecklaceReplacementCodes real S s t :=
  shapedOverToCostructuredArrow real _ ⋙
    replacementFunctor (innerReplacement S s t) (necklaceCodeBase real S s t) (inducedFunctor real)
      (fun z ↦ Sum.inl ⟨z.left, z.hom⟩) (fun _ ↦ Iso.refl _)

/-- The replacement functor `Φ_Δ : Δ/Hom^R_S(s, t) ⥤ 𝒢`, sending a simplex `σ` to the inner
replacement of its doubly pointed map `Iⁿ ⟶ (S, s, t)`. -/
@[expose]
def intervalReplacement :
    CategoryOfSimplices (rightMappingSpace s t) ⥤ NecklaceReplacementCodes real S s t :=
  rightMappingSimplexFunctor S s t ⋙
    replacementFunctor (innerReplacement S s t) (necklaceCodeBase real S s t)
      rightMappingIntervalFunctor (fun z ↦ Sum.inr ⟨z.left.down, z.hom⟩) (fun _ ↦ Iso.refl _)

/-- `Φ_Nec` sends a shaped object to the code of its inner replacement. -/
theorem necklaceReplacement_obj (x : ShapedOver real (DoublyPointedSSet.mk S s t)) :
    (necklaceReplacement real S s t).obj x = (0, Sum.inl x) :=
  rfl

/-- `Φ_Nec` sends a map of shaped objects to its inner replacement. -/
theorem necklaceReplacement_map_hom {x y : ShapedOver real (DoublyPointedSSet.mk S s t)}
    (f : x ⟶ y) :
    ((necklaceReplacement real S s t).map f).hom = (innerReplacement S s t).map f.hom := by
  change (innerReplacement S s t).map (replacementCodeHom _ _ _ _ _) = _
  congr 1

/-- `Φ_Δ` sends a simplex to the code of the inner replacement of its doubly pointed map. -/
theorem intervalReplacement_obj (x : CategoryOfSimplices (rightMappingSpace s t)) :
    (intervalReplacement real S s t).obj x =
      (0, Sum.inr ⟨x.dim, rightMappingSimplexHom x.simplex⟩) :=
  rfl

/-- `Φ_Δ` sends a map of simplices to the inner replacement of its map of intervals. -/
theorem intervalReplacement_map_hom {x y : CategoryOfSimplices (rightMappingSpace s t)}
    (f : x ⟶ y) :
    ((intervalReplacement real S s t).map f).hom = (innerReplacement S s t).map
      (Over.homMk (U := Over.mk (rightMappingSimplexHom x.simplex))
        (V := Over.mk (rightMappingSimplexHom y.simplex)) (rightMappingIntervalMap f.hom.left)
          ((rightMappingIntervalMap_comp_rightMappingSimplexHom _ _).trans
            (congrArg _ (CategoryOfSimplices.w f)))) := by
  change (innerReplacement S s t).map (replacementCodeHom _ _ _ _ _) = _
  congr 1

/-- **`Φ_Nec` is a weak homotopy equivalence.** The generic replacement lemma applies to the
shapes, since the shaped objects over every code have a weakly contractible nerve by `hNec`. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceReplacement [S.Quasicategory]
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (hNec : ∀ X : DoublyPointedSSet.{u}, X.toSSet.Quasicategory →
      IsCategoricalInterval X.toSSet X.src X.tgt →
        IsWeaklyContractible (nerve (ShapedOver real X))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceReplacement real S s t)) := by
  have h₁ := simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
    (shapedOverToCostructuredArrow real (DoublyPointedSSet.mk S s t))
  have h₂ := simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor
    (innerReplacement S s t) (innerReplacementUnit S s t) (necklaceCodeBase real S s t)
    (inducedFunctor real) (fun z ↦ Sum.inl ⟨z.left, z.hom⟩) (fun _ ↦ Iso.refl _) (fun g ↦
      isWeaklyContractible_nerve_costructuredArrow_inducedFunctor real
        (hNec _ inferInstance (isCategoricalInterval_necklaceReplacementCodes real S s t hreal g)))
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h₁ h₂ ⊢
  change IsIso (toKanHomotopyCategory.map
    (nerveMap (shapedOverToCostructuredArrow real (DoublyPointedSSet.mk S s t)) ≫
      nerveMap (replacementFunctor (innerReplacement S s t) (necklaceCodeBase real S s t)
        (inducedFunctor real) (fun z ↦ Sum.inl ⟨z.left, z.hom⟩) (fun _ ↦ Iso.refl _))))
  rw [Functor.map_comp]
  infer_instance

/-- **`Φ_Δ` is a weak homotopy equivalence.** The generic replacement lemma applies to the
cosimplicial interval, since every code is a quasicategory and a categorical interval, so
`I•/X_{0,1}` is weakly contractible for every code `X` (U5b). -/
theorem simplicialGeometricWeakEquivalences_nerveMap_intervalReplacement [S.Quasicategory]
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt) :
    simplicialGeometricWeakEquivalences (nerveMap (intervalReplacement real S s t)) := by
  have h₁ := simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
    (rightMappingSimplexFunctor S s t)
  have h₂ := simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor
    (innerReplacement S s t) (innerReplacementUnit S s t) (necklaceCodeBase real S s t)
    rightMappingIntervalFunctor (fun z ↦ Sum.inr ⟨z.left.down, z.hom⟩) (fun _ ↦ Iso.refl _)
    (fun g ↦ isWeaklyContractible_nerve_costructuredArrow_rightMappingIntervalFunctor _
      (isCategoricalInterval_necklaceReplacementCodes real S s t hreal g))
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h₁ h₂ ⊢
  change IsIso (toKanHomotopyCategory.map (nerveMap (rightMappingSimplexFunctor S s t) ≫
    nerveMap (replacementFunctor (innerReplacement S s t) (necklaceCodeBase real S s t)
      rightMappingIntervalFunctor (fun z ↦ Sum.inr ⟨z.left.down, z.hom⟩) (fun _ ↦ Iso.refl _))))
  rw [Functor.map_comp]
  infer_instance

/-- **The square of HHR §6.2 commutes up to a natural transformation.** For an object
`NL ⟶ Iⁿ ⟶ S` of the Grothendieck model, the inner replacement of the map `NL ⟶ Iⁿ` over `S`
is a map `Φ_Nec(NL ⟶ S) ⟶ Φ_Δ(Iⁿ ⟶ S)` in the code category. It is natural because inner
replacement is a functor. HHR's transformation has the same components `NL ⟶ Iⁿ`, between the
two composites into `G/S_{s,t}`; here both composites land in the code category instead. -/
@[expose]
def necklaceReplacementSquare :
    necklaceRightForget real S s t ⋙ necklaceReplacement real S s t ⟶
      necklaceRightProjection real S s t ⋙ intervalReplacement real S s t where
  app X := InducedCategory.homMk ((innerReplacement S s t).map
    (Over.homMk (U := Over.mk ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫
        rightMappingSimplexHom X.base.simplex))
      (V := Over.mk (rightMappingSimplexHom X.base.simplex))
      (NecklaceRightMapping.fiberObj real S s t X).arrow rfl))
  naturality X Y f := InducedCategory.hom_ext (by
    have key : (innerReplacement S s t).map ((necklaceRightForget real S s t).map f).hom ≫
        (innerReplacement S s t).map (Over.homMk (U := Over.mk
          ((NecklaceRightMapping.fiberObj real S s t Y).arrow ≫
            rightMappingSimplexHom Y.base.simplex))
          (V := Over.mk (rightMappingSimplexHom Y.base.simplex))
          (NecklaceRightMapping.fiberObj real S s t Y).arrow rfl) =
      (innerReplacement S s t).map (Over.homMk (U := Over.mk
          ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫
            rightMappingSimplexHom X.base.simplex))
          (V := Over.mk (rightMappingSimplexHom X.base.simplex))
          (NecklaceRightMapping.fiberObj real S s t X).arrow rfl) ≫
        (innerReplacement S s t).map (Over.homMk
          (U := Over.mk (rightMappingSimplexHom X.base.simplex))
          (V := Over.mk (rightMappingSimplexHom Y.base.simplex))
          (rightMappingIntervalMap f.base.hom.left)
          ((rightMappingIntervalMap_comp_rightMappingSimplexHom _ _).trans
            (congrArg _ (CategoryOfSimplices.w f.base)))) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext : 1
      exact ShapedOver.w (NecklaceRightMapping.fiberHom real S s t f)
    rw [InducedCategory.comp_hom, InducedCategory.comp_hom, Functor.comp_map, Functor.comp_map,
      necklaceReplacement_map_hom, intervalReplacement_map_hom]
    exact key)

/-- **HHR Proposition 6.9, by functorial inner replacement (a non-source route).** For a
quasicategory `S` with vertices `s` and `t`, the forgetful functor
`Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}`, `(NL ⟶ Iⁿ ⟶ S) ↦ (NL ⟶ S)`, is a weak homotopy equivalence
on nerves. The shapes enter through an arbitrary family `real` subject to:

* `hreal`: every shape is a categorical interval;
* `hNec`: the shaped objects over every quasicategory that is a categorical interval have a
  weakly contractible nerve;
* `hfib`: the shaped objects over each interval `Iⁿ` have a weakly contractible nerve, the
  hypothesis of the Book's Lemma 6.12(b)
  (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection`); for necklaces, HHR
  derive it in their proof from Remark 6.8.

For the intervals `Iⁿ` all three hypotheses hold
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape`). For genuine
necklaces `hreal` holds by `isCategoricalInterval_necklaceShape`
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape`), but `hNec`
and `hfib` need the Dugger–Spivak comparison of HHR Remark 6.8, through
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom`. Both follow
from the strict-fibre premise of `HigherToposTheory.Chapter4.RightMappingComparisonSquare`, which
`necklaceStrictFibersContractible` proves.

The proof does not follow HHR, who use Lemma 6.12(a), Proposition 6.13 and Lemma 6.14. The
code category of inner replacements receives `necklaceReplacement` and `intervalReplacement`,
both weak homotopy equivalences by the generic replacement lemma, and
`necklaceReplacementSquare` joins their composites with `necklaceRightForget` and
`necklaceRightProjection`. The projection is a weak homotopy equivalence by Lemma 6.12(b). -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget [S.Quasicategory]
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (hNec : ∀ X : DoublyPointedSSet.{u}, X.toSSet.Quasicategory →
      IsCategoricalInterval X.toSSet X.src X.tgt → IsWeaklyContractible (nerve (ShapedOver real X)))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget real S s t)) := by
  have hΦN := simplicialGeometricWeakEquivalences_nerveMap_necklaceReplacement real S s t hreal hNec
  have hΦΔ := simplicialGeometricWeakEquivalences_nerveMap_intervalReplacement real S s t hreal
  have hπ := simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection real S s t hfib
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hΦN hΦΔ hπ ⊢
  have hsq : toKanHomotopyCategory.map (nerveMap (necklaceRightForget real S s t)) ≫
      toKanHomotopyCategory.map (nerveMap (necklaceReplacement real S s t)) =
    toKanHomotopyCategory.map (nerveMap (necklaceRightProjection real S s t)) ≫
      toKanHomotopyCategory.map (nerveMap (intervalReplacement real S s t)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact toKanHomotopyCategory_map_nerveMap_eq_of_zigzag
      (Zigzag.of_hom (necklaceReplacementSquare real S s t))
  have : IsIso (toKanHomotopyCategory.map (nerveMap (necklaceRightForget real S s t)) ≫
      toKanHomotopyCategory.map (nerveMap (necklaceReplacement real S s t))) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map
    (nerveMap (necklaceReplacement real S s t)))

/-- **HHR Proposition 6.9, with the necklace input in the form of U4's corollary.** If the
shaped objects over every doubly pointed `X` whose coherent hom `C[X](0, 1)` is weakly
contractible have a weakly contractible nerve, then both `hNec` and `hfib` hold: categorical
intervals have contractible coherent homs by definition, and `C[Iⁿ](0, 1) = Qⁿ` is contractible
(`isWeaklyContractible_realizedHom_rightMappingInterval`). For necklaces `hU4` is the open unit
U4, while `hreal` holds by `isCategoricalInterval_necklaceShape`. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom
    [S.Quasicategory]
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (hU4 : ∀ X : DoublyPointedSSet.{u}, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso X.src X.tgt) →
        IsWeaklyContractible (nerve (ShapedOver real X))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget real S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget real S s t hreal
    (fun X _ hX ↦ hU4 X hX.isWeaklyContractible_realizedHom)
    (fun n ↦ hU4 _ (isWeaklyContractible_realizedHom_rightMappingInterval n))

end Necklace

end

end HigherToposTheory
