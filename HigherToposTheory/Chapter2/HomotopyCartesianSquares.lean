/-
The private `hasSimplicialHomotopyInverse_comp_iff_left` and
`hasSimplicialHomotopyInverse_comp_iff_right` are adapted from the private `inverse_comp_iff` in
LeanFormalizations/Quasicategories/Cofinality.lean, and the factorization in
`KanFibrationReplacement.exists_anodyne` follows the proof of
`hasSimplicialHomotopyInverse_pullback_snd_of_fibration` in
LeanFormalizations/Quasicategories/KanPullbackHomotopyEquivalence.lean, both at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import all HigherToposTheory.Chapter2.RightMappingSpaces
import all HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Homotopy Cartesian squares of Kan complexes

[HTT Remark A.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=834)
(April 9, 2017, printed p. 816, PDF p. 834) defines homotopy pullbacks dually to
homotopy pushouts: replace the cospan by weakly equivalent fibrant data whose legs are
fibrations, then ask that the map to the strict pullback be a weak equivalence. Between
Kan complexes we express weak equivalences as simplicial homotopy equivalences, as
elsewhere in the Book, and it suffices to replace one leg of the cospan by a Kan fibration.

`IsHomotopyCartesian fst snd f g` says that the square `fst ≫ f = snd ≫ g` commutes
and that, for some factorization `f = i ≫ f'` with `i` a simplicial homotopy
equivalence and `f'` a Kan fibration (`KanFibrationReplacement f`), the gap map
`P ⟶ pullback f' g` has a simplicial homotopy inverse. For a square of Kan complexes
the choice does not matter (`isHomotopyCartesian_iff_forall`), and replacements exist
(`KanFibrationReplacement.nonempty`). More generally, any map of cospans by simplicial
homotopy equivalences into a cospan of Kan complexes with a Kan fibration as first leg
computes the condition (`isHomotopyCartesian_iff_of_kanCospan`). This covers the
two-legged replacements of the source. When `f` is already a Kan fibration, the
condition is that the strict gap map `P ⟶ pullback f g` is a homotopy equivalence
(`isHomotopyCartesian_iff_of_fibration`). The notion is symmetric in the two legs
(`isHomotopyCartesian_flip_iff`).

[HTT Proposition 2.4.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=149)
(printed pp. 131–132, PDF pp. 149–150). The proof makes condition (2) precise as the
square of Kan complexes
`C_{/f} ×_C {X} → C_{/Z} ×_C {X}` over `D_{/p(f)} ×_D {p(X)} → D_{/p(Z)} ×_D {p(X)}`
for an edge `f : Y → Z` and a vertex `X`. Its right vertical map is the map of right
mapping spaces `Hom^R_C(X, Z) → Hom^R_D(p(X), p(Z))`, a Kan fibration by Lemma 2.4.4.1.
Its strict pullback is `(C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}) ×_C {X}`, compatibly with
`φ_X`. Hence `f` is `p`-Cartesian if and only if every such square is homotopy
Cartesian (`isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare`).
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Simplicial homotopy equivalences of Kan complexes -/

/-- An isomorphism of simplicial sets has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    HasSimplicialHomotopyInverse f := by
  refine ⟨inv f, ⟨?_⟩, ⟨?_⟩⟩
  · rw [IsIso.hom_inv_id]
    exact SSet.RelativeMorphism.Homotopy.refl _
  · rw [IsIso.inv_hom_id]
    exact SSet.RelativeMorphism.Homotopy.refl _

private theorem hasSimplicialHomotopyInverse_comp_of_isIso {X Y Z : SSet.{u}} (φ : X ⟶ Y)
    (c : Y ⟶ Z) [IsIso c] (h : HasSimplicialHomotopyInverse φ) :
    HasSimplicialHomotopyInverse (φ ≫ c) := by
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  refine ⟨inv c ≫ t, ?_, ?_⟩
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact ⟨H₁⟩
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₂ c
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp (inv c) K
    have e₁ : (inv c ≫ t) ≫ φ ≫ c = inv c ≫ (t ≫ φ) ≫ c := by simp only [Category.assoc]
    have e₂ : 𝟙 Z = inv c ≫ 𝟙 Y ≫ c := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

/-- Composition with an isomorphism neither creates nor destroys homotopy inverses. -/
private theorem hasSimplicialHomotopyInverse_comp_isIso_iff {X Y Z : SSet.{u}} (φ : X ⟶ Y)
    (c : Y ⟶ Z) [IsIso c] :
    HasSimplicialHomotopyInverse (φ ≫ c) ↔ HasSimplicialHomotopyInverse φ := by
  refine ⟨fun h ↦ ?_, hasSimplicialHomotopyInverse_comp_of_isIso φ c⟩
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
    hasSimplicialHomotopyInverse_comp_of_isIso _ (inv c) h

private theorem hasSimplicialHomotopyInverse_comp_iff_left {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) ↔ HasSimplicialHomotopyInverse f := by
  let U : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let V : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  let W : KanHomotopyCategory.{u} := ⟨Z, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := V) (Y := W) g) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := W),
    ← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V),
    KanHomotopyCategory.classOf_comp (Y := V)]
  exact isIso_comp_right_iff _ _

private theorem hasSimplicialHomotopyInverse_comp_iff_right {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (f ≫ g) ↔ HasSimplicialHomotopyInverse g := by
  let U : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let V : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  let W : KanHomotopyCategory.{u} := ⟨Z, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := U) (Y := V) f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := W),
    ← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := V) (Y := W),
    KanHomotopyCategory.classOf_comp (Y := V)]
  exact isIso_comp_left_iff _ _

private theorem kanComplex_pullback_of_fibration {A B S : SSet.{u}} [B.KanComplex]
    (f : A ⟶ S) [Fibration f] (g : B ⟶ S) : (pullback f g).KanComplex := by
  have : Fibration (pullback.snd f g) := kanFibration_pullback_snd f g
  exact isFibrant_of_fibration (pullback.snd f g)

/-! ### Replacements by Kan fibrations -/

/-- A replacement of `f : A ⟶ S` by a Kan fibration: a factorization `f = i ≫ p` in
which `p` is a Kan fibration and `i` has a simplicial homotopy inverse. -/
structure KanFibrationReplacement {A S : SSet.{u}} (f : A ⟶ S) where
  /-- The source of the replacing Kan fibration. -/
  obj : SSet.{u}
  /-- The comparison map into the replacement, a simplicial homotopy equivalence. -/
  i : A ⟶ obj
  /-- The replacing Kan fibration. -/
  p : obj ⟶ S
  /-- The replacement factors the original map. -/
  fac : i ≫ p = f
  /-- The replacing map is a Kan fibration. -/
  fibration : Fibration p
  /-- The comparison map has a simplicial homotopy inverse. -/
  hasSimplicialHomotopyInverse : HasSimplicialHomotopyInverse i

namespace KanFibrationReplacement

attribute [instance] fibration
attribute [reassoc (attr := simp)] fac

variable {P A B S : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A Kan fibration is its own replacement. -/
@[simps]
def ofFibration (f : A ⟶ S) [Fibration f] : KanFibrationReplacement f where
  obj := A
  i := 𝟙 A
  p := f
  fac := Category.id_comp f
  fibration := inferInstance
  hasSimplicialHomotopyInverse := hasSimplicialHomotopyInverse_of_isIso _

/-- A map between Kan complexes has a replacement whose comparison map is an anodyne
extension: factor it by the small object argument for the Kan horn inclusions. -/
theorem exists_anodyne (f : A ⟶ S) [A.KanComplex] [S.KanComplex] :
    ∃ R : KanFibrationReplacement f, SSet.anodyneExtensions R.i := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let F := factorizationData J.rlp.llp J.rlp f
  have : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  have : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hi : SSet.anodyneExtensions F.i := F.hi
  obtain ⟨r, hr, H, h₀, h₁, -⟩ := exists_relativeDeformationRetraction_of_anodyne F.i hi
  exact ⟨⟨F.Z, F.i, F.p, F.fac, inferInstance,
    hasSimplicialHomotopyInverse_of_strictRetraction F.i r hr H h₀ h₁⟩, hi⟩

/-- Every map between Kan complexes has a replacement by a Kan fibration. -/
theorem nonempty (f : A ⟶ S) [A.KanComplex] [S.KanComplex] :
    Nonempty (KanFibrationReplacement f) :=
  let ⟨R, _⟩ := exists_anodyne f
  ⟨R⟩

/-- The source of a replacement of a map into a Kan complex is a Kan complex. -/
theorem kanComplex_obj [S.KanComplex] (R : KanFibrationReplacement f) : R.obj.KanComplex :=
  isFibrant_of_fibration R.p

/-- The gap map `P ⟶ pullback R.p g` of a commutative square `fst ≫ f = snd ≫ g`
into the strict pullback of the replaced cospan. -/
def gap (R : KanFibrationReplacement f) (sq : CommSq fst snd f g) : P ⟶ pullback R.p g :=
  pullback.lift (fst ≫ R.i) snd (by rw [Category.assoc, R.fac, sq.w])

@[reassoc (attr := simp)]
theorem gap_fst (R : KanFibrationReplacement f) (sq : CommSq fst snd f g) :
    R.gap sq ≫ pullback.fst R.p g = fst ≫ R.i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem gap_snd (R : KanFibrationReplacement f) (sq : CommSq fst snd f g) :
    R.gap sq ≫ pullback.snd R.p g = snd :=
  pullback.lift_snd _ _ _

/-- For the trivial replacement of a Kan fibration the gap map is the strict one. -/
theorem ofFibration_gap [Fibration f] (sq : CommSq fst snd f g) :
    (ofFibration f).gap sq = pullback.lift fst snd sq.w :=
  pullback.hom_ext
    ((gap_fst _ sq).trans ((Category.comp_id fst).trans (pullback.lift_fst _ _ _).symm))
    ((gap_snd _ sq).trans (pullback.lift_snd _ _ _).symm)

/-- The core comparison. Let `R₀` be a replacement with anodyne comparison map, and map
the cospan `(f, g)` by simplicial homotopy equivalences `a, b, z` to a cospan
`(f', g')` of Kan complexes whose first leg is a Kan fibration. Then the gap map for
`R₀` is a homotopy equivalence exactly when the gap map into `pullback f' g'` is. -/
private theorem hasSimplicialHomotopyInverse_gap_iff_of_kanCospan
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {A' B' S' : SSet.{u}} [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    (sq : CommSq fst snd f g) (R₀ : KanFibrationReplacement f) (h₀ : SSet.anodyneExtensions R₀.i)
    {f' : A' ⟶ S'} [Fibration f'] {g' : B' ⟶ S'} (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S')
    (ha : a ≫ f' = f ≫ z) (hb : b ≫ g' = g ≫ z) (hA : HasSimplicialHomotopyInverse a)
    (hB : HasSimplicialHomotopyInverse b) (hS : HasSimplicialHomotopyInverse z) :
    HasSimplicialHomotopyInverse (R₀.gap sq) ↔
      HasSimplicialHomotopyInverse (pullback.lift (f := f') (g := g') (fst ≫ a) (snd ≫ b)
        (by simp only [Category.assoc, ha, hb]; rw [← Category.assoc, sq.w, Category.assoc])) := by
  have : R₀.obj.KanComplex := R₀.kanComplex_obj
  have sq' : CommSq a R₀.i f' (R₀.p ≫ z) := ⟨by rw [ha, R₀.fac_assoc]⟩
  obtain ⟨l⟩ := ((h₀ f' (mem_fibrations f')).sq_hasLift sq').exists_lift
  have hl : HasSimplicialHomotopyInverse l.l :=
    (hasSimplicialHomotopyInverse_comp_iff_right R₀.i l.l R₀.hasSimplicialHomotopyInverse).1
      (by rw [l.fac_left]; exact hA)
  have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (p := R₀.p) (t := g)
    (p' := f') (t' := g') b l.l z hb l.fac_right hB hl hS
  have : (pullback R₀.p g).KanComplex := kanComplex_pullback_of_fibration R₀.p g
  have : (pullback f' g').KanComplex := kanComplex_pullback_of_fibration f' g'
  rw [← hasSimplicialHomotopyInverse_comp_iff_left _ _ hm]
  refine iff_of_eq (congrArg _ (pullback.hom_ext ?_ ?_))
  · simp [l.fac_left]
  · simp

/-- Two replacements, one of them with anodyne comparison map, give the same condition. -/
private theorem hasSimplicialHomotopyInverse_gap_iff_of_anodyne
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (sq : CommSq fst snd f g) (R₀ : KanFibrationReplacement f) (h₀ : SSet.anodyneExtensions R₀.i)
    (R : KanFibrationReplacement f) :
    HasSimplicialHomotopyInverse (R₀.gap sq) ↔ HasSimplicialHomotopyInverse (R.gap sq) := by
  have : R.obj.KanComplex := R.kanComplex_obj
  rw [hasSimplicialHomotopyInverse_gap_iff_of_kanCospan sq R₀ h₀ R.i (𝟙 B) (𝟙 S)
    (by rw [R.fac, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
    R.hasSimplicialHomotopyInverse (hasSimplicialHomotopyInverse_of_isIso _)
    (hasSimplicialHomotopyInverse_of_isIso _)]
  refine iff_of_eq (congrArg _ (pullback.hom_ext ?_ ?_)) <;> simp

/-- For a commutative square of Kan complexes, the gap maps of any two replacements of
`f` by Kan fibrations are homotopy equivalences together. -/
theorem hasSimplicialHomotopyInverse_gap_iff
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (sq : CommSq fst snd f g) (R R' : KanFibrationReplacement f) :
    HasSimplicialHomotopyInverse (R.gap sq) ↔ HasSimplicialHomotopyInverse (R'.gap sq) := by
  obtain ⟨R₀, h₀⟩ := exists_anodyne f
  rw [← hasSimplicialHomotopyInverse_gap_iff_of_anodyne sq R₀ h₀ R,
    ← hasSimplicialHomotopyInverse_gap_iff_of_anodyne sq R₀ h₀ R']

end KanFibrationReplacement

/-! ### Homotopy Cartesian squares -/

/-- A commutative square of simplicial sets
```
P --fst--> A
|          |
snd        f
v          v
B ---g---> S
```
is homotopy Cartesian if, after replacing `f` by a Kan fibration `f'` through a
simplicial homotopy equivalence `A ⟶ A'`, the gap map `P ⟶ A' ×_S B` into the strict
pullback has a simplicial homotopy inverse. The arguments follow `IsPullback`.

This is the homotopy pullback of HTT Remark A.2.4.5 in the Kan–Quillen model structure,
for squares of Kan complexes, with weak equivalences between Kan complexes expressed as
simplicial homotopy equivalences. It is not the homotopy pullback for the Joyal model
structure. Apart from `isHomotopyCartesian_iff_exists` and `isHomotopyCartesian_of_isPullback`,
every theorem below assumes that `P`, `A`, `B` and `S` are Kan complexes. For such squares
the choice of replacement does not matter (`isHomotopyCartesian_iff_forall`), the source's
replacements of both legs give the same condition (`isHomotopyCartesian_iff_of_kanCospan`),
and the condition is symmetric in the two legs (`isHomotopyCartesian_flip_iff`).

For simplicial sets that are not Kan complexes the predicate is not homotopy invariant and
can be strictly stronger than the Kan–Quillen notion. For example, with `N` the nerve of the
walking cospan, the square of `N ⟶ Δ[0]` over the identity cospan of `Δ[0]` is a homotopy
pullback in the Kan–Quillen model structure because `N` is weakly contractible, but it is
not homotopy Cartesian here, since `N ⟶ Δ[0]` has no simplicial homotopy inverse. -/
structure IsHomotopyCartesian {P A B S : SSet.{u}} (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S)
    (g : B ⟶ S) : Prop extends CommSq fst snd f g where
  exists_replacement :
    ∃ R : KanFibrationReplacement f, HasSimplicialHomotopyInverse (R.gap ⟨w⟩)

variable {P A B S : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A commutative square is homotopy Cartesian if the gap map of some replacement is a
homotopy equivalence. This is the definition. -/
theorem isHomotopyCartesian_iff_exists (sq : CommSq fst snd f g) :
    IsHomotopyCartesian fst snd f g ↔
      ∃ R : KanFibrationReplacement f, HasSimplicialHomotopyInverse (R.gap sq) :=
  ⟨fun h ↦ h.exists_replacement, fun h ↦ ⟨sq, h⟩⟩

/-- A commutative square of Kan complexes is homotopy Cartesian exactly when the gap map
of every replacement is a homotopy equivalence. -/
theorem isHomotopyCartesian_iff_forall
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex] (sq : CommSq fst snd f g) :
    IsHomotopyCartesian fst snd f g ↔
      ∀ R : KanFibrationReplacement f, HasSimplicialHomotopyInverse (R.gap sq) := by
  rw [isHomotopyCartesian_iff_exists sq]
  refine ⟨fun ⟨R, h⟩ R' ↦ (KanFibrationReplacement.hasSimplicialHomotopyInverse_gap_iff
    sq R R').1 h, fun h ↦ ?_⟩
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  exact ⟨R, h R⟩

/-- In a homotopy Cartesian square of Kan complexes the gap map of every replacement is
a homotopy equivalence. -/
theorem IsHomotopyCartesian.hasSimplicialHomotopyInverse_gap
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (h : IsHomotopyCartesian fst snd f g) (R : KanFibrationReplacement f) :
    HasSimplicialHomotopyInverse (R.gap h.toCommSq) :=
  (isHomotopyCartesian_iff_forall h.toCommSq).1 h R

/-- The homotopy Cartesian condition may be tested on any map of cospans by simplicial
homotopy equivalences `a`, `b`, `z` into a cospan `(f', g')` of Kan complexes whose
first leg `f'` is a Kan fibration. Replacing both legs by Kan fibrations, as in HTT
Remark A.2.4.5, is a special case. -/
theorem isHomotopyCartesian_iff_of_kanCospan
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {A' B' S' : SSet.{u}} [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    (sq : CommSq fst snd f g) {f' : A' ⟶ S'} [Fibration f'] {g' : B' ⟶ S'}
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : a ≫ f' = f ≫ z) (hb : b ≫ g' = g ≫ z)
    (hA : HasSimplicialHomotopyInverse a) (hB : HasSimplicialHomotopyInverse b)
    (hS : HasSimplicialHomotopyInverse z) :
    IsHomotopyCartesian fst snd f g ↔
      HasSimplicialHomotopyInverse (pullback.lift (f := f') (g := g') (fst ≫ a) (snd ≫ b)
        (by simp only [Category.assoc, ha, hb]; rw [← Category.assoc, sq.w, Category.assoc])) := by
  obtain ⟨R₀, h₀⟩ := KanFibrationReplacement.exists_anodyne f
  rw [isHomotopyCartesian_iff_forall sq]
  rw [← KanFibrationReplacement.hasSimplicialHomotopyInverse_gap_iff_of_kanCospan sq R₀ h₀
    a b z ha hb hA hB hS]
  exact ⟨fun h ↦ h R₀, fun h R ↦ (KanFibrationReplacement.hasSimplicialHomotopyInverse_gap_iff
    sq R₀ R).1 h⟩

/-- If the right leg `f` is already a Kan fibration, a commutative square of Kan
complexes is homotopy Cartesian exactly when the strict gap map `P ⟶ pullback f g` is a
homotopy equivalence. -/
theorem isHomotopyCartesian_iff_of_fibration
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex] [Fibration f]
    (sq : CommSq fst snd f g) :
    IsHomotopyCartesian fst snd f g ↔
      HasSimplicialHomotopyInverse (pullback.lift fst snd sq.w) := by
  rw [isHomotopyCartesian_iff_forall sq]
  refine ⟨fun h ↦ ?_, fun h R ↦ ?_⟩
  · have h' := h (KanFibrationReplacement.ofFibration f)
    rw [KanFibrationReplacement.ofFibration_gap] at h'
    exact h'
  · refine (KanFibrationReplacement.hasSimplicialHomotopyInverse_gap_iff sq
      (KanFibrationReplacement.ofFibration f) R).1 ?_
    rwa [KanFibrationReplacement.ofFibration_gap]

/-- A strict pullback square whose right leg is a Kan fibration is homotopy Cartesian.
This needs no Kan hypothesis on the corners. -/
theorem isHomotopyCartesian_of_isPullback [Fibration f] (h : IsPullback fst snd f g) :
    IsHomotopyCartesian fst snd f g := by
  refine (isHomotopyCartesian_iff_exists h.toCommSq).2
    ⟨KanFibrationReplacement.ofFibration f, ?_⟩
  rw [KanFibrationReplacement.ofFibration_gap]
  have : IsIso (pullback.lift fst snd h.w) := by
    rw [show pullback.lift fst snd h.w = h.isoPullback.hom from
      pullback.hom_ext (by simp) (by simp)]
    infer_instance
  exact hasSimplicialHomotopyInverse_of_isIso (pullback.lift fst snd h.w)

/-- The homotopy Cartesian condition does not depend on which leg is replaced: a
commutative square of Kan complexes is homotopy Cartesian exactly when its transpose is. -/
theorem isHomotopyCartesian_flip_iff [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex] :
    IsHomotopyCartesian snd fst g f ↔ IsHomotopyCartesian fst snd f g := by
  suffices key : ∀ {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] {fst : P ⟶ A} {snd : P ⟶ B}
      {f : A ⟶ S} {g : B ⟶ S}, IsHomotopyCartesian fst snd f g → IsHomotopyCartesian snd fst g f
    from ⟨key, key⟩
  intro A B _ _ fst snd f g h
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  obtain ⟨Q⟩ := KanFibrationReplacement.nonempty g
  have : R.obj.KanComplex := R.kanComplex_obj
  have : Q.obj.KanComplex := Q.kanComplex_obj
  have hid := hasSimplicialHomotopyInverse_of_isIso (𝟙 S)
  have h₁ := (isHomotopyCartesian_iff_of_kanCospan h.toCommSq (f' := R.p) (g' := Q.p) R.i Q.i
    (𝟙 S) (by simp) (by simp) R.hasSimplicialHomotopyInverse Q.hasSimplicialHomotopyInverse
    hid).1 h
  refine (isHomotopyCartesian_iff_of_kanCospan h.toCommSq.flip (f' := Q.p) (g' := R.p) Q.i R.i
    (𝟙 S) (by simp) (by simp) Q.hasSimplicialHomotopyInverse R.hasSimplicialHomotopyInverse
    hid).2 ?_
  have e : pullback.lift (snd ≫ Q.i) (fst ≫ R.i) (by simp [h.w]) =
      pullback.lift (fst ≫ R.i) (snd ≫ Q.i) (by simp [h.w]) ≫ (pullbackSymmetry R.p Q.p).hom :=
    pullback.hom_ext (by simp) (by simp)
  rwa [e, hasSimplicialHomotopyInverse_comp_isIso_iff]

/-- The transpose of a homotopy Cartesian square of Kan complexes is homotopy Cartesian. -/
theorem IsHomotopyCartesian.flip [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (h : IsHomotopyCartesian fst snd f g) : IsHomotopyCartesian snd fst g f :=
  isHomotopyCartesian_flip_iff.2 h

/-! ### Lemma 2.4.4.1 for strict fibers -/

/-- HTT Lemma 2.4.4.1 for the strict fibers `C_{/y} ×_C {x} → D_{/p(y)} ×_D {p(x)}` of
an inner fibration `p` into a quasicategory, at vertices `x` and `y` of `C` given as maps
from `Δ[0]`. The map postcomposes with `p`. Its source is the right mapping space
`Hom^R_C(x, y)`, so it is a Kan fibration by `fibration_rightMappingSpaceMap`. -/
theorem fibration_simplicialOvercategoryFiberChange_of_vertex {C D : SSet.{u}}
    [D.Quasicategory] (p : C ⟶ D) [SSet.InnerFibration p] (y x : (Δ[0] : SSet.{u}) ⟶ C)
    {r : (Δ[0] : SSet.{u}) ⟶ D} (h : 𝟙 _ ≫ y ≫ p = r) :
    Fibration (simplicialOvercategoryFiberChange y (𝟙 _) p h x) := by
  obtain ⟨y₀, rfl⟩ : ∃ y₀, SSet.const y₀ = y :=
    ⟨SSet.yonedaEquiv y, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨x₀, rfl⟩ : ∃ x₀, SSet.const x₀ = x :=
    ⟨SSet.yonedaEquiv x, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have hr : r = SSet.const (p.app (op ⦋0⦌) y₀) := by rw [← h, Category.id_comp, SSet.const_comp]
  subst hr
  have hx : (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ C) ≫ p = SSet.const (p.app (op ⦋0⦌) x₀) :=
    SSet.const_comp _ _
  let e := pullback.congrHom (rfl : simplicialOvercategoryProjection
    (SSet.const (p.app (op ⦋0⦌) y₀) : (Δ[0] : SSet.{u}) ⟶ D) = _) hx
  have key : simplicialOvercategoryFiberChange (SSet.const y₀) (𝟙 _) p h (SSet.const x₀) ≫ e.hom =
      rightMappingSpaceMap p x₀ y₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
        simplicialOvercategoryFiberChange_fst]
      apply (simplicialOvercategoryHomEquiv (SSet.const (p.app (op ⦋0⦌) y₀)) _).injective
      apply Subtype.ext
      have h₁ := rightMappingSpaceMap_homEquiv p x₀ y₀ (𝟙 _)
      rw [Category.id_comp] at h₁
      change (simplicialOvercategoryHomEquiv _ _ (rightMappingSpaceMap p x₀ y₀ ≫
          pullback.fst _ _)).val = (simplicialOvercategoryHomEquiv _ _
          (𝟙 _ ≫ pullback.fst _ _)).val ≫ p at h₁
      rw [h₁, simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hR := fibration_rightMappingSpaceMap p x₀ y₀
  rw [fibration_iff] at hR ⊢
  exact (MorphismProperty.arrow_mk_iso_iff (fibrations SSet.{u})
    (Arrow.isoMk (f := Arrow.mk (simplicialOvercategoryFiberChange (SSet.const y₀) (𝟙 _) p h
      (SSet.const x₀))) (g := Arrow.mk (rightMappingSpaceMap p x₀ y₀)) (Iso.refl _) e
      (by simp only [Arrow.mk_hom, Iso.refl_hom, Category.id_comp, key]))).2 hR

/-! ### HTT Proposition 2.4.4.3 in square form -/

variable {C D : SSet.{u}}

/-- The top map `C_{/f} ×_C {X} → C_{/Z} ×_C {X}` of the square in the proof of HTT
Proposition 2.4.4.3: restriction of the edge `f : Y → Z` to its target `Z`, which is
its restriction along `δ 0 : Δ[0] ⟶ Δ[1]`. -/
abbrev cartesianEdgeFiberSquareTop (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber f x ⟶
      simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) x :=
  simplicialOvercategoryFiberRestrict (SSet.stdSimplex.δ (0 : Fin 2)) rfl x

/-- The left map `C_{/f} ×_C {X} → D_{/p(f)} ×_D {p(X)}` of the square in the proof of
HTT Proposition 2.4.4.3: postcomposition with `p`. -/
abbrev cartesianEdgeFiberSquareLeft (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber f x ⟶ simplicialOvercategoryFiber (f ≫ p) (x ≫ p) :=
  simplicialOvercategoryFiberChange f (𝟙 _) p (Category.id_comp _) x

/-- The right map `C_{/Z} ×_C {X} → D_{/p(Z)} ×_D {p(X)}` of the square in the proof of
HTT Proposition 2.4.4.3: postcomposition with `p`. It is the map of right mapping spaces
`Hom^R_C(X, Z) → Hom^R_D(p(X), p(Z))` of Lemma 2.4.4.1. -/
abbrev cartesianEdgeFiberSquareRight (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) x ⟶
      simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p) :=
  simplicialOvercategoryFiberChange (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 _) p
    (by rw [Category.id_comp, Category.assoc]) x

/-- The bottom map `D_{/p(f)} ×_D {p(X)} → D_{/p(Z)} ×_D {p(X)}` of the square in the
proof of HTT Proposition 2.4.4.3: restriction of `p(f)` to its target `p(Z)`. -/
abbrev cartesianEdgeFiberSquareBottom (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber (f ≫ p) (x ≫ p) ⟶
      simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p) :=
  simplicialOvercategoryFiberRestrict (SSet.stdSimplex.δ (0 : Fin 2)) rfl (x ≫ p)

/-- Restricting the diagram and postcomposing with `p` commute on overcategories. -/
private theorem restrict_change_eq (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryRestrict (p := f) (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
        (SSet.stdSimplex.δ (0 : Fin 2)) rfl ≫
      simplicialOvercategoryChange (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p)
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 _) p (by rw [Category.id_comp, Category.assoc]) =
    simplicialOvercategoryPostcomp f p ≫
      simplicialOvercategoryRestrict (p := f ≫ p) (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p)
        (SSet.stdSimplex.δ (0 : Fin 2)) rfl := by
  have h := simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f p ≫=
    pullback.condition
  simpa only [simplicialOvercategoryRelativeComparison_fst_assoc,
    simplicialOvercategoryRelativeComparison_snd_assoc] using h

/-- The square of strict fibers in the proof of HTT Proposition 2.4.4.3 commutes. -/
theorem cartesianEdgeFiberSquare_commSq (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    CommSq (cartesianEdgeFiberSquareTop f x) (cartesianEdgeFiberSquareLeft p f x)
      (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x) := by
  refine ⟨pullback.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, simplicialOvercategoryFiberChange_fst,
      simplicialOvercategoryFiberRestrict_fst, simplicialOvercategoryFiberRestrict_fst_assoc,
      simplicialOvercategoryFiberChange_fst_assoc]
    rw [restrict_change_eq]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The comparison from the target `(C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}) ×_C {X}` of `φ_X`
to the strict pullback of the cospan `C_{/Z} ×_C {X} → D_{/p(Z)} ×_D {p(X)} ←
D_{/p(f)} ×_D {p(X)}`. It is an isomorphism (`isIso_cartesianEdgeFiberPullbackComparison`). -/
def cartesianEdgeFiberPullbackComparison (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    relativeSimplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2)) f p x ⟶
      pullback (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x) :=
  pullback.lift
    (pullback.lift
      (pullback.fst (relativeSimplicialOvercategoryProjection
        (SSet.stdSimplex.δ (0 : Fin 2)) f p) x ≫ pullback.fst _ _)
      (pullback.snd (relativeSimplicialOvercategoryProjection
        (SSet.stdSimplex.δ (0 : Fin 2)) f p) x)
      (by rw [Category.assoc]; exact pullback.condition))
    (pullback.lift
      (pullback.fst (relativeSimplicialOvercategoryProjection
        (SSet.stdSimplex.δ (0 : Fin 2)) f p) x ≫ pullback.snd _ _)
      (pullback.snd (relativeSimplicialOvercategoryProjection
        (SSet.stdSimplex.δ (0 : Fin 2)) f p) x)
      (by
        have h₁ := simplicialOvercategoryRestrict_projection (p := f ≫ p)
          (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (SSet.stdSimplex.δ (0 : Fin 2)) rfl
        have h₂ := simplicialOvercategoryChange_projection
          (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 _) p
          (by rw [Category.id_comp, Category.assoc])
        have h₃ := pullback.condition (f := simplicialOvercategoryChange
          (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 _) p
          (by rw [Category.id_comp, Category.assoc]))
          (g := simplicialOvercategoryRestrict (p := f ≫ p)
            (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (SSet.stdSimplex.δ (0 : Fin 2)) rfl)
        have h₄ : pullback.fst (relativeSimplicialOvercategoryProjection
            (SSet.stdSimplex.δ (0 : Fin 2)) f p) x ≫ pullback.fst _ _ ≫
              simplicialOvercategoryProjection (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) =
            pullback.snd (relativeSimplicialOvercategoryProjection
              (SSet.stdSimplex.δ (0 : Fin 2)) f p) x ≫ x :=
          pullback.condition
        rw [← h₁, Category.assoc, ← reassoc_of% h₃, h₂, reassoc_of% h₄]))
    (pullback.hom_ext (by simp [pullback.condition]) (by simp))

/-- The strict pullback of the cospan of the square is the target of `φ_X`. -/
theorem isIso_cartesianEdgeFiberPullbackComparison (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) : IsIso (cartesianEdgeFiberPullbackComparison p f x) := by
  let qA := pullback.fst (cartesianEdgeFiberSquareRight p f x)
    (cartesianEdgeFiberSquareBottom p f x)
  let qB := pullback.snd (cartesianEdgeFiberSquareRight p f x)
    (cartesianEdgeFiberSquareBottom p f x)
  have hQ : (qA ≫ pullback.fst _ _) ≫ simplicialOvercategoryChange (r := SSet.stdSimplex.δ
      (0 : Fin 2) ≫ f ≫ p) (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 _) p
      (by rw [Category.id_comp, Category.assoc]) =
      (qB ≫ pullback.fst _ _) ≫ simplicialOvercategoryRestrict (p := f ≫ p)
        (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (SSet.stdSimplex.δ (0 : Fin 2)) rfl := by
    have h := pullback.condition (f := cartesianEdgeFiberSquareRight p f x)
      (g := cartesianEdgeFiberSquareBottom p f x) =≫ pullback.fst _ _
    simpa only [Category.assoc, simplicialOvercategoryFiberChange_fst,
      simplicialOvercategoryFiberRestrict_fst] using h
  let rel := pullback.lift _ _ hQ
  have hrel : rel ≫ relativeSimplicialOvercategoryProjection (SSet.stdSimplex.δ (0 : Fin 2)) f p =
      (qA ≫ pullback.snd _ _) ≫ x := by
    rw [relativeSimplicialOvercategoryProjection, pullback.lift_fst_assoc, Category.assoc,
      pullback.condition, Category.assoc]
  refine ⟨pullback.lift rel (qA ≫ pullback.snd _ _) hrel, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [cartesianEdgeFiberPullbackComparison, rel, qA]
      · simp [cartesianEdgeFiberPullbackComparison, rel, qB]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [cartesianEdgeFiberPullbackComparison, rel, qA]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · simp [cartesianEdgeFiberPullbackComparison, rel, qB]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Under the identification of the strict pullback, `φ_X` is the strict gap map of the
square. -/
@[reassoc]
theorem cartesianEdgeFiberComparison_comp_pullbackComparison (p : C ⟶ D)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    cartesianEdgeFiberComparison p f x ≫ cartesianEdgeFiberPullbackComparison p f x =
      pullback.lift (cartesianEdgeFiberSquareTop f x) (cartesianEdgeFiberSquareLeft p f x)
        (cartesianEdgeFiberSquare_commSq p f x).w := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [cartesianEdgeFiberPullbackComparison]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · simp [cartesianEdgeFiberPullbackComparison]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The right map of the square is a Kan fibration (HTT Lemma 2.4.4.1). -/
theorem fibration_cartesianEdgeFiberSquareRight [D.Quasicategory] (p : C ⟶ D)
    [SSet.InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    Fibration (cartesianEdgeFiberSquareRight p f x) :=
  fibration_simplicialOvercategoryFiberChange_of_vertex p _ x _

/-- For one vertex `X`, HTT's square of strict fibers is homotopy Cartesian exactly when
`φ_X` is a homotopy equivalence. This is the second paragraph of the proof of HTT
Proposition 2.4.4.3. -/
theorem isHomotopyCartesian_cartesianEdgeFiberSquare_iff [D.Quasicategory] (p : C ⟶ D)
    [SSet.InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsHomotopyCartesian (cartesianEdgeFiberSquareTop f x) (cartesianEdgeFiberSquareLeft p f x)
        (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f x) := by
  have : C.Quasicategory := SSet.quasicategory_of_innerFibration p
  have := kanComplex_simplicialOvercategoryFiber f x
  have := kanComplex_simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) x
  have := kanComplex_simplicialOvercategoryFiber (f ≫ p) (x ≫ p)
  have := kanComplex_simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p)
  have := fibration_cartesianEdgeFiberSquareRight p f x
  have := isIso_cartesianEdgeFiberPullbackComparison p f x
  rw [isHomotopyCartesian_iff_of_fibration (cartesianEdgeFiberSquare_commSq p f x),
    ← cartesianEdgeFiberComparison_comp_pullbackComparison]
  exact hasSimplicialHomotopyInverse_comp_isIso_iff _ _

/-- HTT Proposition 2.4.4.3. Let `p : C ⟶ D` be an inner fibration of quasicategories
and `f : Y → Z` an edge of `C`. Then `f` is `p`-Cartesian if and only if for every
vertex `X` of `C` the square of Kan complexes
```
C_{/f} ×_C {X} ------> C_{/Z} ×_C {X}
      |                       |
      v                       v
D_{/p(f)} ×_D {p(X)} --> D_{/p(Z)} ×_D {p(X)}
```
is homotopy Cartesian. The horizontal maps restrict `f` and `p(f)` to their targets, and
the vertical maps postcompose with `p`. This is the source's own precise form of condition
(2): it represents `Map_C(X, Y)` by `C_{/f} ×_C {X}` and `Map_C(X, Z)` by the right mapping
space `C_{/Z} ×_C {X} = Hom^R_C(X, Z)`, and similarly in `D`. The right vertical map is a
Kan fibration by Lemma 2.4.4.1, so the square is homotopy Cartesian exactly when `φ_X` is a
homotopy equivalence, and the first paragraph of the proof applies
(`isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison`).
We only assume that `D` is a quasicategory since `C` is then one. -/
theorem isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare [D.Quasicategory]
    (p : C ⟶ D) [SSet.InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPCartesianEdge p f ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ C,
        IsHomotopyCartesian (cartesianEdgeFiberSquareTop f x) (cartesianEdgeFiberSquareLeft p f x)
          (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x) := by
  rw [isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison]
  exact forall_congr' fun x ↦ (isHomotopyCartesian_cartesianEdgeFiberSquare_iff p f x).symm

end

end HigherToposTheory
