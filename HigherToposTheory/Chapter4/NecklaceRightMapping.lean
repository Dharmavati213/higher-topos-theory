module

public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter4.CategoryOfSimplices
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices

/-!
# Shaped objects over the right mapping space as a Grothendieck construction

This module sets up the categorical side of the comparison between the right mapping space
`Hom^R_S(s, t)` and the necklace description of the coherent nerve's mapping space, following
Hebestreit, Heuts and Ruit, *A short proof of the straightening theorem* (arXiv:2111.00069),
§6. It is unit U5a of their route to HTT Proposition 2.2.4.1 and is not a statement of HTT.
The necklaces themselves are not constructed here: they enter through an arbitrary family of
shapes, and the contractibility of the necklace categories over the intervals is a hypothesis.

## Doubly pointed objects

A doubly pointed simplicial set `DoublyPointedSSet` is a simplicial set with two vertices,
labelled `0` and `1`. Its morphisms preserve both. For vertices `s` and `t` of `S`, the doubly
pointed objects over `S` sending `0 ↦ s` and `1 ↦ t` form `PtdOver S s t`, the overcategory
of `(S, s, t)` (HHR §6.1). Its objects lie in `Type (u + 1)`.

A family of shapes `real : Shape → DoublyPointedSSet` with `Shape : Type u` cuts out the full
subcategory `ShapedOver real B` of `Over B` on the doubly pointed maps from shapes. Its
objects and morphisms lie in `Type u`, so the homotopy theorems for nerves of small categories
apply. For the necklaces of HHR Definition 6.1, `ShapedOver real (S, s, t)` is the category
`Nec/S_{s,t}`. Its inclusion into `PtdOver S s t` is the fully faithful functor
`ShapedOver.toPtdOver real S s t`. Postcomposition with a doubly pointed map `g : B ⟶ B'` is
the functor `ShapedOver.map real g`, and it is functorial on the nose. If some shape maps
isomorphically to `B`, that object is terminal in `ShapedOver real B`.

## The intervals

The interval `Iⁿ = (Δ[n] ⋆ Δ[0]) / Δ[n]` is `rightMappingInterval n`: the collapsed cone
`rightMappingWeight.obj ⦋n⦌` of the shared library, pointed by the collapsed base and the cone
point. A map `f : Δ[m] ⟶ Δ[n]` induces `rightMappingIntervalMap f : Iᵐ ⟶ Iⁿ`. An `n`-simplex
`σ` of the Book's right mapping space is the same as a doubly pointed map `Iⁿ ⟶ (S, s, t)`
(`rightMappingSimplexEquiv`). The map is the Book's `rightMappingMarkedMap`, whose coherent
realization enters the comparison `rightMappingComparison`. It is natural in `σ`, so the category of
simplices `Δ/Hom^R_S(s, t)` is the category `I•/S_{s,t}` of HHR §6.2.

## The Grothendieck model and HHR Lemma 6.12(b)

`shapedIntervalFunctor real K` sends a simplex `σ : Δ[n] ⟶ K` of any simplicial set `K` to
`ShapedOver real Iⁿ` and a map of simplices to postcomposition with the induced map of
intervals. Its covariant Grothendieck construction is the category of shaped simplices
`ShapedSimplices real K`. For `K = Hom^R_S(s, t)` it is `NecklaceRightMapping real S s t`, the
category `Nec/I•/S_{s,t}` of HHR §6.2 when the shapes are the necklaces. It projects to
`Δ/Hom^R_S(s, t)` by `necklaceRightProjection`, and it maps to `ShapedOver real (S, s, t)` by
`necklaceRightForget`, which composes `NL ⟶ Iⁿ` with `σ`. The lemmas on maps of shapes, such
as `ShapedSimplices.fiberHom_comp_hom_left`, are stated for every `K`. The
`NecklaceRightMapping` versions are their cases `K = Hom^R_S(s, t)`.

The projection of a Grothendieck construction whose fibres have weakly contractible nerves is
a weak homotopy equivalence on nerves, by
`simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget` of
`HigherToposTheory.Chapter4.NerveHomotopyTheorems`. It is the fibre-comma criterion
`simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap` for the transformation to the
constant functor at the point. Applied to the Grothendieck model, this gives the second
statement of HHR Lemma 6.12, called 6.12(b) here: `necklaceRightProjection` is a weak homotopy
equivalence on nerves if every `ShapedOver real Iⁿ` has a weakly contractible nerve. HHR prove
it with Quillen's Theorem A; the fibre-comma criterion is Theorem A for Grothendieck
constructions.

For necklaces this hypothesis is the remaining input. HHR deduce it from the contractibility
of `C[Iⁿ](0, 1) = Qⁿ` and the Dugger–Spivak comparison of `N(Nec/X_{a,b})` with `C[X](a, b)`
(HHR Remark 6.8). The first part is proved here:
`isWeaklyContractible_realizedHom_rightMappingInterval` shows that the Hom from `0` to `1` in
the Book's coherent realization of `Iⁿ` is weakly contractible. It is isomorphic to the
Q-realization of `Δ[n]`, whose projection to `Δ[n]` is a weak homotopy equivalence (HTT
Proposition 2.2.2.7). The comparison itself is not proved here.
-/

public section

open CategoryTheory Limits Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison (source target realizedHom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Doubly pointed simplicial sets -/

/-- A doubly pointed simplicial set: a simplicial set with two marked vertices, labelled `0`
and `1` (HHR §6.1). -/
structure DoublyPointedSSet : Type (u + 1) where
  /-- The underlying simplicial set. -/
  toSSet : SSet.{u}
  /-- The vertex labelled `0`. -/
  src : toSSet _⦋0⦌
  /-- The vertex labelled `1`. -/
  tgt : toSSet _⦋0⦌

namespace DoublyPointedSSet

/-- A map of doubly pointed simplicial sets preserves both marked vertices. -/
@[ext]
structure Hom (X Y : DoublyPointedSSet.{u}) : Type u where
  /-- The underlying map of simplicial sets. -/
  hom : X.toSSet ⟶ Y.toSSet
  map_src : hom.app (op ⦋0⦌) X.src = Y.src
  map_tgt : hom.app (op ⦋0⦌) X.tgt = Y.tgt

attribute [simp] Hom.map_src Hom.map_tgt

@[simps id_hom comp_hom]
instance : Category.{u} DoublyPointedSSet.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toSSet, rfl, rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [f.map_src, g.map_src], by simp [f.map_tgt, g.map_tgt]⟩

/-- Maps of doubly pointed simplicial sets are determined by their maps of simplicial sets. -/
@[ext]
theorem hom_ext {X Y : DoublyPointedSSet.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The map of doubly pointed simplicial sets given by a map preserving both vertices. -/
abbrev homMk {X Y : DoublyPointedSSet.{u}} (f : X.toSSet ⟶ Y.toSSet)
    (h₀ : f.app (op ⦋0⦌) X.src = Y.src) (h₁ : f.app (op ⦋0⦌) X.tgt = Y.tgt) : X ⟶ Y :=
  Hom.mk f h₀ h₁

/-- The map of simplicial sets of `homMk f h₀ h₁` is `f`. -/
@[simp]
theorem homMk_hom {X Y : DoublyPointedSSet.{u}} (f : X.toSSet ⟶ Y.toSSet)
    (h₀ : f.app (op ⦋0⦌) X.src = Y.src) (h₁ : f.app (op ⦋0⦌) X.tgt = Y.tgt) :
    (homMk f h₀ h₁).hom = f :=
  rfl

end DoublyPointedSSet

/-- The doubly pointed simplicial sets over `S` sending `0` to `s` and `1` to `t`, with the
doubly pointed maps over `S` as morphisms. Its objects lie in `Type (u + 1)`. -/
abbrev PtdOver (S : SSet.{u}) (s t : S _⦋0⦌) : Type (u + 1) :=
  Over (DoublyPointedSSet.mk S s t)

/-! ### Shaped objects -/

/-- The full subcategory of `Over B` on the doubly pointed maps `real a ⟶ B` from a family of
shapes. An object is a pair of a shape `a` and a doubly pointed map `real a ⟶ B`. Objects and
morphisms lie in `Type u`. For the necklaces and `B = (S, s, t)` this is the category
`Nec/S_{s,t}` of HHR §6.1. -/
abbrev ShapedOver {Shape : Type u} (real : Shape → DoublyPointedSSet.{u})
    (B : DoublyPointedSSet.{u}) : Type u :=
  InducedCategory (Over B) (fun x : Σ a : Shape, real a ⟶ B ↦ Over.mk x.2)

namespace ShapedOver

variable {Shape : Type u} {real : Shape → DoublyPointedSSet.{u}} {B : DoublyPointedSSet.{u}}

/-- The object of `ShapedOver real B` given by a shape and a doubly pointed map. -/
abbrev mk (a : Shape) (p : real a ⟶ B) : ShapedOver real B :=
  ⟨a, p⟩

/-- The shape of an object of `ShapedOver real B`. -/
abbrev shape (x : ShapedOver real B) : Shape :=
  x.1

/-- The doubly pointed map `real a ⟶ B` of an object of `ShapedOver real B`. -/
abbrev arrow (x : ShapedOver real B) : real x.shape ⟶ B :=
  x.2

/-- The shape of `mk a p` is `a`. -/
@[simp]
theorem mk_shape (a : Shape) (p : real a ⟶ B) : (mk a p).shape = a :=
  rfl

/-- The map of `mk a p` is `p`. -/
@[simp]
theorem mk_arrow (a : Shape) (p : real a ⟶ B) : (mk a p).arrow = p :=
  rfl

/-- A morphism of `ShapedOver real B` from a doubly pointed map of shapes over `B`. -/
abbrev homMk {x y : ShapedOver real B} (f : real x.shape ⟶ real y.shape)
    (w : f ≫ y.arrow = x.arrow) : x ⟶ y :=
  InducedCategory.homMk (Over.homMk f w)

/-- A morphism of `ShapedOver real B` is a map over `B`. -/
@[reassoc (attr := simp)]
theorem w {x y : ShapedOver real B} (f : x ⟶ y) : f.hom.left ≫ y.arrow = x.arrow :=
  Over.w f.hom

/-- Morphisms of `ShapedOver real B` are determined by their maps of shapes. -/
@[ext]
theorem hom_ext {x y : ShapedOver real B} {f g : x ⟶ y} (h : f.hom.left = g.hom.left) : f = g :=
  InducedCategory.hom_ext (Over.OverMorphism.ext h)

/-- The map of shapes of `homMk f w` is `f`. -/
@[simp]
theorem homMk_hom_left {x y : ShapedOver real B} (f : real x.shape ⟶ real y.shape)
    (w : f ≫ y.arrow = x.arrow) : (homMk f w).hom.left = f :=
  rfl

/-- The identity of `ShapedOver real B` is the identity of a shape. -/
@[simp]
theorem id_hom_left (x : ShapedOver real B) : (𝟙 x : x ⟶ x).hom.left = 𝟙 (real x.shape) :=
  rfl

/-- Composition in `ShapedOver real B` is composition of maps of shapes. -/
@[simp]
theorem comp_hom_left {x y z : ShapedOver real B} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom.left = f.hom.left ≫ g.hom.left :=
  rfl

/-- The map of shapes of `eqToHom` is `eqToHom`. -/
theorem eqToHom_hom_left {x y : ShapedOver real B} (h : x = y) :
    (eqToHom h).hom.left = eqToHom (congrArg (fun z : ShapedOver real B ↦ real z.shape) h) := by
  subst h
  rfl

/-- An `eqToHom` between two objects with the same shape is the identity on that shape. -/
theorem eqToHom_mk_hom_left {a : Shape} {p q : real a ⟶ B} (h : p = q) :
    (eqToHom (congrArg (mk a) h)).hom.left = 𝟙 (real a) := by
  subst h
  rfl

/-- If a shape `a` maps isomorphically to `B`, then this map is a terminal object of
`ShapedOver real B`. -/
def isTerminalMk {a : Shape} (e : real a ⟶ B) [IsIso e] : IsTerminal (mk (real := real) a e) :=
  IsTerminal.ofUniqueHom (fun x ↦ homMk (x.arrow ≫ inv e) (by simp)) fun x m ↦
    hom_ext (by rw [homMk_hom_left, ← cancel_mono e, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]; exact w m)

section PtdOver

variable (real) (S : SSet.{u}) (s t : S _⦋0⦌)

/-- The inclusion of the shaped objects over `(S, s, t)` into the doubly pointed simplicial
sets over `(S, s, t)`. It is Mathlib's `inducedFunctor`. -/
@[expose]
def toPtdOver : ShapedOver real (DoublyPointedSSet.mk S s t) ⥤ PtdOver S s t :=
  inducedFunctor _

/-- The inclusion of the shaped objects over `(S, s, t)` is fully faithful. -/
def fullyFaithfulToPtdOver : (toPtdOver real S s t).FullyFaithful :=
  fullyFaithfulInducedFunctor _

instance : (toPtdOver real S s t).Full :=
  (fullyFaithfulToPtdOver real S s t).full

instance : (toPtdOver real S s t).Faithful :=
  (fullyFaithfulToPtdOver real S s t).faithful

end PtdOver

section Map

variable (real) {B' B'' : DoublyPointedSSet.{u}}

/-- The functor `ShapedOver real B ⥤ ShapedOver real B'` of a doubly pointed map
`g : B ⟶ B'`. It composes the map of each object with `g` and keeps the maps of shapes. -/
-- Reducible: simp lemmas about `real x.shape` must see `((map real g).obj x).shape` as
-- `x.shape`.
@[expose, reducible]
def map (g : B ⟶ B') : ShapedOver real B ⥤ ShapedOver real B' where
  obj x := mk x.shape (x.arrow ≫ g)
  map f := homMk f.hom.left (by rw [← Category.assoc, w])

/-- The functor of `g` sends `(a, p)` to `(a, p ≫ g)`. -/
theorem map_obj (g : B ⟶ B') (x : ShapedOver real B) :
    (map real g).obj x = mk x.shape (x.arrow ≫ g) :=
  rfl

/-- The functor of `g` keeps the maps of shapes. -/
@[simp]
theorem map_map_hom_left (g : B ⟶ B') {x y : ShapedOver real B} (f : x ⟶ y) :
    ((map real g).map f).hom.left = f.hom.left :=
  rfl

/-- The functor of the identity is the identity. -/
theorem map_id : map real (𝟙 B) = 𝟭 (ShapedOver real B) :=
  rfl

/-- The functor of a composite is the composite of the functors. -/
theorem map_comp (g : B ⟶ B') (g' : B' ⟶ B'') : map real (g ≫ g') = map real g ⋙ map real g' :=
  rfl

end Map

end ShapedOver

/-! ### The intervals `Iⁿ` -/

section Intervals

open LeanFormalizations.Quasicategories
  (rightMappingWeight rightMappingConeMap rightMappingConeSource rightMappingConeTarget
   rightMappingConeSource_map rightMappingConeTarget_map)

/-- The interval `Iⁿ = (Δ[n] ⋆ Δ[0]) / Δ[n]` of HHR §6.2, pointed by the collapsed base `0`
and the cone point `1`. It is the shared collapsed cone `rightMappingWeight.obj ⦋n⦌`. -/
abbrev rightMappingInterval (n : ℕ) : DoublyPointedSSet.{u} :=
  ⟨rightMappingWeight.obj ⦋n⦌, source ⦋n⦌, target ⦋n⦌⟩

/-- The collapsed cone of a map `f : Δ[m] ⟶ Δ[n]` preserves the collapsed base. -/
theorem rightMappingConeMap_app_src {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (rightMappingConeMap f).app (op ⦋0⦌) (rightMappingInterval.{u} m).src =
      (rightMappingInterval n).src := by
  change (rightMappingConeMap f).app (op ⦋0⦌) (yonedaEquiv (rightMappingConeSource Δ[m])) =
    yonedaEquiv (rightMappingConeSource Δ[n])
  rw [← yonedaEquiv_comp, rightMappingConeSource_map]

/-- The collapsed cone of a map `f : Δ[m] ⟶ Δ[n]` preserves the cone point. -/
theorem rightMappingConeMap_app_tgt {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (rightMappingConeMap f).app (op ⦋0⦌) (rightMappingInterval.{u} m).tgt =
      (rightMappingInterval n).tgt := by
  change (rightMappingConeMap f).app (op ⦋0⦌) (yonedaEquiv (rightMappingConeTarget Δ[m])) =
    yonedaEquiv (rightMappingConeTarget Δ[n])
  rw [← yonedaEquiv_comp, rightMappingConeTarget_map]

/-- The doubly pointed map `Iᵐ ⟶ Iⁿ` of a map `f : Δ[m] ⟶ Δ[n]`: the map of collapsed cones. -/
@[expose]
def rightMappingIntervalMap {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingInterval.{u} m ⟶ rightMappingInterval n :=
  DoublyPointedSSet.homMk (rightMappingConeMap f) (rightMappingConeMap_app_src f)
    (rightMappingConeMap_app_tgt f)

/-- The map of simplicial sets of `rightMappingIntervalMap f` is the map of collapsed cones. -/
@[simp]
theorem rightMappingIntervalMap_hom {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (rightMappingIntervalMap f).hom = rightMappingConeMap f :=
  rfl

/-- On standard simplices `rightMappingIntervalMap` is the cosimplicial structure of the shared
`rightMappingWeight`. -/
theorem rightMappingIntervalMap_stdSimplex_map {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (rightMappingIntervalMap (stdSimplex.{u}.map k)).hom = rightMappingWeight.map k :=
  rfl

/-- Every map of standard simplices is the image of a map of `SimplexCategory`. -/
theorem exists_stdSimplex_map {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    ∃ k : ⦋m⦌ ⟶ ⦋n⦌, stdSimplex.map k = f :=
  ⟨_, stdSimplex.fullyFaithful.map_preimage f⟩

/-- The interval map of the identity is the identity. -/
@[simp]
theorem rightMappingIntervalMap_id (n : ℕ) :
    rightMappingIntervalMap (𝟙 (Δ[n] : SSet.{u})) = 𝟙 (rightMappingInterval n) := by
  ext : 1
  exact (congrArg rightMappingConeMap
    (CategoryTheory.Functor.map_id stdSimplex.{u} ⦋n⦌).symm).trans (rightMappingWeight.map_id ⦋n⦌)

/-- The interval map of a composite is the composite of the interval maps. -/
@[simp]
theorem rightMappingIntervalMap_comp {m n p : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (g : (Δ[n] : SSet.{u}) ⟶ Δ[p]) :
    rightMappingIntervalMap (f ≫ g) = rightMappingIntervalMap f ≫ rightMappingIntervalMap g := by
  obtain ⟨k, rfl⟩ := exists_stdSimplex_map f
  obtain ⟨l, rfl⟩ := exists_stdSimplex_map g
  ext : 1
  rw [← Functor.map_comp, rightMappingIntervalMap_stdSimplex_map, rightMappingWeight.map_comp]
  rfl

end Intervals

/-! ### Simplices of the right mapping space as doubly pointed maps -/

section Simplices

variable {S : SSet.{u}} {s t : S _⦋0⦌}

/-- The doubly pointed map `Iⁿ ⟶ (S, s, t)` of an `n`-simplex of the right mapping space. Its
map of simplicial sets is the Book's `rightMappingMarkedMap`, which the comparison
`rightMappingComparison` realizes. -/
@[expose]
def rightMappingSimplexHom {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    rightMappingInterval.{u} n ⟶ DoublyPointedSSet.mk S s t :=
  DoublyPointedSSet.homMk (rightMappingMarkedMap s t σ) (rightMappingMarkedMap_source s t σ)
    (rightMappingMarkedMap_target s t σ)

/-- The map of simplicial sets of `rightMappingSimplexHom σ` is the marked map of `σ`. -/
@[simp]
theorem rightMappingSimplexHom_hom {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    (rightMappingSimplexHom σ).hom = rightMappingMarkedMap s t σ :=
  rfl

/-- The doubly pointed maps of simplices are natural: restricting `σ` along `f : Δ[m] ⟶ Δ[n]`
precomposes its map with `rightMappingIntervalMap f`. -/
@[reassoc (attr := simp)]
theorem rightMappingIntervalMap_comp_rightMappingSimplexHom {m n : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    rightMappingIntervalMap f ≫ rightMappingSimplexHom σ = rightMappingSimplexHom (f ≫ σ) := by
  ext : 1
  refine Eq.trans ?_ (congrArg (fun a ↦ (Quasicategories.rightMappingSpaceConeEquiv _ s t a).val)
    (Category.assoc f σ (rightMappingSpaceIso s t).hom)).symm
  exact (Quasicategories.rightMappingSpaceConeEquiv_pre s t f
    (σ ≫ (rightMappingSpaceIso s t).hom)).symm

/-- The vertex `0` of a doubly pointed map from `Iⁿ`, as a condition on the collapsed base. -/
theorem rightMappingConeSource_comp_hom {n : ℕ}
    (g : rightMappingInterval.{u} n ⟶ DoublyPointedSSet.mk S s t) :
    Quasicategories.rightMappingConeSource (Δ[n] : SSet.{u}) ≫ g.hom = SSet.const s := by
  apply yonedaEquiv.injective
  exact (yonedaEquiv_comp (Quasicategories.rightMappingConeSource Δ[n]) g.hom).trans
    (g.map_src.trans (yonedaEquiv_const s).symm)

/-- The vertex `1` of a doubly pointed map from `Iⁿ`, as a condition on the cone point. -/
theorem rightMappingConeTarget_comp_hom {n : ℕ}
    (g : rightMappingInterval.{u} n ⟶ DoublyPointedSSet.mk S s t) :
    Quasicategories.rightMappingConeTarget (Δ[n] : SSet.{u}) ≫ g.hom = SSet.const t := by
  apply yonedaEquiv.injective
  exact (yonedaEquiv_comp (Quasicategories.rightMappingConeTarget Δ[n]) g.hom).trans
    (g.map_tgt.trans (yonedaEquiv_const t).symm)

/-- The `n`-simplices of the right mapping space `Hom^R_S(s, t)` are the doubly pointed maps
`Iⁿ ⟶ (S, s, t)`. This is the identification of `Δ/Hom^R_S(s, t)` with `I•/S_{s,t}` in
HHR §6.2. -/
@[expose]
def rightMappingSimplexEquiv (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) ≃
      (rightMappingInterval.{u} n ⟶ DoublyPointedSSet.mk S s t) where
  toFun := rightMappingSimplexHom
  invFun g := (Quasicategories.rightMappingSpaceConeEquiv _ s t).symm
    ⟨g.hom, rightMappingConeSource_comp_hom g, rightMappingConeTarget_comp_hom g⟩ ≫
      (rightMappingSpaceIso s t).inv
  left_inv σ := by
    change (Quasicategories.rightMappingSpaceConeEquiv _ s t).symm
      (Quasicategories.rightMappingSpaceConeEquiv _ s t (σ ≫ (rightMappingSpaceIso s t).hom)) ≫
        (rightMappingSpaceIso s t).inv = σ
    rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv g := by
    ext : 1
    change (Quasicategories.rightMappingSpaceConeEquiv _ s t
      (((Quasicategories.rightMappingSpaceConeEquiv _ s t).symm
        ⟨g.hom, rightMappingConeSource_comp_hom g, rightMappingConeTarget_comp_hom g⟩ ≫
          (rightMappingSpaceIso s t).inv) ≫ (rightMappingSpaceIso s t).hom)).val = g.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]

/-- The equivalence sends a simplex to its doubly pointed map. -/
@[simp]
theorem rightMappingSimplexEquiv_apply {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    rightMappingSimplexEquiv n σ = rightMappingSimplexHom σ :=
  rfl

/-- Mapping a simplex into a new ambient simplicial set postcomposes its pointed map: the
doubly pointed map of `σ ≫ rightMappingSpaceMap f x y` is that of `σ` followed by `f`.
Contributed by hora-algebra in the review of PR #253. The proof transports along
`rightMappingSpaceIso_naturality` and applies the shared
`Quasicategories.rightMappingSpaceConeEquiv_post`. -/
theorem rightMappingSimplexHom_postcomp {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    rightMappingSimplexHom (σ ≫ rightMappingSpaceMap f x y) =
      rightMappingSimplexHom σ ≫ DoublyPointedSSet.homMk f rfl rfl := by
  apply DoublyPointedSSet.hom_ext
  change (Quasicategories.rightMappingSpaceConeEquiv _ _ _
    ((σ ≫ rightMappingSpaceMap f x y) ≫ _)).val =
      (Quasicategories.rightMappingSpaceConeEquiv _ x y (σ ≫ (rightMappingSpaceIso x y).hom)).val ≫
        f
  rw [Category.assoc, rightMappingSpaceIso_naturality, ← Category.assoc]
  exact Quasicategories.rightMappingSpaceConeEquiv_post f x y _

end Simplices

/-! ### The Grothendieck model -/

section Grothendieck

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u})

/-- The functor `Δ/K ⥤ Cat` sending a simplex `σ : Δ[n] ⟶ K` to the shaped objects over the
interval `Iⁿ`, and a map of simplices `f : Δ[m] ⟶ Δ[n]` to postcomposition with
`rightMappingIntervalMap f`. Only the dimensions of the simplices enter. -/
-- Reducible: the fibres and transition functors must unfold to `ShapedOver` and
-- `ShapedOver.map` when `simp` compares maps of shapes in the Grothendieck construction.
@[expose, reducible]
def shapedIntervalFunctor (K : SSet.{u}) : CategoryOfSimplices K ⥤ Cat.{u, u} where
  obj x := Cat.of (ShapedOver real (rightMappingInterval x.dim))
  map f := (ShapedOver.map real (rightMappingIntervalMap f.hom.left)).toCatHom
  map_id x := Cat.ext ((congrArg (ShapedOver.map real) (rightMappingIntervalMap_id x.dim)).trans
    (ShapedOver.map_id real))
  map_comp f g := Cat.ext ((congrArg (ShapedOver.map real)
    (rightMappingIntervalMap_comp f.hom.left g.hom.left)).trans (ShapedOver.map_comp real _ _))

/-- The fibre of `shapedIntervalFunctor real K` over `σ` is `ShapedOver real Iⁿ`. -/
theorem shapedIntervalFunctor_obj (K : SSet.{u}) (x : CategoryOfSimplices K) :
    (shapedIntervalFunctor real K).obj x = Cat.of (ShapedOver real (rightMappingInterval x.dim)) :=
  rfl

/-- A map of simplices acts on fibres by postcomposition with the induced interval map. -/
theorem shapedIntervalFunctor_map (K : SSet.{u}) {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((shapedIntervalFunctor real K).map f).toFunctor =
      ShapedOver.map real (rightMappingIntervalMap f.hom.left) :=
  rfl

/-- The category of shaped simplices over `K`: the Grothendieck construction of
`σ ↦ ShapedOver real Iⁿ` over the category of simplices `Δ/K`. An object is a simplex
`σ : Δ[n] ⟶ K` with a shaped object `real a ⟶ Iⁿ`. For `K = Hom^R_S(s, t)` it is
`NecklaceRightMapping real S s t`, the category `Nec/I•/S_{s,t}` of HHR §6.2. -/
abbrev ShapedSimplices (K : SSet.{u}) : Type u :=
  Grothendieck (shapedIntervalFunctor real K)

section ShapedSimplices

variable {real} {K : SSet.{u}}

/-- The map of shaped objects over the interval of a morphism of shaped simplices, after
postcomposition with the interval map of its map of simplices. -/
abbrev ShapedSimplices.fiberHom {X Y : ShapedSimplices real K} (f : X ⟶ Y) :
    ShapedOver.mk (real := real) X.fiber.shape
        (X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left) ⟶ Y.fiber :=
  f.fiber

/-- The map of shapes of a morphism of shaped simplices lies over the interval map of its map of
simplices. -/
theorem ShapedSimplices.fiberHom_w {X Y : ShapedSimplices real K} (f : X ⟶ Y) :
    (fiberHom f).hom.left ≫ Y.fiber.arrow =
      X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left :=
  ShapedOver.w _

/-- The map of shapes of an identity of shaped simplices is the identity. -/
theorem ShapedSimplices.fiberHom_id_hom_left (X : ShapedSimplices real K) :
    (fiberHom (𝟙 X)).hom.left = 𝟙 (real X.fiber.shape) := by
  dsimp only [fiberHom]
  rw [Grothendieck.id_fiber]
  have h : X.fiber.arrow ≫ rightMappingIntervalMap (𝟙 X.base : X.base ⟶ X.base).hom.left =
      X.fiber.arrow := by
    rw [CategoryOfSimplices.id_hom_left, rightMappingIntervalMap_id, Category.comp_id]
  exact ShapedOver.eqToHom_mk_hom_left h

/-- The map of shapes of a composite of shaped simplices is the composite of the maps of
shapes. -/
theorem ShapedSimplices.fiberHom_comp_hom_left {X Y Z : ShapedSimplices real K} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (fiberHom (f ≫ g)).hom.left = (fiberHom f).hom.left ≫ (fiberHom g).hom.left := by
  dsimp only [fiberHom]
  rw [Grothendieck.comp_fiber]
  have h : X.fiber.arrow ≫ rightMappingIntervalMap (f.base ≫ g.base).hom.left =
      (X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left) ≫
        rightMappingIntervalMap g.base.hom.left := by
    rw [CategoryOfSimplices.comp_hom_left, rightMappingIntervalMap_comp, Category.assoc]
  exact (congrArg (· ≫ (fiberHom f).hom.left ≫ (fiberHom g).hom.left)
    (ShapedOver.eqToHom_mk_hom_left h)).trans (Category.id_comp _)

end ShapedSimplices

/-- The Grothendieck model of the necklaces over the right mapping space. An object is a simplex
`σ : Δ[n] ⟶ Hom^R_S(s, t)` together with a shaped object `real a ⟶ Iⁿ` over the interval. A
morphism is a map `f` of simplices and a doubly pointed map of shapes over `Iⁿ` after
postcomposition with `rightMappingIntervalMap f`. When the shapes are the necklaces, this is
the category `Nec/I•/S_{s,t}` of HHR §6.2. -/
abbrev NecklaceRightMapping (S : SSet.{u}) (s t : S _⦋0⦌) : Type u :=
  Grothendieck (shapedIntervalFunctor real (rightMappingSpace s t))

variable (S : SSet.{u}) (s t : S _⦋0⦌)

/-- The projection of the Grothendieck model to the category of simplices `Δ/Hom^R_S(s, t)`,
which is the category `I•/S_{s,t}` of HHR §6.2. -/
abbrev necklaceRightProjection :
    NecklaceRightMapping real S s t ⥤ CategoryOfSimplices (rightMappingSpace s t) :=
  Grothendieck.forget _

/-- The shaped object over the interval of an object of the Grothendieck model. -/
abbrev NecklaceRightMapping.fiberObj (X : NecklaceRightMapping real S s t) :
    ShapedOver real (rightMappingInterval X.base.dim) :=
  X.fiber

/-- The doubly pointed map of shapes over the interval of a morphism of the Grothendieck
model. It is `ShapedSimplices.fiberHom` for `K = Hom^R_S(s, t)`. -/
abbrev NecklaceRightMapping.fiberHom {X Y : NecklaceRightMapping real S s t} (f : X ⟶ Y) :
    ShapedOver.mk (real := real) (NecklaceRightMapping.fiberObj real S s t X).shape
        ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫
          rightMappingIntervalMap f.base.hom.left) ⟶
      NecklaceRightMapping.fiberObj real S s t Y :=
  ShapedSimplices.fiberHom f

/-- The map of shapes of an identity of the Grothendieck model is the identity. It is
`ShapedSimplices.fiberHom_id_hom_left` for `K = Hom^R_S(s, t)`. -/
theorem NecklaceRightMapping.fiberHom_id_hom_left (X : NecklaceRightMapping real S s t) :
    (NecklaceRightMapping.fiberHom real S s t (𝟙 X)).hom.left = 𝟙 _ :=
  ShapedSimplices.fiberHom_id_hom_left X

/-- The map of shapes of a composite in the Grothendieck model is the composite of the maps of
shapes. It is `ShapedSimplices.fiberHom_comp_hom_left` for `K = Hom^R_S(s, t)`. -/
theorem NecklaceRightMapping.fiberHom_comp_hom_left {X Y Z : NecklaceRightMapping real S s t}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (NecklaceRightMapping.fiberHom real S s t (f ≫ g)).hom.left =
      (NecklaceRightMapping.fiberHom real S s t f).hom.left ≫
        (NecklaceRightMapping.fiberHom real S s t g).hom.left :=
  ShapedSimplices.fiberHom_comp_hom_left f g

/-- The forgetful functor from the Grothendieck model to the shaped objects over `(S, s, t)`.
It sends `real a ⟶ Iⁿ` over `σ` to the composite `real a ⟶ Iⁿ ⟶ (S, s, t)` with the doubly
pointed map of `σ`, and keeps the maps of shapes. This is the functor
`Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}` of HHR §6.2. -/
-- Reducible: simp lemmas about `real x.shape` must see `((necklaceRightForget ..).obj X).shape`
-- as the shape of the fibre of `X`.
@[expose, reducible]
def necklaceRightForget :
    NecklaceRightMapping real S s t ⥤ ShapedOver real (DoublyPointedSSet.mk S s t) where
  obj X := ShapedOver.mk (NecklaceRightMapping.fiberObj real S s t X).shape
    ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫ rightMappingSimplexHom X.base.simplex)
  map {X Y} f := ShapedOver.homMk (NecklaceRightMapping.fiberHom real S s t f).hom.left (by
    have hw : (NecklaceRightMapping.fiberHom real S s t f).hom.left ≫
        (NecklaceRightMapping.fiberObj real S s t Y).arrow =
          (NecklaceRightMapping.fiberObj real S s t X).arrow ≫
            rightMappingIntervalMap f.base.hom.left :=
      ShapedOver.w _
    change (NecklaceRightMapping.fiberHom real S s t f).hom.left ≫
        (NecklaceRightMapping.fiberObj real S s t Y).arrow ≫
          rightMappingSimplexHom Y.base.simplex =
      (NecklaceRightMapping.fiberObj real S s t X).arrow ≫ rightMappingSimplexHom X.base.simplex
    rw [← Category.assoc, hw, Category.assoc, rightMappingIntervalMap_comp_rightMappingSimplexHom,
      CategoryOfSimplices.w])
  map_id X := ShapedOver.hom_ext (NecklaceRightMapping.fiberHom_id_hom_left real S s t X)
  map_comp f g := ShapedOver.hom_ext (NecklaceRightMapping.fiberHom_comp_hom_left real S s t f g)

/-- The forgetful functor composes the map of shapes with the doubly pointed map of `σ`. -/
theorem necklaceRightForget_obj (X : NecklaceRightMapping real S s t) :
    (necklaceRightForget real S s t).obj X =
      ShapedOver.mk (NecklaceRightMapping.fiberObj real S s t X).shape
        ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫
          rightMappingSimplexHom X.base.simplex) :=
  rfl

/-- The forgetful functor keeps the maps of shapes. -/
@[simp]
theorem necklaceRightForget_map_hom_left {X Y : NecklaceRightMapping real S s t} (f : X ⟶ Y) :
    ((necklaceRightForget real S s t).map f).hom.left =
      (NecklaceRightMapping.fiberHom real S s t f).hom.left :=
  rfl

end Grothendieck

/-! ### HHR Lemma 6.12(b) -/

/-- HHR Lemma 6.12(b), the second statement of the lemma, with the necklace input as a
hypothesis. If for every `n` the shaped
objects over the interval `Iⁿ` form a category with weakly contractible nerve, then the
projection from the Grothendieck model `NecklaceRightMapping real S s t` to the category of
simplices `Δ/Hom^R_S(s, t)` is a weak homotopy equivalence on nerves.

For the necklaces, the hypothesis is the contractibility of `N(Nec/Iⁿ_{0,1})`. HHR obtain it
from Remark 6.8 and the contractibility of `C[Iⁿ](0, 1)`, which is
`isWeaklyContractible_realizedHom_rightMappingInterval`. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection {Shape : Type u}
    (real : Shape → DoublyPointedSSet.{u}) (S : SSet.{u}) (s t : S _⦋0⦌)
    (h : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightProjection real S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget _ fun x ↦ h x.dim

/-! ### The contractibility of `Qⁿ` -/

/-- The Hom from `0` to `1` in the Book's coherent realization of the interval `Iⁿ`, written
`C[Iⁿ](0, 1) = Qⁿ` in HHR §6.2, is weakly contractible. By
`rightMappingRealizationStdSimplexIso` it is isomorphic to the Q-realization of `Δ[n]`, whose
projection to `Δ[n]` is a weak homotopy equivalence by HTT Proposition 2.2.2.7
(`coherentRightMappingProjection_geometricWeakEquivalence`).

This is the input for the necklace hypothesis of
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection`, through the comparison
of `N(Nec/Iⁿ_{0,1})` with `C[Iⁿ](0, 1)` in HHR Remark 6.8. -/
theorem isWeaklyContractible_realizedHom_rightMappingInterval (n : ℕ) :
    IsWeaklyContractible (realizedHom coherentRealization.{u} coherentRealizationObjectsIso
      (rightMappingInterval.{u} n).src (rightMappingInterval n).tgt) := by
  have h : IsWeaklyContractible (rightMappingRealization.{u}.obj Δ[n]) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (coherentRightMappingProjection_geometricWeakEquivalence Δ[n])).2
      (simplicialGeometricWeakEquivalences_stdSimplex _)
  exact (isWeaklyContractible_iff_of_iso ((Quasicategories.rightMappingRealizationStdSimplexIso
    coherentRealization coherentRealizationObjectsIso).app ⦋n⦌)).1 h

end

end HigherToposTheory
