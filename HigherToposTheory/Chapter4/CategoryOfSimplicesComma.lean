module

public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter4.CategoryOfSimplices
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HigherToposTheory.Chapter2.HFinalContractibility

/-!
# The category of simplices as a comma category

Mathlib's category of simplices of a simplicial set `K` is `K.Elementsᵒᵖ` (see
`Mathlib/AlgebraicTopology/SimplicialSet/Simplices.lean`). Left Kan extensions along
`SSet.stdSimplex` are indexed by the comma category `CostructuredArrow SSet.stdSimplex K`, and
that is the model compared here. An object of it is an object `⦋n⦌` of the simplex category
with a map `Δ[n] ⟶ K`, and a morphism is a map `⦋m⦌ ⟶ ⦋n⦌` of the simplex category over `K`.
The Book's `CategoryOfSimplices K` of `HigherToposTheory.Chapter4.CategoryOfSimplices` has the
same objects, indexed by `n : ℕ`, but its morphisms are the maps `Δ[m] ⟶ Δ[n]` of simplicial
sets over `K`. The standard simplex functor is fully faithful by the Yoneda lemma, so the two
categories are equivalent.

* `CategoryOfSimplices.toComma K` recovers a map of the simplex category from a map of standard
  simplices, and `CategoryOfSimplices.fromComma K` applies the standard simplex functor. They
  form the equivalence `CategoryOfSimplices.commaEquivalence K`, so both are final and initial.
* A map `f : K ⟶ L` acts on both sides by postcomposition, and both functors commute with it
  on the nose: `toComma_comp_costructuredArrowMap` and `fromComma_comp_map` hold by `rfl`.
* The morphisms of the comma category lie in `Type 0`. The homotopy theorems for nerves of
  small categories need them in `Type u`, so `CategoryOfSimplices.SmallComma K` lifts them with
  `ULiftHom`. Its nerve is weakly contractible exactly when that of `CategoryOfSimplices K` is.
  For a trivially fibrant `K` this gives
  `CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_of_rlp`.
* A weakly contractible Kan complex is trivially fibrant. The right mapping space
  `Hom^R_X(s, t)` of a quasicategory `X` is a Kan complex, so if it is weakly contractible, then
  the nerves of both models of its category of simplices are weakly contractible.

The comparison, its naturality, the lift of the morphisms and the application to right mapping
spaces are adapted from the Lean check that hora-algebra posted in the review of Book PR #252
(<https://github.com/higher-category-formalization/higher-topos-theory/pull/252>). The
statements for Kan complexes are steps of hora-algebra's proof for right mapping spaces, stated
separately. The additions are the explicit inverse `fromComma` and its naturality.

This is a prerequisite of unit U6 of the Hebestreit–Heuts–Ruit §6 route to HTT Proposition
2.2.4.1. Since `toComma K` is final, colimits over `CostructuredArrow SSet.stdSimplex K`, such as
those computing left Kan extensions along the standard simplex functor, can be taken over
`CategoryOfSimplices K` instead. It is not a statement of HTT.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CategoryOfSimplices

variable {K L : SSet.{u}}

/-! ### The comparison functors -/

/-- The functor from `Δ/K` to the comma category `CostructuredArrow SSet.stdSimplex K`. It sends
`σ : Δ[n] ⟶ K` to itself over `⦋n⦌`, and a map `Δ[m] ⟶ Δ[n]` over `K` to the map `⦋m⦌ ⟶ ⦋n⦌`
of the simplex category that induces it.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
-- Simp lemmas need the implicit objects `(toComma K).obj x` to unfold across module boundaries.
@[expose, implicit_reducible]
def toComma (K : SSet.{u}) : CategoryOfSimplices K ⥤ CostructuredArrow SSet.stdSimplex.{u} K where
  obj x := CostructuredArrow.mk x.simplex
  map f := CostructuredArrow.homMk (stdSimplex.fullyFaithful.preimage f.hom.left) (by simp)
  map_id _ := CostructuredArrow.hom_ext _ _ (by simp [CostructuredArrow.homMk])
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (by simp [CostructuredArrow.homMk])

/-- The functor from the comma category `CostructuredArrow SSet.stdSimplex K` to `Δ/K`. It sends
`σ : Δ[n] ⟶ K` over `⦋n⦌` to itself, and a map `⦋m⦌ ⟶ ⦋n⦌` over `K` to the induced map
`Δ[m] ⟶ Δ[n]`. -/
-- Simp lemmas need the implicit objects `(fromComma K).obj x` to unfold across module boundaries.
@[expose, implicit_reducible]
def fromComma (K : SSet.{u}) :
    CostructuredArrow SSet.stdSimplex.{u} K ⥤ CategoryOfSimplices K where
  obj x := mk (n := x.left.len) x.hom
  map f := homMk (stdSimplex.map f.left) (CostructuredArrow.w f)

/-- The comma object of `σ : Δ[n] ⟶ K` is `σ` over `⦋n⦌`. -/
theorem toComma_obj (x : CategoryOfSimplices K) :
    (toComma K).obj x = CostructuredArrow.mk x.simplex :=
  rfl

/-- The comma object of `σ : Δ[n] ⟶ K` lies over `⦋n⦌`. -/
@[simp]
theorem toComma_obj_left (x : CategoryOfSimplices K) : ((toComma K).obj x).left = ⦋x.dim⦌ :=
  rfl

/-- The comma object of `σ : Δ[n] ⟶ K` is `σ`. -/
@[simp]
theorem toComma_obj_hom (x : CategoryOfSimplices K) : ((toComma K).obj x).hom = x.simplex :=
  rfl

/-- The map of the simplex category of a morphism of `Δ/K` is the preimage of its map of standard
simplices under the standard simplex functor. -/
theorem toComma_map_left {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((toComma K).map f).left = stdSimplex.fullyFaithful.preimage f.hom.left :=
  rfl

/-- The map of the simplex category of a morphism of `Δ/K` induces its map of standard simplices. -/
@[simp]
theorem stdSimplex_map_toComma_map_left {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    stdSimplex.map ((toComma K).map f).left = f.hom.left :=
  stdSimplex.fullyFaithful.map_preimage _

/-- The object of `Δ/K` of a comma object `σ : Δ[n] ⟶ K` over `⦋n⦌` is `σ`. -/
theorem fromComma_obj (x : CostructuredArrow SSet.stdSimplex.{u} K) :
    (fromComma K).obj x = mk (n := x.left.len) x.hom :=
  rfl

/-- The object of `Δ/K` of a comma object over `⦋n⦌` has dimension `n`. -/
@[simp]
theorem fromComma_obj_dim (x : CostructuredArrow SSet.stdSimplex.{u} K) :
    ((fromComma K).obj x).dim = x.left.len :=
  rfl

/-- The object of `Δ/K` of a comma object `σ : Δ[n] ⟶ K` has the map `σ`. -/
@[simp]
theorem fromComma_obj_simplex (x : CostructuredArrow SSet.stdSimplex.{u} K) :
    ((fromComma K).obj x).simplex = x.hom :=
  rfl

/-- The morphism of `Δ/K` of a map of the simplex category over `K` is the induced map of standard
simplices. -/
@[simp]
theorem fromComma_map_hom_left {x y : CostructuredArrow SSet.stdSimplex.{u} K} (f : x ⟶ y) :
    ((fromComma K).map f).hom.left = stdSimplex.map f.left :=
  rfl

/-- `fromComma K` undoes `toComma K` on morphisms. -/
@[simp]
theorem fromComma_map_toComma_map {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    (fromComma K).map ((toComma K).map f) = f :=
  hom_ext (stdSimplex.fullyFaithful.map_preimage _)

/-- `toComma K` undoes `fromComma K` on morphisms. -/
@[simp]
theorem toComma_map_fromComma_map {x y : CostructuredArrow SSet.stdSimplex.{u} K} (f : x ⟶ y) :
    (toComma K).map ((fromComma K).map f) = f :=
  CostructuredArrow.hom_ext _ _ (stdSimplex.fullyFaithful.preimage_map _)

/-! ### The equivalence -/

/-- The category of simplices `Δ/K` is equivalent to the comma category
`CostructuredArrow SSet.stdSimplex K`, with functor `toComma K` and inverse `fromComma K`. The
components of the unit and the counit are identities.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252, which built
the equivalence from `toComma K` with a chosen inverse. -/
@[expose]
def commaEquivalence (K : SSet.{u}) :
    CategoryOfSimplices K ≌ CostructuredArrow SSet.stdSimplex.{u} K where
  functor := toComma K
  inverse := fromComma K
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ hom_ext (by
    change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ stdSimplex.map (stdSimplex.fullyFaithful.preimage f.hom.left)
    simp))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ CostructuredArrow.hom_ext _ _ (by
    change stdSimplex.fullyFaithful.preimage (stdSimplex.{u}.map g.left) ≫ 𝟙 _ = 𝟙 _ ≫ g.left
    simp))
  functor_unitIso_comp x := CostructuredArrow.hom_ext _ _ (by
    change stdSimplex.fullyFaithful.preimage (𝟙 (Δ[x.dim] : SSet.{u})) ≫ 𝟙 _ = 𝟙 _
    simp)

/-- The functor of the equivalence is `toComma K`. -/
@[simp]
theorem commaEquivalence_functor : (commaEquivalence K).functor = toComma K :=
  rfl

/-- The inverse of the equivalence is `fromComma K`. -/
@[simp]
theorem commaEquivalence_inverse : (commaEquivalence K).inverse = fromComma K :=
  rfl

/-- The comparison `toComma K` is an equivalence, so it is full, faithful, essentially surjective,
final and initial.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252, which proved
fullness, faithfulness and essential surjectivity directly. -/
instance isEquivalence_toComma (K : SSet.{u}) : (toComma K).IsEquivalence :=
  (commaEquivalence K).isEquivalence_functor

/-- The inverse comparison `fromComma K` is an equivalence. -/
instance isEquivalence_fromComma (K : SSet.{u}) : (fromComma K).IsEquivalence :=
  (commaEquivalence K).isEquivalence_inverse

/-! ### Naturality in the simplicial set -/

/-- The comparison commutes on the nose with the functors `map f` of `Δ/K` and
`CostructuredArrow.map f` of the comma categories that compose simplices with `f : K ⟶ L`.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem toComma_comp_costructuredArrowMap (f : K ⟶ L) :
    toComma K ⋙ CostructuredArrow.map f = map f ⋙ toComma L :=
  rfl

/-- The inverse comparison commutes on the nose with composition by `f : K ⟶ L`. -/
theorem fromComma_comp_map (f : K ⟶ L) :
    fromComma K ⋙ map f = CostructuredArrow.map f ⋙ fromComma L :=
  rfl

/-! ### The comma model with morphisms in `Type u` -/

/-- The comma category `CostructuredArrow SSet.stdSimplex K` with its morphisms lifted from
`Type 0` to `Type u`, so that it is a small category in the universe of `K`, as the homotopy
theorems for nerves of small categories require.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
abbrev SmallComma (K : SSet.{u}) : Type u :=
  ULiftHom.{u} (CostructuredArrow SSet.stdSimplex.{u} K)

/-- The category of simplices `Δ/K` is equivalent to the comma model `SmallComma K`.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
@[expose]
def smallCommaEquivalence (K : SSet.{u}) : CategoryOfSimplices K ≌ SmallComma K :=
  (commaEquivalence K).trans ULiftHom.equiv

/-! ### Weak contractibility -/

/-- The nerve of the comma model `SmallComma K` is weakly contractible exactly when the nerve of
the category of simplices `Δ/K` is, because equivalences of small categories induce weak homotopy
equivalences of nerves.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem isWeaklyContractible_nerve_smallComma_iff (K : SSet.{u}) :
    IsWeaklyContractible (nerve (SmallComma K)) ↔
      IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (smallCommaEquivalence K).functor)).symm

/-- If `K ⟶ Δ[0]` has the right lifting property against all monomorphisms, then the comma model
`SmallComma K` of the category of simplices has a weakly contractible nerve.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem isWeaklyContractible_nerve_smallComma_of_rlp (K : SSet.{u})
    (hK : (monomorphisms SSet.{u}).rlp (terminal.from K)) :
    IsWeaklyContractible (nerve (SmallComma K)) :=
  (isWeaklyContractible_nerve_smallComma_iff K).2
    (isWeaklyContractible_nerve_categoryOfSimplices_of_rlp K hK)

end CategoryOfSimplices

/-- A weakly contractible Kan complex is trivially fibrant: its map to the point has the right
lifting property against all monomorphisms.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem rlp_monomorphisms_terminal_from_of_isWeaklyContractible (K : SSet.{u}) [K.KanComplex]
    (h : IsWeaklyContractible K) : (monomorphisms SSet.{u}).rlp (terminal.from K) := by
  rw [SSet.rlp_monomorphisms]
  exact (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations K).1 h

/-- A weakly contractible Kan complex has a category of simplices with weakly contractible
nerve.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices_of_kanComplex (K : SSet.{u})
    [K.KanComplex] (h : IsWeaklyContractible K) :
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_rlp K
    (rlp_monomorphisms_terminal_from_of_isWeaklyContractible K h)

/-- The right mapping space `Hom^R_X(s, t)` of vertices of a quasicategory `X` is a Kan complex
(HTT Proposition 1.2.2.3, `rightMappingSpace_kanComplex`). If it is weakly contractible, then its
category of simplices has a weakly contractible nerve.

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices_rightMappingSpace {X : SSet.{u}}
    [X.Quasicategory] (s t : X _⦋0⦌) (h : IsWeaklyContractible (rightMappingSpace s t)) :
    IsWeaklyContractible (nerve (CategoryOfSimplices (rightMappingSpace s t))) :=
  have := rightMappingSpace_kanComplex s t
  isWeaklyContractible_nerve_categoryOfSimplices_of_kanComplex _ h

/-- If the right mapping space `Hom^R_X(s, t)` of vertices of a quasicategory `X` is weakly
contractible, then so is the nerve of the comma model of its category of simplices. hora-algebra
relates this to the categories of simplices used on p. 41 of Hebestreit, Heuts and Ruit, *A short
proof of the straightening theorem* (arXiv:2111.00069v2).

Adapted from the comparison that hora-algebra posted in the review of Book PR #252. -/
theorem CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_rightMappingSpace
    {X : SSet.{u}} [X.Quasicategory] (s t : X _⦋0⦌)
    (h : IsWeaklyContractible (rightMappingSpace s t)) :
    IsWeaklyContractible (nerve (SmallComma (rightMappingSpace s t))) :=
  (isWeaklyContractible_nerve_smallComma_iff _).2
    (isWeaklyContractible_nerve_categoryOfSimplices_rightMappingSpace s t h)

end

end HigherToposTheory
