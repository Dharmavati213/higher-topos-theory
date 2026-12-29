/-
The proof of `enrichedFunctor_pointThickening_eq_constant` follows the
`EnrichedFunctor.ext` argument of `EnrichedOver.constant_comp` in
LeanFormalizations/Quasicategories/EnrichedOverNerve.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
The vertex equivalence `simplicialNerveVertexEquiv` follows the private
`MarkedRealization.evalPoint` (with `point_eq`, here `thickeningPoint_eq`) in
LeanFormalizations/Quasicategories/MarkedRealizationAdjunction.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import LeanFormalizations.Quasicategories.EnrichedOverNerve
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# The ∞-category of spaces

[HTT §1.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=69)
(April 9, 2017, printed pp. 51–52, PDF pp. 69–70) obtains the ∞-category of
spaces as the simplicial nerve of the simplicial category of Kan complexes.

* Definition 1.2.16.1. `KanCat` is Mathlib's full subcategory of `SSet` on the
  Kan complexes. Mathlib enriches each full subcategory of an enriched ordinary
  category by keeping the hom objects, identities and composition of the
  ambient category. So the hom object of `KanCat` from `X` to `Y` is the
  internal hom `(ihom X).obj Y` of `SSet`, that is, the simplicial set of maps
  `functorSimplicialSet X Y` of Notation 1.2.7.2 (`KanCat.sHom_eq`). The
  quasicategory `spaces` is the simplicial nerve of `KanCat`.
* Remark 1.2.16.2. Mathlib shows that an internal hom into a Kan complex is
  Kan, so every hom object of `KanCat` is Kan (`KanCat.kanComplex_sHom`). The
  shared theorem on locally Kan simplicial categories (Proposition 1.1.5.10)
  then makes `spaces` a quasicategory (`spaces.quasicategory`).
* Remark 1.2.16.4 and the universe convention of §1.2.15. The universe U(κ) of
  small sets is modelled by `Type u`, so the small simplicial sets are those in
  `SSet.{u}`. The objects of `KanCat.{u}` form a type in `Type (u + 1)` and its
  hom simplicial sets lie in `SSet.{u}`. Hence the small spaces
  `spaces.{u} = N(KanCat.{u})` form a simplicial set in `SSet.{u + 1}`. It is
  small for the larger universe `Type (u + 1)`, which plays the part of U(κ′)
  for a second inaccessible κ′ > κ. Its vertices do not form a `u`-small type
  (`not_small_spaces`), so it is a large ∞-category: it is not isomorphic to the
  lift of any simplicial set in `SSet.{u}` (`not_exists_iso_uliftFunctor_spaces`).
  The large spaces Ŝ are `largeSpaces.{u} = spaces.{u + 1}` in `SSet.{u + 2}`,
  built from the Kan complexes of `SSet.{u + 1}`. Its vertices are not even
  `(u + 1)`-small (`not_small_largeSpaces`).

Mathlib's Kan complexes include the empty simplicial set, matching HTT's
convention (see `kanComplex_iff_hornFilling`). The vertices of the simplicial
nerve of any simplicial category are its objects
(`simplicialNerveVertexEquiv`). For `spaces` they are the Kan complexes
(`spaces.vertexEquiv`, `spaces.ofKan`). The alternative models of Remark
1.2.16.3 are not formalized.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Limits HomotopicalAlgebra Opposite
open scoped Simplicial
open SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

section SimplicialNerveVertices

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

private theorem thickeningPoint_eq (x : SimplicialThickening (ULift.{v} (Fin 1))) :
    x = ⟨⟨0⟩⟩ := by
  obtain ⟨⟨a⟩⟩ := x
  rw [Subsingleton.elim a 0]

/-- Each simplicial degree of the endomorphism object of the one-point
thickening has at most one element. -/
private theorem thickeningPointHom_subsingleton (x : SimplicialThickening (ULift.{v} (Fin 1)))
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((x ⟶[SSet.{v}] x).obj n) := by
  have hobj : ∀ p q : x ⟶ x, p = q := fun p q ↦
    SimplicialThickening.hom_ext _ _ p q fun t ↦ by
      rw [Subsingleton.elim t x.as]
      exact iff_of_true p.left q.left
  have hhom : ∀ (p q : x ⟶ x) (f g : p ⟶ q), f = g := fun _ _ _ _ ↦
    InducedCategory.hom_ext (Subsingleton.elim _ _)
  refine ⟨fun a b ↦ ?_⟩
  change ComposableArrows (x ⟶ x) n.unop.len at a b
  exact CategoryTheory.Functor.ext (fun _ ↦ hobj _ _) (fun _ _ _ ↦ hhom _ _ _ _)

/-- A simplicial functor out of the thickening of the one-point order is the
constant functor at its unique value. -/
theorem enrichedFunctor_pointThickening_eq_constant
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C) :
    LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{v} _ (F.obj ⟨⟨0⟩⟩) = F := by
  refine EnrichedFunctor.ext SSet.{v} (fun x ↦ by rw [thickeningPoint_eq x]; rfl) fun x y ↦ ?_
  obtain rfl := thickeningPoint_eq x
  obtain rfl := thickeningPoint_eq y
  have h : CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{v} _ =
      𝟙 ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 1))) ⟶[SSet.{v}] ⟨⟨0⟩⟩) := by
    ext n a
    exact (thickeningPointHom_subsingleton _ n).elim _ _
  change (CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{v} (𝟙 (F.obj ⟨⟨0⟩⟩))) ≫ 𝟙 _ = _
  rw [Category.comp_id, eHomEquiv_id, ← F.map_id, ← Category.assoc, h, Category.id_comp]

/-- The vertices of the simplicial nerve of a simplicial category `C` are the
objects of `C`. A vertex is a simplicial functor out of the one-point
thickening, and it corresponds to its value. -/
noncomputable def simplicialNerveVertexEquiv : (SimplicialNerve C) _⦋0⦌ ≃ C where
  toFun F := F.obj ⟨⟨0⟩⟩
  invFun X := LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{v} _ X
  left_inv F := enrichedFunctor_pointThickening_eq_constant C F
  right_inv _ := rfl

end SimplicialNerveVertices

/-- The constant simplicial set on a type is a Kan complex. -/
instance kanComplex_const (A : Type u) :
    SSet.KanComplex ((SimplicialObject.const (Type u)).obj A) := by
  have hT : IsTerminal (C := SSet.{u}) ((SimplicialObject.const (Type u)).obj PUnit.{u + 1}) :=
    Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (isFibrant_iff_of_isTerminal (hT.from _) hT).2 (SSet.fibration_of_const _)

/-- The simplicial category `Kan` of HTT Definition 1.2.16.1: the full
subcategory of `SSet.{u}` on the Kan complexes, with the simplicial enrichment
that Mathlib puts on full subcategories. Its objects form a type in
`Type (u + 1)`, its morphisms lie in `Type u` and its hom objects in
`SSet.{u}`. -/
abbrev KanCat : Type (u + 1) := ObjectProperty.FullSubcategory SSet.KanComplex.{u}

namespace KanCat

/-- A Kan complex regarded as an object of `KanCat`. -/
abbrev of (X : SSet.{u}) [X.KanComplex] : KanCat.{u} := ⟨X, inferInstance⟩

/-- The hom object of `KanCat` from `X` to `Y` is the internal hom `Y^X` of
simplicial sets. -/
theorem sHom_eq (X Y : KanCat.{u}) : (X ⟶[SSet] Y) = (ihom X.obj).obj Y.obj := rfl

/-- The hom object of `KanCat` is the functor simplicial set of
Notation 1.2.7.2. -/
theorem sHom_eq_functorSimplicialSet (X Y : KanCat.{u}) :
    (X ⟶[SSet] Y) = functorSimplicialSet X.obj Y.obj := rfl

/-- HTT Remark 1.2.16.2: every hom object of `KanCat` is a Kan complex. -/
instance kanComplex_sHom (X Y : KanCat.{u}) : (X ⟶[SSet] Y).KanComplex :=
  have : Y.obj.KanComplex := Y.property
  inferInstanceAs ((ihom X.obj).obj Y.obj).KanComplex

end KanCat

/-- The ∞-category `S` of spaces of HTT Definition 1.2.16.1: the simplicial
nerve of `KanCat.{u}`. It is a simplicial set in `SSet.{u + 1}`. In the sense
of Remark 1.2.16.4 these are the small spaces. -/
abbrev spaces : SSet.{u + 1} := SimplicialNerve KanCat.{u}

namespace spaces

/-- HTT Remark 1.2.16.2: the ∞-category of spaces is a quasicategory, by the
shared proof of Proposition 1.1.5.10. -/
instance quasicategory : spaces.{u}.Quasicategory := SimplicialNerve.quasicategory KanCat.{u}

/-- The vertices of `spaces` are the Kan complexes. -/
noncomputable def vertexEquiv : spaces.{u} _⦋0⦌ ≃ KanCat.{u} :=
  simplicialNerveVertexEquiv KanCat.{u}

/-- The vertex of `spaces` given by a Kan complex. -/
noncomputable def ofKan (X : KanCat.{u}) : spaces.{u} _⦋0⦌ := vertexEquiv.symm X

@[simp]
theorem vertexEquiv_ofKan (X : KanCat.{u}) : vertexEquiv (ofKan X) = X := rfl

@[simp]
theorem ofKan_vertexEquiv (x : spaces.{u} _⦋0⦌) : ofKan (vertexEquiv x) = x :=
  vertexEquiv.symm_apply_apply x

/-- The map from `Δ[0]` classifying `ofKan X` is the shared vertex of the
simplicial nerve at `X`. -/
theorem yonedaEquiv_symm_ofKan (X : KanCat.{u}) :
    SSet.yonedaEquiv.symm (ofKan X) =
      LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} X := rfl

end spaces

/-- HTT Remark 1.2.16.4: the ∞-category of small spaces is large. Its vertices
do not form a `u`-small type, since every type in `Type u` is the vertex set of
a Kan complex, namely the constant simplicial set on it. -/
theorem not_small_spaces : ¬ Small.{u} (spaces.{u} _⦋0⦌) := by
  intro h
  have hs : Function.Surjective fun x : spaces.{u} _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌ :=
    fun A ↦ ⟨spaces.ofKan ⟨(SimplicialObject.const (Type u)).obj A, kanComplex_const A⟩, rfl⟩
  exact not_small_type.{u, u} (small_of_surjective hs)

/-- HTT Remark 1.2.16.4: `spaces.{u}` is not small up to isomorphism. It is not
isomorphic to the lift to `SSet.{u + 1}` of any simplicial set in `SSet.{u}`. -/
theorem not_exists_iso_uliftFunctor_spaces :
    ¬ ∃ X : SSet.{u}, Nonempty (spaces.{u} ≅ (SSet.uliftFunctor.{u + 1, u}).obj X) := by
  rintro ⟨X, ⟨e⟩⟩
  exact not_small_spaces.{u} (Small.mk' ((e.app (op ⦋0⦌)).toEquiv.trans Equiv.ulift))

/-- The ∞-category Ŝ of large spaces of HTT Remark 1.2.16.4: the simplicial
nerve of the Kan complexes in `SSet.{u + 1}`. It lies in `SSet.{u + 2}`. -/
abbrev largeSpaces : SSet.{u + 2} := spaces.{u + 1}

/-- HTT Remark 1.2.16.4: the vertices of `largeSpaces.{u}` do not form a
`(u + 1)`-small type, whereas `spaces.{u}` lies in `SSet.{u + 1}`. -/
theorem not_small_largeSpaces : ¬ Small.{u + 1} (largeSpaces.{u} _⦋0⦌) :=
  not_small_spaces.{u + 1}

end HigherToposTheory
