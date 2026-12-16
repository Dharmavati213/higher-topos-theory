module

public import HigherToposTheory.Chapter4.LastVertexMap
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Grothendieck constructions of simplices over a cocone

Let `𝒜` be a small category, with objects and morphisms in `Type u`, and let `F : 𝒜 ⥤ SSet`.
The category of simplices of the diagram, `DiagramSimplices F`, is the Grothendieck construction
of `a ↦ Δ/F(a)` along `categoryOfSimplicesFunctor : SSet ⥤ Cat`. Its objects are the pairs
`(a, x)` of an object `a` and a simplex `x : Δ[n] ⟶ F(a)`. A morphism `(a, x) ⟶ (b, y)` is a map
`f : a ⟶ b` with a map `θ : Δ[n] ⟶ Δ[m]` such that `θ ≫ y = x ≫ F(f)`. The Hub plan calls this
category `El F`.

## Main results

* `simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget`: if every `F(a)` is weakly
  contractible, the nerve `N(DiagramSimplices F) ⟶ N(𝒜)` of the projection
  `diagramSimplicesForget F` is a weak homotopy equivalence.
* `diagramSimplicesComparison ι`: a cocone `ι : F ⟶ const Z` induces the comparison functor
  `q : DiagramSimplices F ⥤ Δ/Z`, `(a, x) ↦ x ≫ ι_a`.
* `simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison`: if the strict fibre
  of `q` over every simplex `z : Δ[n] ⟶ Z` has a weakly contractible nerve, then `N(q)` is a weak
  homotopy equivalence. The strict fibre `ComparisonFiber ι z` is the category of pairs `(a, x)`
  with `x : Δ[n] ⟶ F(a)` and `x ≫ ι_a = z`, and of maps `f : a ⟶ a'` with `x ≫ F(f) = x'`. It is
  equivalent to Mathlib's strict fibre `(diagramSimplicesComparison ι).Fiber (mk z)`
  (`comparisonFiberToFiber`), and the theorem is also stated in that form
  (`simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison_of_fiber`).
* `simplicialGeometricWeakEquivalences_diagramSimplices_zigzag`: under both hypotheses, the
  zigzag `N(𝒜) ⟵ N(DiagramSimplices F) ⟶ N(Δ/Z) ⟶ Z` consists of weak homotopy equivalences.
  The second map is `q` followed by the last-vertex map of
  `HigherToposTheory.Chapter4.LastVertexMap` (`diagramSimplicesLastVertex`).
  `diagramSimplicesZigzagIso` is the resulting isomorphism between `N(𝒜)` and `Z` in the homotopy
  category of Kan complexes.
* The map to `Z` and the zigzag isomorphism are natural in the cocone: in its vertex
  (`diagramSimplicesLastVertex_comp_const_map`,
  `diagramSimplicesZigzagIso_hom_comp_toKanHomotopyCategory_map`) and in the diagram
  (`nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex`,
  `diagramSimplicesZigzagIso_comp`).
  The induced functors commute with the projections to `𝒜` (`diagramSimplicesMap_comp_forget`).

## The proofs

The fibre of the projection to `𝒜` over `a` is `Δ/F(a)`. Its nerve is weakly equivalent to
`F(a)` by the last-vertex map, so the shared fibre criterion
`simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget` applies.

For the comparison functor, Quillen's Theorem A (HTT Corollary 4.1.3.3, in the form
`simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow`)
asks for the comma categories `z/q`, `StructuredArrow z q`. An object of `z/q` is `(a, x)` with a
map `θ : z ⟶ q(a, x)` of `Δ/Z`. Restricting `x` along `θ` gives the object `(a, θ ≫ x)` of the
strict fibre, and a map of `z/q` restricts to its map of indices
(`comparisonFiberRestriction`). This is right adjoint to the inclusion of the strict fibre, which
adds the identity of `z` (`comparisonFiberAdjunction`). So the strict fibre is coreflective in
`z/q`, and the two nerves are weakly equivalent. In other words, `q` has cartesian lifts given by
precomposition. Lifts in the other direction, pushing a simplex forward along a map out of
`q(a, x)`, need not exist (the tests give a cocone without them), so the route uses the comma
categories `z/q` and not `q/z`.

The strict fibre is not the full subcategory of objects over `z`: its maps must have identity
simplex component. For example, if `𝒜` is the point and `F = Z = Δ[0]`, then `q` is the identity
of `Δ/Δ[0]` up to isomorphism. The degenerate edge of `Δ[0]` has three endomorphisms in
`Δ/Δ[0]`, but only the identity in its strict fibre.

## Status and sources

HTT does not state these results. They form unit B of the Hebestreit–Heuts–Ruit §6 route to
HTT Proposition 2.2.4.1, tracked in Hub issues #1871 and #1911 of
`higher-category-formalization/synthetic-and-analytic-higher-categories`. The proofs follow no
source text, so this is a **non-source route**. The comparison step is an instance of Quillen's
observation that the fibres of a prefibred functor are coreflective in its comma categories
(*Higher algebraic K-theory I*, §1). The design of that step, with restriction by precomposition
as the right adjoint of the inclusion of the strict fibre, follows a design note by ochachacha on
Hub issue #1911. The results are generic: they use only the Book's Theorem A, its lemmas on nerves
and the last-vertex map. So the module is a candidate for moving to lean-formalizations together
with them (Hub issue #1898).

The strict-fibre hypothesis is not verified here for the cocones that the HHR route needs; that
is later work under Hub issue #1871. The tests verify it for the cocone of a diagram at a
terminal object.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- An `eqToHom` between two simplices of the same dimension is the identity on standard
simplices. -/
theorem CategoryOfSimplices.eqToHom_mk_hom_left {K : SSet.{u}} {n : ℕ}
    {σ τ : (Δ[n] : SSet.{u}) ⟶ K} (h : CategoryOfSimplices.mk σ = CategoryOfSimplices.mk τ) :
    (eqToHom h).hom.left = 𝟙 _ := by
  obtain rfl : σ = τ := eq_of_heq (Sigma.mk.inj h).2
  rfl

/-- An `eqToHom` of `Δ/K` is an `eqToHom` on standard simplices. -/
theorem CategoryOfSimplices.eqToHom_hom_left {K : SSet.{u}} {x y : CategoryOfSimplices K}
    (h : x = y) :
    (eqToHom h).hom.left =
      eqToHom (congrArg (fun w : CategoryOfSimplices K ↦ (Δ[w.dim] : SSet.{u})) h) := by
  subst h
  rfl

/-- The functor `K ↦ Δ/K` from simplicial sets to small categories. A map `f : K ⟶ L` acts by
`CategoryOfSimplices.map f`, which composes simplices with `f`. It lifts the functor
`categoryOfSimplicesNerve : K ↦ N(Δ/K)` of `HigherToposTheory.Chapter4.LastVertexMap` along the
nerve functor (`categoryOfSimplicesFunctor_comp_nerveFunctor`). -/
@[expose, simps]
def categoryOfSimplicesFunctor : SSet.{u} ⥤ Cat.{u, u} where
  obj K := Cat.of (CategoryOfSimplices K)
  map f := (CategoryOfSimplices.map f).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of `K ↦ Δ/K` is `categoryOfSimplicesNerve`, the functor `K ↦ N(Δ/K)`. -/
theorem categoryOfSimplicesFunctor_comp_nerveFunctor :
    categoryOfSimplicesFunctor.{u} ⋙ nerveFunctor = categoryOfSimplicesNerve :=
  rfl

variable {𝒜 : Type u} [Category.{u} 𝒜]

/-- The category of simplices of a diagram `F : 𝒜 ⥤ SSet`, the Grothendieck construction of
`a ↦ Δ/F(a)`. An object is an object `a` of `𝒜` with a simplex `x : Δ[n] ⟶ F(a)`. A morphism
`(a, x) ⟶ (b, y)` is a map `f : a ⟶ b` with a map `θ : Δ[n] ⟶ Δ[m]` such that
`θ ≫ y = x ≫ F(f)`. -/
abbrev DiagramSimplices (F : 𝒜 ⥤ SSet.{u}) : Type u :=
  Grothendieck (F ⋙ categoryOfSimplicesFunctor)

namespace DiagramSimplices

variable {F : 𝒜 ⥤ SSet.{u}}

/-- The object of the category of simplices of `F` given by `a` and `x : Δ[n] ⟶ F(a)`. -/
abbrev mk (a : 𝒜) {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) : DiagramSimplices F :=
  ⟨a, CategoryOfSimplices.mk x⟩

/-- The dimension of the simplex of an object. -/
@[expose]
def dim (X : DiagramSimplices F) : ℕ :=
  X.fiber.1

/-- The simplex `Δ[n] ⟶ F(a)` of an object `(a, x)`. -/
@[expose]
def simplex (X : DiagramSimplices F) : (Δ[X.dim] : SSet.{u}) ⟶ F.obj X.base :=
  X.fiber.2

/-- The map of standard simplices of a morphism `(f, θ)`, that is `θ`. -/
@[expose]
def homLeft {X Y : DiagramSimplices F} (g : X ⟶ Y) : (Δ[X.dim] : SSet.{u}) ⟶ Δ[Y.dim] :=
  g.fiber.hom.left

/-- The dimension of `(a, x)` is that of the simplex `x`. -/
@[simp]
theorem mk_dim (a : 𝒜) {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) : (mk a x).dim = n :=
  rfl

/-- The simplex of `(a, x)` is `x`. -/
@[simp]
theorem mk_simplex (a : 𝒜) {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) : (mk a x).simplex = x :=
  rfl

/-- A morphism `(a, x) ⟶ (b, y)` from `f : a ⟶ b` and `θ` with `θ ≫ y = x ≫ F(f)`. -/
@[expose]
def homMk {X Y : DiagramSimplices F} (f : X.base ⟶ Y.base)
    (θ : (Δ[X.dim] : SSet.{u}) ⟶ Δ[Y.dim]) (w : θ ≫ Y.simplex = X.simplex ≫ F.map f) :
    X ⟶ Y :=
  ⟨f, CategoryOfSimplices.homMk θ w⟩

/-- The map of indices of `homMk f θ w` is `f`. -/
@[simp]
theorem homMk_base {X Y : DiagramSimplices F} (f : X.base ⟶ Y.base)
    (θ : (Δ[X.dim] : SSet.{u}) ⟶ Δ[Y.dim]) (w : θ ≫ Y.simplex = X.simplex ≫ F.map f) :
    (homMk f θ w).base = f :=
  rfl

/-- The map of standard simplices of `homMk f θ w` is `θ`. -/
@[simp]
theorem homLeft_homMk {X Y : DiagramSimplices F} (f : X.base ⟶ Y.base)
    (θ : (Δ[X.dim] : SSet.{u}) ⟶ Δ[Y.dim]) (w : θ ≫ Y.simplex = X.simplex ≫ F.map f) :
    homLeft (homMk f θ w) = θ :=
  rfl

/-- The map of standard simplices of a morphism commutes with the simplices. -/
@[reassoc]
theorem w {X Y : DiagramSimplices F} (g : X ⟶ Y) :
    homLeft g ≫ Y.simplex = X.simplex ≫ F.map g.base :=
  CategoryOfSimplices.w g.fiber

/-- Morphisms of the category of simplices of `F` are determined by their maps of indices and
of standard simplices. -/
theorem hom_ext {X Y : DiagramSimplices F} {g h : X ⟶ Y} (hb : g.base = h.base)
    (hf : homLeft g = homLeft h) : g = h := by
  obtain ⟨gb, gf⟩ := g
  obtain ⟨hb', hf'⟩ := h
  dsimp at hb
  subst hb
  congr
  exact CategoryOfSimplices.hom_ext hf

/-- The identity acts on standard simplices by the identity. -/
@[simp]
theorem homLeft_id (X : DiagramSimplices F) : homLeft (𝟙 X) = 𝟙 _ := by
  have hx : (CategoryOfSimplices.mk (X.simplex ≫ F.map (𝟙 X.base)) :
      CategoryOfSimplices (F.obj X.base)) = CategoryOfSimplices.mk X.simplex := by
    simp
  exact CategoryOfSimplices.eqToHom_mk_hom_left hx

/-- Composition acts on standard simplices by composition. -/
@[simp]
theorem homLeft_comp {X Y W : DiagramSimplices F} (g : X ⟶ Y) (h : Y ⟶ W) :
    homLeft (g ≫ h) = homLeft g ≫ homLeft h := by
  have hx : (CategoryOfSimplices.mk (X.simplex ≫ F.map (g.base ≫ h.base)) :
      CategoryOfSimplices (F.obj W.base)) =
      CategoryOfSimplices.mk ((X.simplex ≫ F.map g.base) ≫ F.map h.base) := by
    simp
  exact (congrArg (· ≫ homLeft g ≫ homLeft h)
    (CategoryOfSimplices.eqToHom_mk_hom_left hx)).trans (Category.id_comp _)

end DiagramSimplices

variable (F : 𝒜 ⥤ SSet.{u})

/-! ### The forgetful functor -/

/-- The projection `(a, x) ↦ a` of the category of simplices of `F` to `𝒜`. -/
abbrev diagramSimplicesForget : DiagramSimplices F ⥤ 𝒜 :=
  Grothendieck.forget (F ⋙ categoryOfSimplicesFunctor)

/-- The fibres of the projection of the category of simplices of `F` are the categories of
simplices `Δ/F(a)`. If every `F(a)` is weakly contractible, then so is every `N(Δ/F(a))` by the
last-vertex map, and the projection `N(DiagramSimplices F) ⟶ N(𝒜)` is a weak homotopy
equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget
    (hF : ∀ a, IsWeaklyContractible (F.obj a)) :
    simplicialGeometricWeakEquivalences
      (nerveMap (diagramSimplicesForget F)) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget _ fun a ↦
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex (F.obj a))).2 (hF a)

/-! ### The comparison functor of a cocone -/

variable {F} {Z : SSet.{u}} (ι : F ⟶ (Functor.const 𝒜).obj Z)

/-- The comparison functor `DiagramSimplices F ⥤ Δ/Z` of a cocone `ι : F ⟶ const Z`. It sends
`(a, x)` to `x ≫ ι_a` and keeps the maps of standard simplices. -/
@[expose, simps! obj map_hom_left]
def diagramSimplicesComparison : DiagramSimplices F ⥤ CategoryOfSimplices Z where
  obj X := CategoryOfSimplices.mk (X.simplex ≫ ι.app X.base)
  map {X Y} g := CategoryOfSimplices.homMk (DiagramSimplices.homLeft g) (by
    dsimp only [CategoryOfSimplices.mk_simplex]
    rw [DiagramSimplices.w_assoc, ι.naturality]
    simp)
  map_id X := CategoryOfSimplices.hom_ext (DiagramSimplices.homLeft_id X)
  map_comp g h := CategoryOfSimplices.hom_ext (DiagramSimplices.homLeft_comp g h)

/-! ### Strict fibres of the comparison functor -/

variable {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ Z)

/-- The simplices `x : Δ[n] ⟶ F(a)` over `z : Δ[n] ⟶ Z`, that is, with `x ≫ ι_a = z`. -/
abbrev ComparisonFiberSimplices (a : 𝒜) : Type u :=
  {x : (Δ[n] : SSet.{u}) ⟶ F.obj a // x ≫ ι.app a = z}

/-- Composing a simplex over `z` with a map of the diagram gives a simplex over `z`. -/
@[expose]
def comparisonFiberMap {a b : 𝒜} (f : a ⟶ b) (x : ComparisonFiberSimplices ι z a) :
    ComparisonFiberSimplices ι z b :=
  ⟨x.1 ≫ F.map f, by
    rw [Category.assoc, ι.naturality]
    simpa using x.2⟩

/-- The functor sending `a` to the set of simplices `x : Δ[n] ⟶ F(a)` over `z : Δ[n] ⟶ Z`. -/
@[expose]
def comparisonFiberFunctor : 𝒜 ⥤ Type u where
  obj a := ComparisonFiberSimplices ι z a
  map f := ↾(comparisonFiberMap ι z f)
  map_id a := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (show x.1 ≫ F.map (𝟙 a) = x.1 by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (show x.1 ≫ F.map (f ≫ g) = (x.1 ≫ F.map f) ≫ F.map g by simp)

/-- The functor `comparisonFiberFunctor` composes simplices with the maps of the diagram. -/
@[simp]
theorem comparisonFiberFunctor_map_coe {a b : 𝒜} (f : a ⟶ b)
    (x : (comparisonFiberFunctor ι z).obj a) :
    ((comparisonFiberFunctor ι z).map f x).1 = x.1 ≫ F.map f :=
  rfl

/-- The strict fibre of the comparison functor over `z : Δ[n] ⟶ Z`, as the category of elements
of `comparisonFiberFunctor ι z`. An object is an object `a` with `x : Δ[n] ⟶ F(a)` such that
`x ≫ ι_a = z`, and a morphism `(a, x) ⟶ (b, y)` is a map `f : a ⟶ b` with `x ≫ F(f) = y`. These
are the objects of `DiagramSimplices F` over `z` and their morphisms over the identity of `z`,
whose maps of standard simplices are identities: `comparisonFiberToFiber` is an equivalence onto
Mathlib's strict fibre. -/
abbrev ComparisonFiber : Type u :=
  (comparisonFiberFunctor ι z).Elements

/-- The inclusion of the strict fibre over `z` into the comma category `z/q`, Mathlib's
`StructuredArrow`. An object `(a, x)` goes to `(a, x)` with the identity of `Δ[n]`. -/
@[expose]
def comparisonFiberInclusion :
    ComparisonFiber ι z ⥤
      StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι) where
  obj e := StructuredArrow.mk (Y := DiagramSimplices.mk e.obj e.val.1)
    (CategoryOfSimplices.homMk (𝟙 _) ((Category.id_comp _).trans e.val.2))
  map {e e'} g := StructuredArrow.homMk
    (DiagramSimplices.homMk g.hom (𝟙 _)
      ((Category.id_comp _).trans (congrArg Subtype.val g.map_val).symm))
    (CategoryOfSimplices.hom_ext (Category.id_comp _))
  map_id e := StructuredArrow.hom_ext _ _
    (DiagramSimplices.hom_ext rfl (DiagramSimplices.homLeft_id _).symm)
  map_comp g g' := StructuredArrow.hom_ext _ _ (DiagramSimplices.hom_ext rfl (by
    rw [StructuredArrow.comp_right, DiagramSimplices.homLeft_comp]
    exact (Category.comp_id (𝟙 _)).symm))

/-- Restriction to the strict fibre: an object `(a, x)` of `DiagramSimplices F` with a map
`θ : z ⟶ q(a, x)` of `Δ/Z` goes to `(a, θ ≫ x)`. -/
@[expose]
def comparisonFiberRestriction :
    StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι) ⥤
      ComparisonFiber ι z where
  obj X := (comparisonFiberFunctor ι z).elementsMk X.right.base
    ⟨X.hom.hom.left ≫ X.right.simplex,
      (Category.assoc _ _ _).trans (CategoryOfSimplices.w X.hom)⟩
  map {X Y} g :=
    { hom := g.right.base
      map_val := Subtype.ext (by
        have h : X.hom.hom.left ≫ DiagramSimplices.homLeft g.right = Y.hom.hom.left :=
          congrArg (fun φ ↦ φ.hom.left) (StructuredArrow.w g)
        change (X.hom.hom.left ≫ X.right.simplex) ≫ F.map g.right.base =
          Y.hom.hom.left ≫ Y.right.simplex
        rw [← h]
        exact (Category.assoc _ _ _).trans ((congrArg (X.hom.hom.left ≫ ·)
          (DiagramSimplices.w g.right).symm).trans (Category.assoc _ _ _).symm)) }

/-- A map from the inclusion of `(a, x)` to `(b, y)` with `θ : z ⟶ q(b, y)` has `θ` as its map of
standard simplices, so it amounts to a map `f : a ⟶ b` with `x ≫ F(f) = θ ≫ y`. -/
@[expose]
def comparisonFiberHomEquiv (e : ComparisonFiber ι z)
    (X : StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι)) :
    ((comparisonFiberInclusion ι z).obj e ⟶ X) ≃ (e ⟶ (comparisonFiberRestriction ι z).obj X) where
  toFun g :=
    { hom := g.right.base
      map_val := Subtype.ext (by
        have h : DiagramSimplices.homLeft g.right = X.hom.hom.left :=
          (Category.id_comp _).symm.trans (congrArg (fun φ ↦ φ.hom.left) (StructuredArrow.w g))
        change e.val.1 ≫ F.map g.right.base = X.hom.hom.left ≫ X.right.simplex
        rw [← h]
        exact (DiagramSimplices.w g.right).symm) }
  invFun f := StructuredArrow.homMk
    (DiagramSimplices.homMk f.hom X.hom.hom.left (congrArg Subtype.val f.map_val).symm)
    (CategoryOfSimplices.hom_ext (Category.id_comp _))
  left_inv g := StructuredArrow.hom_ext _ _ (DiagramSimplices.hom_ext rfl
    ((Category.id_comp _).symm.trans (congrArg (fun φ ↦ φ.hom.left) (StructuredArrow.w g))).symm)
  right_inv f := rfl

/-- **The strict fibre is coreflective in the comma category.** The inclusion of the strict fibre
over `z` into `z/q` is left adjoint to restriction, `(a, x, θ) ↦ (a, θ ≫ x)`. The counit at
`(a, x, θ)` is the identity of `a` with the map `θ` of standard simplices. -/
@[expose]
def comparisonFiberAdjunction : comparisonFiberInclusion ι z ⊣ comparisonFiberRestriction ι z :=
  Adjunction.mkOfHomEquiv
    { homEquiv := comparisonFiberHomEquiv ι z
      homEquiv_naturality_left_symm f g :=
        StructuredArrow.hom_ext _ _ (DiagramSimplices.hom_ext rfl (by
          rw [StructuredArrow.comp_right, DiagramSimplices.homLeft_comp]
          exact (Category.id_comp _).symm))
      homEquiv_naturality_right f g := Functor.Elements.Hom.ext rfl }

/-- The nerve of the inclusion of the strict fibre over `z` into the comma category `z/q` is a
weak homotopy equivalence, since the inclusion is a left adjoint. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_comparisonFiberInclusion :
    simplicialGeometricWeakEquivalences (nerveMap (comparisonFiberInclusion ι z)) :=
  simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction (comparisonFiberAdjunction ι z)

/-- The comma category `z/q` has a weakly contractible nerve exactly when the strict fibre over
`z` does. -/
theorem isWeaklyContractible_nerve_structuredArrow_diagramSimplicesComparison_iff :
    IsWeaklyContractible
        (nerve (StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι))) ↔
      IsWeaklyContractible (nerve (ComparisonFiber ι z)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_comparisonFiberInclusion ι z)).symm

/-- **The comparison map is a weak homotopy equivalence when its strict fibres are weakly
contractible.** If for every simplex `z : Δ[n] ⟶ Z` the strict fibre of the comparison functor
`q : DiagramSimplices F ⥤ Δ/Z` over `z` has a weakly contractible nerve, then `N(q)` is a weak
homotopy equivalence. This is Quillen's Theorem A (HTT Corollary 4.1.3.3) for `q`, because each
comma category `z/q` contains the strict fibre over `z` as a coreflective subcategory. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesComparison ι)) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow _
    fun w ↦ (isWeaklyContractible_nerve_structuredArrow_diagramSimplicesComparison_iff ι
      w.simplex).2 (h w.dim w.simplex)

/-! ### Comparison with Mathlib's strict fibres -/

/-- The strict fibre over `z` as a functor to `DiagramSimplices F`: `(a, x) ↦ (a, x)`, and a map
`f` goes to `f` with the identity of `Δ[n]`. -/
@[expose]
def comparisonFiberToDiagramSimplices : ComparisonFiber ι z ⥤ DiagramSimplices F :=
  comparisonFiberInclusion ι z ⋙ StructuredArrow.proj _ _

/-- The comparison functor is constant at `z` on the strict fibre over `z`. -/
theorem comparisonFiberToDiagramSimplices_comp_diagramSimplicesComparison :
    comparisonFiberToDiagramSimplices ι z ⋙ diagramSimplicesComparison ι =
      (Functor.const _).obj (CategoryOfSimplices.mk z) :=
  have h (e : ComparisonFiber ι z) :
      (comparisonFiberToDiagramSimplices ι z ⋙ diagramSimplicesComparison ι).obj e =
        ((Functor.const _).obj (CategoryOfSimplices.mk z)).obj e :=
    congrArg CategoryOfSimplices.mk e.val.2
  Functor.hext h fun e e' _ ↦ CategoryOfSimplices.hom_heq_of_hom_left_heq (h e) (h e') HEq.rfl

/-- The functor from `ComparisonFiber ι z` to Mathlib's strict fibre
`(diagramSimplicesComparison ι).Fiber (CategoryOfSimplices.mk z)`, whose objects are the objects
of `DiagramSimplices F` sent to `z` and whose morphisms lie over the identity of `z`. It is an
equivalence. -/
@[expose]
def comparisonFiberToFiber :
    ComparisonFiber ι z ⥤ (diagramSimplicesComparison ι).Fiber (CategoryOfSimplices.mk z) :=
  Functor.Fiber.inducedFunctor
    (comparisonFiberToDiagramSimplices_comp_diagramSimplicesComparison ι z)

/-- A morphism between simplices of dimension `n` that lies over the identity of `z` is the
identity on `Δ[n]`. -/
theorem DiagramSimplices.homLeft_eq_id_of_isHomLift {a a' : 𝒜}
    {x : (Δ[n] : SSet.{u}) ⟶ F.obj a} {x' : (Δ[n] : SSet.{u}) ⟶ F.obj a'}
    (φ : DiagramSimplices.mk a x ⟶ DiagramSimplices.mk a' x')
    (hφ : (diagramSimplicesComparison ι).IsHomLift (𝟙 (CategoryOfSimplices.mk z)) φ) :
    DiagramSimplices.homLeft φ = 𝟙 _ := by
  have h := congrArg (fun ψ ↦ ψ.hom.left)
    (IsHomLift.fac' (diagramSimplicesComparison ι) (𝟙 (CategoryOfSimplices.mk z)) φ)
  simp only [CategoryOfSimplices.eqToHom_hom_left, eqToHom_trans, Category.id_comp] at h
  exact h

instance : (comparisonFiberToFiber ι z).Faithful where
  map_injective h := Functor.Elements.Hom.ext
    (congrArg Grothendieck.Hom.base (congrArg Functor.Fiber.fiberInclusion.map h))

instance : (comparisonFiberToFiber ι z).Full where
  map_surjective {e e'} φ := by
    have hφ : DiagramSimplices.homLeft φ.1 = 𝟙 _ :=
      DiagramSimplices.homLeft_eq_id_of_isHomLift ι z φ.1 φ.2
    refine ⟨⟨φ.1.base, Subtype.ext ?_⟩,
      Functor.Fiber.hom_ext (DiagramSimplices.hom_ext rfl hφ.symm)⟩
    have hw := DiagramSimplices.w φ.1
    rw [hφ] at hw
    exact hw.symm.trans (Category.id_comp _)

instance : (comparisonFiberToFiber ι z).EssSurj where
  mem_essImage y := by
    obtain ⟨⟨a, ⟨k, x⟩⟩, hy⟩ := y
    change (⟨k, x ≫ ι.app a⟩ : CategoryOfSimplices Z) = ⟨n, z⟩ at hy
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj hy
    exact ⟨(comparisonFiberFunctor ι z).elementsMk a ⟨x, eq_of_heq hx⟩, ⟨Iso.refl _⟩⟩

/-- `ComparisonFiber ι z` is equivalent to Mathlib's strict fibre of the comparison functor over
`z`. -/
instance : (comparisonFiberToFiber ι z).IsEquivalence where

/-- Mathlib's strict fibre of the comparison functor over `z` has a weakly contractible nerve
exactly when `ComparisonFiber ι z` does. -/
theorem isWeaklyContractible_nerve_fiber_diagramSimplicesComparison_iff :
    IsWeaklyContractible
        (nerve ((diagramSimplicesComparison ι).Fiber (CategoryOfSimplices.mk z))) ↔
      IsWeaklyContractible (nerve (ComparisonFiber ι z)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (comparisonFiberToFiber ι z))).symm

/-- **The comparison map is a weak homotopy equivalence if its strict fibres are weakly
contractible**, for Mathlib's strict fibres `Functor.Fiber`. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison_of_fiber
    (h : ∀ w : CategoryOfSimplices Z,
      IsWeaklyContractible (nerve ((diagramSimplicesComparison ι).Fiber w))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesComparison ι)) :=
  simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison ι fun _ z ↦
    (isWeaklyContractible_nerve_fiber_diagramSimplicesComparison_iff ι z).1 (h _)

/-! ### The zigzag -/

/-- The composite `N(DiagramSimplices F) ⟶ N(Δ/Z) ⟶ Z` of the nerve of the comparison functor
and the last-vertex map. It sends a chain `(a₀, x₀) ⟶ ⋯ ⟶ (aₖ, xₖ)` to the `k`-simplex of `Z`
whose `i`-th vertex is the last vertex of `xᵢ ≫ ι_{aᵢ}`. -/
@[expose]
def diagramSimplicesLastVertex : nerve (DiagramSimplices F) ⟶ Z :=
  nerveMap (diagramSimplicesComparison ι) ≫ categoryOfSimplicesLastVertex Z

/-- If the strict fibres of the comparison functor are weakly contractible, then
`N(DiagramSimplices F) ⟶ N(Δ/Z) ⟶ Z` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex ι) := by
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison ι h)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex Z)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    diagramSimplicesLastVertex, Functor.map_comp]
  infer_instance

/-- **The zigzag `N(𝒜) ⟵ N(DiagramSimplices F) ⟶ Z`.** Let `ι : F ⟶ const Z` be a cocone over a
diagram of weakly contractible simplicial sets whose comparison functor has weakly contractible
strict fibres. Then the projection to `N(𝒜)` and the map to `Z` through `N(Δ/Z)` are both weak
homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_diagramSimplices_zigzag
    (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesForget F)) ∧
      simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex ι) :=
  ⟨simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget F hF,
    simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex ι h⟩

/-- The zigzag `N(𝒜) ⟵ N(DiagramSimplices F) ⟶ Z` as an isomorphism between `N(𝒜)` and `Z` in
the homotopy category of Kan complexes. -/
@[expose]
def diagramSimplicesZigzagIso (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    toKanHomotopyCategory.obj (nerve 𝒜) ≅ toKanHomotopyCategory.obj Z :=
  haveI := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget F hF)
  haveI := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex ι h)
  (asIso (toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget F)))).symm ≪≫
    asIso (toKanHomotopyCategory.map (diagramSimplicesLastVertex ι))

/-- The zigzag isomorphism is the inverse of the projection followed by the map to `Z`. -/
theorem toKanHomotopyCategory_map_forget_comp_diagramSimplicesZigzagIso_hom
    (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget F)) ≫
        (diagramSimplicesZigzagIso ι hF h).hom =
      toKanHomotopyCategory.map (diagramSimplicesLastVertex ι) := by
  simp [diagramSimplicesZigzagIso]

/-! ### Naturality in the cocone -/

section Naturality

variable {Z' : SSet.{u}} (g : Z ⟶ Z')

/-- Composing the cocone with `g : Z ⟶ Z'` composes the comparison functor with `Δ/g`. -/
theorem diagramSimplicesComparison_comp_const_map :
    diagramSimplicesComparison (ι ≫ (Functor.const 𝒜).map g) =
      diagramSimplicesComparison ι ⋙ CategoryOfSimplices.map g :=
  have h (X : DiagramSimplices F) :
      (diagramSimplicesComparison (ι ≫ (Functor.const 𝒜).map g)).obj X =
        (diagramSimplicesComparison ι ⋙ CategoryOfSimplices.map g).obj X :=
    congrArg CategoryOfSimplices.mk (Category.assoc _ _ _).symm
  Functor.hext h fun X Y _ ↦ CategoryOfSimplices.hom_heq_of_hom_left_heq (h X) (h Y) HEq.rfl

/-- The map `N(DiagramSimplices F) ⟶ Z` is natural in the vertex of the cocone. -/
theorem diagramSimplicesLastVertex_comp_const_map :
    diagramSimplicesLastVertex (ι ≫ (Functor.const 𝒜).map g) =
      diagramSimplicesLastVertex ι ≫ g := by
  rw [diagramSimplicesLastVertex, diagramSimplicesComparison_comp_const_map,
    diagramSimplicesLastVertex, Category.assoc, ← categoryOfSimplicesLastVertex_naturality]
  rfl

/-- The zigzag isomorphism is natural in the vertex of the cocone: composing it with
`g : Z ⟶ Z'` gives the zigzag isomorphism of the cocone `ι ≫ g`. -/
theorem diagramSimplicesZigzagIso_hom_comp_toKanHomotopyCategory_map
    (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z)))
    (h' : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z'),
      IsWeaklyContractible (nerve (ComparisonFiber (ι ≫ (Functor.const 𝒜).map g) z))) :
    (diagramSimplicesZigzagIso ι hF h).hom ≫ toKanHomotopyCategory.map g =
      (diagramSimplicesZigzagIso (ι ≫ (Functor.const 𝒜).map g) hF h').hom := by
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget F hF)
  rw [← cancel_epi (toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget F))),
    reassoc_of% toKanHomotopyCategory_map_forget_comp_diagramSimplicesZigzagIso_hom ι hF h,
    toKanHomotopyCategory_map_forget_comp_diagramSimplicesZigzagIso_hom,
    diagramSimplicesLastVertex_comp_const_map, Functor.map_comp]

end Naturality

section DiagramMap

variable {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F)

/-- The functor of categories of simplices induced by a map of diagrams `α : F' ⟶ F`. It sends
`(a, x)` to `(a, x ≫ α_a)`. -/
abbrev diagramSimplicesMap : DiagramSimplices F' ⥤ DiagramSimplices F :=
  Grothendieck.map (Functor.whiskerRight α categoryOfSimplicesFunctor)

/-- The functor induced by a map of diagrams keeps the maps of standard simplices. -/
@[simp]
theorem homLeft_diagramSimplicesMap_map {X Y : DiagramSimplices F'} (g : X ⟶ Y) :
    DiagramSimplices.homLeft ((diagramSimplicesMap α).map g) = DiagramSimplices.homLeft g := by
  have hx : (CategoryOfSimplices.mk ((X.simplex ≫ α.app X.base) ≫ F.map g.base) :
      CategoryOfSimplices (F.obj Y.base)) =
      CategoryOfSimplices.mk ((X.simplex ≫ F'.map g.base) ≫ α.app Y.base) := by
    rw [Category.assoc, Category.assoc, α.naturality]
  change ((eqToHom ((Functor.whiskerRight α categoryOfSimplicesFunctor).naturality
    g.base).symm).toNatTrans.app X.fiber ≫ _).hom.left = _
  rw [Cat.eqToHom_app]
  exact (congrArg (· ≫ DiagramSimplices.homLeft g)
    (CategoryOfSimplices.eqToHom_mk_hom_left hx)).trans (Category.id_comp _)

/-- The functor induced by a map of diagrams commutes with the projections to `𝒜`. -/
theorem diagramSimplicesMap_comp_forget :
    diagramSimplicesMap α ⋙ diagramSimplicesForget F = diagramSimplicesForget F' :=
  rfl

/-- Restricting a cocone along `α : F' ⟶ F` precomposes the comparison functor with the induced
functor of categories of simplices. -/
theorem diagramSimplicesMap_comp_diagramSimplicesComparison :
    diagramSimplicesMap α ⋙ diagramSimplicesComparison ι = diagramSimplicesComparison (α ≫ ι) :=
  have h (X : DiagramSimplices F') :
      (diagramSimplicesMap α ⋙ diagramSimplicesComparison ι).obj X =
        (diagramSimplicesComparison (α ≫ ι)).obj X :=
    congrArg CategoryOfSimplices.mk (Category.assoc _ _ _)
  Functor.hext h fun X Y g ↦ CategoryOfSimplices.hom_heq_of_hom_left_heq (h X) (h Y)
    (heq_of_eq (homLeft_diagramSimplicesMap_map α g))

/-- The map `N(DiagramSimplices F) ⟶ Z` is natural in the diagram. -/
theorem nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex :
    nerveMap (diagramSimplicesMap α) ≫ diagramSimplicesLastVertex ι =
      diagramSimplicesLastVertex (α ≫ ι) := by
  rw [diagramSimplicesLastVertex, diagramSimplicesLastVertex,
    ← diagramSimplicesMap_comp_diagramSimplicesComparison]
  rfl

/-- The zigzag isomorphism does not change when the cocone is restricted along a map of
diagrams `α : F' ⟶ F`. -/
theorem diagramSimplicesZigzagIso_comp
    (hF : ∀ a, IsWeaklyContractible (F.obj a))
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z)))
    (hF' : ∀ a, IsWeaklyContractible (F'.obj a))
    (h' : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber (α ≫ ι) z))) :
    diagramSimplicesZigzagIso (α ≫ ι) hF' h' = diagramSimplicesZigzagIso ι hF h := by
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget F' hF')
  have hforget : nerveMap (diagramSimplicesForget F') =
      nerveMap (diagramSimplicesMap α) ≫ nerveMap (diagramSimplicesForget F) :=
    rfl
  ext
  rw [← cancel_epi (toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget F'))),
    toKanHomotopyCategory_map_forget_comp_diagramSimplicesZigzagIso_hom,
    ← nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex ι α, hforget,
    Functor.map_comp, Functor.map_comp, Category.assoc,
    toKanHomotopyCategory_map_forget_comp_diagramSimplicesZigzagIso_hom]

end DiagramMap

end

end HigherToposTheory
