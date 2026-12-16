module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Categories of simplices of trivially fibrant simplicial sets

The category of simplices `Δ/K` of a simplicial set `K` has the maps `σ : Δ[n] ⟶ K` as
objects and the maps of simplicial sets over `K` between them as morphisms. Here it is the
full subcategory of `Over K` on the standard simplices, indexed by pairs `(n, σ)`. Its
objects and morphisms lie in `Type u`, so the homotopy theorems for nerves of small
categories in `HigherToposTheory.Chapter4.NerveHomotopyTheorems` apply to it. By the Yoneda
lemma its morphisms `Δ[m] ⟶ Δ[n]` are the maps `⦋m⦌ ⟶ ⦋n⦌` of the simplex category.

## The cone argument

Suppose that the inclusion `K ⟶ K ⋆ Δ[0]` of `K` into its right cone has a retraction
`h : K ⋆ Δ[0] ⟶ K`. Through `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`, a simplex `σ : Δ[n] ⟶ K` extends to
the cone simplex `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0] ⟶ K ⋆ Δ[0] ⟶ K`, functorially in `σ`. The face
`Δ[n] ⟶ Δ[n] ⋆ Δ[0]` is a map over `K` from `σ` to its cone simplex, because `h` restricts
to the identity of `K`. The cone point `Δ[0] ⟶ Δ[n] ⋆ Δ[0]` is a map over `K` from the
vertex `apex h` of `K` to the cone simplex. These maps are natural, so the identity functor
of `Δ/K` is joined to the constant functor at `apex h` by a zigzag of natural
transformations. The nerve of such a category is weakly contractible, because the nerve of
a natural transformation is a simplicial homotopy (Quillen, *Higher algebraic K-theory I*,
§1, Proposition 2).

If `K ⟶ Δ[0]` has the right lifting property against all monomorphisms, then such a
retraction exists: the inclusion of `K` into its right cone is a monomorphism, and `h` is a
lift in the square from it to `K ⟶ Δ[0]`. For example, the walking coherent isomorphism has
this lifting property. The property is not necessary: the standard simplex `Δ[n]` is not a
Kan complex for `n ≥ 1`, but the degeneracy at its last vertex is a retraction of its right
cone.

This is unit U5c of the Hebestreit–Heuts–Ruit §6 route to HTT Proposition 2.2.4.1. It is not
a statement of HTT.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)

universe u

namespace HigherToposTheory

noncomputable section

/-- A small category whose identity functor is joined to a constant functor by a zigzag of
natural transformations has a weakly contractible nerve. The zigzag identifies the identity of
`N(C)` with a map that factors through the point in the homotopy category of Kan
complexes. -/
theorem isWeaklyContractible_nerve_of_zigzag_const {C : Type u} [Category.{u} C] (c : C)
    (h : Zigzag (𝟭 C) ((Functor.const C).obj c)) : IsWeaklyContractible (nerve C) := by
  let P := Discrete PUnit.{u + 1}
  let p : C ⥤ P := (Functor.const C).obj ⟨PUnit.unit⟩
  let s : P ⥤ C := (Functor.const P).obj c
  have hps : toKanHomotopyCategory.map (nerveMap p) ≫ toKanHomotopyCategory.map (nerveMap s) =
      𝟙 _ := by
    rw [← Functor.map_comp]
    exact (toKanHomotopyCategory_map_nerveMap_eq_of_zigzag h).symm.trans
      (CategoryTheory.Functor.map_id _ _)
  have hsp : toKanHomotopyCategory.map (nerveMap s) ≫ toKanHomotopyCategory.map (nerveMap p) =
      𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (fun F ↦ toKanHomotopyCategory.map (nerveMap F))
      (Functor.punit_ext' (s ⋙ p) (𝟭 P))).trans (CategoryTheory.Functor.map_id _ _)
  have hp : simplicialGeometricWeakEquivalences (nerveMap p) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 ⟨_, hps, hsp⟩
  refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hp).2 ?_
  exact isWeaklyContractible_nerve_of_isTerminal (c := (⟨PUnit.unit⟩ : P))
    (IsTerminal.ofUniqueHom (fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _)

/-- The category of simplices `Δ/K` of a simplicial set `K`. An object is a pair `(n, σ)`
of a natural number `n` and a map `σ : Δ[n] ⟶ K`, and a morphism is a map of simplicial sets
over `K`. It is the full subcategory of `Over K` on the standard simplices, with objects and
morphisms in `Type u`. -/
abbrev CategoryOfSimplices (K : SSet.{u}) : Type u :=
  InducedCategory (Over K) (fun x : Σ n : ℕ, (Δ[n] : SSet.{u}) ⟶ K ↦ Over.mk x.2)

namespace CategoryOfSimplices

variable {K : SSet.{u}}

/-- The object of `Δ/K` given by a map `σ : Δ[n] ⟶ K`. -/
abbrev mk {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) : CategoryOfSimplices K :=
  ⟨n, σ⟩

/-- The dimension of an object of `Δ/K`. -/
abbrev dim (x : CategoryOfSimplices K) : ℕ :=
  x.1

/-- The map `Δ[n] ⟶ K` of an object of `Δ/K`. -/
abbrev simplex (x : CategoryOfSimplices K) : (Δ[x.dim] : SSet.{u}) ⟶ K :=
  x.2

/-- A morphism of `Δ/K` from a map of standard simplices over `K`. -/
abbrev homMk {x y : CategoryOfSimplices K} (f : (Δ[x.dim] : SSet.{u}) ⟶ Δ[y.dim])
    (w : f ≫ y.simplex = x.simplex) : x ⟶ y :=
  InducedCategory.homMk (Over.homMk f w)

/-- A morphism of `Δ/K` is a map over `K`. -/
@[reassoc (attr := simp)]
theorem w {x y : CategoryOfSimplices K} (f : x ⟶ y) : f.hom.left ≫ y.simplex = x.simplex :=
  Over.w f.hom

/-- Morphisms of `Δ/K` are determined by their maps of standard simplices. -/
@[ext]
theorem hom_ext {x y : CategoryOfSimplices K} {f g : x ⟶ y} (h : f.hom.left = g.hom.left) :
    f = g :=
  InducedCategory.hom_ext (Over.OverMorphism.ext h)

/-- The map of standard simplices of `homMk f w` is `f`. -/
@[simp]
theorem homMk_hom_left {x y : CategoryOfSimplices K} (f : (Δ[x.dim] : SSet.{u}) ⟶ Δ[y.dim])
    (w : f ≫ y.simplex = x.simplex) : (homMk f w).hom.left = f :=
  rfl

/-- The identity of `Δ/K` is the identity of a standard simplex. -/
@[simp]
theorem id_hom_left (x : CategoryOfSimplices K) : (𝟙 x : x ⟶ x).hom.left = 𝟙 Δ[x.dim] :=
  rfl

/-- Composition in `Δ/K` is composition of maps of standard simplices. -/
@[simp]
theorem comp_hom_left {x y z : CategoryOfSimplices K} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom.left = f.hom.left ≫ g.hom.left :=
  rfl

section Cone

variable (h : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ K)

/-- The cone simplex `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0] ⟶ K ⋆ Δ[0] ⟶ K` of `σ : Δ[n] ⟶ K`. -/
@[expose]
def coneSimplex {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) : (Δ[n + 1] : SSet.{u}) ⟶ K :=
  (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map (σ ×ₘ 𝟙 Δ[0]) ≫ h

/-- The map of cones `Δ[m] ⋆ Δ[0] ⟶ Δ[n] ⋆ Δ[0]` of `f : Δ[m] ⟶ Δ[n]`, as a map of standard
simplices. -/
@[expose]
def coneMap {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (Δ[m + 1] : SSet.{u}) ⟶ Δ[n + 1] :=
  (simplicialJoinStdIso m 0).inv ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫
    (simplicialJoinStdIso n 0).hom

/-- The cone simplex is natural in the simplex. -/
@[reassoc]
theorem coneMap_coneSimplex {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (σ : (Δ[n] : SSet.{u}) ⟶ K) : coneMap f ≫ coneSimplex h σ = coneSimplex h (f ≫ σ) := by
  simp only [coneMap, coneSimplex, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, prod_comp, Category.comp_id]

/-- The cone of the identity is the identity. -/
theorem coneMap_id (n : ℕ) : coneMap (𝟙 (Δ[n] : SSet.{u})) = 𝟙 _ := by
  rw [coneMap, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The cone of a composite is the composite of the cones. -/
theorem coneMap_comp {m n p : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (g : (Δ[n] : SSet.{u}) ⟶ Δ[p]) :
    coneMap (f ≫ g) = coneMap f ≫ coneMap g := by
  simp only [coneMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, prod_comp, Category.comp_id]

/-- The cone functor `Δ/K ⥤ Δ/K` of a map `h : K ⋆ Δ[0] ⟶ K`. It sends `σ : Δ[n] ⟶ K` to its
cone simplex `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0] ⟶ K ⋆ Δ[0] ⟶ K`. -/
@[expose, reducible]
def cone : CategoryOfSimplices K ⥤ CategoryOfSimplices K where
  obj x := mk (coneSimplex h x.simplex)
  map f := homMk (coneMap f.hom.left) (by
    change coneMap f.hom.left ≫ coneSimplex h _ = coneSimplex h _
    rw [coneMap_coneSimplex, w])
  map_id x := hom_ext (coneMap_id x.dim)
  map_comp f g := hom_ext (coneMap_comp f.hom.left g.hom.left)

/-- The cone functor sends `σ` to its cone simplex. -/
theorem cone_obj (x : CategoryOfSimplices K) : (cone h).obj x = mk (coneSimplex h x.simplex) :=
  rfl

/-- The cone functor raises the dimension by one. -/
theorem cone_obj_dim (x : CategoryOfSimplices K) : ((cone h).obj x).dim = x.dim + 1 :=
  rfl

/-- The cone functor sends a map of standard simplices to its cone. -/
@[simp]
theorem cone_map_hom_left {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((cone h).map f).hom.left = coneMap f.hom.left :=
  rfl

/-- The face `Δ[n] ⟶ Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]` opposite the cone point. -/
@[expose]
def baseFace (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1] :=
  simplicialJoinInl _ _ ≫ (simplicialJoinStdIso n 0).hom

/-- The cone point `Δ[0] ⟶ Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`. -/
@[expose]
def conePoint (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] :=
  simplicialJoinInr _ _ ≫ (simplicialJoinStdIso n 0).hom

/-- The base faces are natural. -/
@[reassoc (attr := simp)]
theorem baseFace_coneMap {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    baseFace m ≫ coneMap f = f ≫ baseFace n := by
  simp only [baseFace, coneMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

/-- The cone of a map fixes the cone point. -/
@[reassoc (attr := simp)]
theorem conePoint_coneMap {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    conePoint m ≫ coneMap f = conePoint n := by
  simp only [conePoint, coneMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- If `h` restricts to the identity of `K`, the cone simplex of `σ` restricts to `σ` on the
face opposite the cone point. -/
@[reassoc]
theorem baseFace_coneSimplex (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ K) : baseFace n ≫ coneSimplex h σ = σ := by
  simp only [baseFace, coneSimplex, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hh, Category.comp_id]

/-- The vertex `Δ[0] ⟶ K ⋆ Δ[0] ⟶ K` of the cone point, as an object of `Δ/K`. -/
abbrev apex : CategoryOfSimplices K :=
  mk (simplicialJoinInr K Δ[0] ≫ h)

/-- Every cone simplex sends its cone point to the apex. -/
@[reassoc]
theorem conePoint_coneSimplex {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) :
    conePoint n ≫ coneSimplex h σ = simplicialJoinInr K Δ[0] ≫ h := by
  simp only [conePoint, coneSimplex, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- The natural transformation from the identity of `Δ/K` to the cone functor, given by the
faces opposite the cone points. It needs `h` to restrict to the identity of `K`. -/
@[expose]
def toCone (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K) : 𝟭 (CategoryOfSimplices K) ⟶ cone h where
  app x := homMk (baseFace x.dim) (baseFace_coneSimplex h hh x.simplex)
  naturality _ _ f := hom_ext (baseFace_coneMap f.hom.left).symm

/-- The natural transformation from the constant functor at the apex to the cone functor, given
by the cone points. -/
@[expose]
def apexToCone : (Functor.const (CategoryOfSimplices K)).obj (apex h) ⟶ cone h where
  app x := homMk (conePoint x.dim) (conePoint_coneSimplex h x.simplex)
  naturality _ _ f := hom_ext (by
    change 𝟙 _ ≫ conePoint _ = conePoint _ ≫ coneMap f.hom.left
    rw [Category.id_comp, conePoint_coneMap])

/-- The component of `toCone h hh` at `σ : Δ[n] ⟶ K` is the base face of `Δ[n + 1]`. -/
@[simp]
theorem toCone_app_hom_left (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K) (x : CategoryOfSimplices K) :
    ((toCone h hh).app x).hom.left = baseFace x.dim :=
  rfl

/-- The component of `apexToCone h` at `σ : Δ[n] ⟶ K` is the cone point of `Δ[n + 1]`. -/
@[simp]
theorem apexToCone_app_hom_left (x : CategoryOfSimplices K) :
    ((apexToCone h).app x).hom.left = conePoint x.dim :=
  rfl

/-- The identity of `Δ/K` is joined to the constant functor at the apex by the zigzag
`𝟭 ⟶ cone h ⟵ const (apex h)`. -/
theorem zigzag_id_const_apex (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K) :
    Zigzag (𝟭 (CategoryOfSimplices K)) ((Functor.const _).obj (apex h)) :=
  (Zigzag.of_hom (toCone h hh)).trans (Zigzag.of_inv (apexToCone h))

end Cone

end CategoryOfSimplices

/-- If the inclusion of a simplicial set `K` into its right cone `K ⋆ Δ[0]` has a retraction,
then the category of simplices `Δ/K` has a weakly contractible nerve. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices_of_retraction {K : SSet.{u}}
    (h : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ K) (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K) :
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  isWeaklyContractible_nerve_of_zigzag_const _ (CategoryOfSimplices.zigzag_id_const_apex h hh)

/-- If `K ⟶ Δ[0]` has the right lifting property against all monomorphisms, that is, if `K` is
a trivially fibrant simplicial set, then the category of simplices `Δ/K` has a weakly
contractible nerve. The map to the point is `terminal.from K`. The retraction of
`K ⟶ K ⋆ Δ[0]` comes from lifting against this monomorphism. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices_of_rlp (K : SSet.{u})
    (hK : (monomorphisms SSet.{u}).rlp (terminal.from K)) :
    IsWeaklyContractible (nerve (CategoryOfSimplices K)) := by
  have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have := hK _ (monomorphisms.infer_property (simplicialJoinInl K (Δ[0] : SSet.{u})))
  have sq : CommSq (𝟙 K) (simplicialJoinInl K Δ[0]) (terminal.from K) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  exact isWeaklyContractible_nerve_categoryOfSimplices_of_retraction sq.lift sq.fac_left

end

end HigherToposTheory
