module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Marked simplicial sets

HTT Definition 3.1.0.1 and Notation 3.1.0.2 (April 9, 2017, printed p. 146,
[PDF p. 164](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=164)).

## Design

A marked simplicial set `X : MarkedSSet.{u}` consists of a simplicial set `X.obj : SSet.{u}` and
a set `X.marked` of edges containing the degenerate ones. An edge is a map `Δ[1] ⟶ X.obj`, as in
the Book's Cartesian edge API (`IsCartesianEdge`), and the degenerate edge at a vertex `x` is
the constant map `SSet.const x`. A morphism `X ⟶ Y` is a map of simplicial sets carrying marked
edges to marked edges. These form the category `MarkedSSet.{u}`, written `Set⁺_Δ` in the source.

The functors `flat` and `sharp` send a simplicial set `K` to `K♭`, with only the degenerate edges
marked, and `K♯`, with every edge marked. They are left and right adjoint to the forgetful functor
(`flatAdjunction`, `sharpAdjunction`). Maps `X ⟶ S♯` are therefore the same as maps of simplicial
sets `X.obj ⟶ S`, which is the identification made in Notation 3.1.0.2: we write
`MarkedSSetOver S` for the overcategory of `S♯`.

## Constructions used for the marked anodyne generators

* `ofEdges X E` marks the edges in `E` together with the degenerate edges of `X`.
* `X.comap i` restricts the marking of `X` along a map `i : A ⟶ X.obj`. For a simplicial subset
  `A ⊆ X` it is the marking `E ∩ A₁` of the source.
* For a simplicial subset `A ⊆ X`, `markSubcomplex A` is `X` with the edges of `A` and the
  degenerate edges marked. It is the pushout `A♯ ⊔_{A♭} X♭` (`isPushout_markSubcomplex`).
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- HTT Definition 3.1.0.1: a simplicial set `obj` together with a set `marked` of edges
`Δ[1] ⟶ obj` that contains every degenerate edge `SSet.const x`. -/
structure MarkedSSet : Type (u + 1) where
  /-- The underlying simplicial set. -/
  obj : SSet.{u}
  /-- The marked edges. -/
  marked : Set ((Δ[1] : SSet.{u}) ⟶ obj)
  /-- Every degenerate edge is marked. -/
  const_mem (x : obj _⦋0⦌) : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ obj) ∈ marked

namespace MarkedSSet

/-- HTT Definition 3.1.0.1: morphisms are maps of the underlying simplicial sets that carry
marked edges to marked edges. -/
@[ext]
structure Hom (X Y : MarkedSSet.{u}) where
  /-- The underlying map of simplicial sets. -/
  hom : X.obj ⟶ Y.obj
  /-- Marked edges go to marked edges. -/
  map_mem {e : (Δ[1] : SSet.{u}) ⟶ X.obj} (he : e ∈ X.marked) : e ≫ hom ∈ Y.marked

/-- HTT Definition 3.1.0.1: the category `Set⁺_Δ` of marked simplicial sets. -/
instance : Category MarkedSSet.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun he ↦ by rwa [Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun he ↦ by rw [← Category.assoc]; exact g.map_mem (f.map_mem he)⟩

@[ext]
theorem hom_ext {X Y : MarkedSSet.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (X : MarkedSSet.{u}) : Hom.hom (𝟙 X) = 𝟙 X.obj :=
  rfl

@[simp]
theorem comp_hom {X Y Z : MarkedSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom :=
  rfl

/-- A morphism of marked simplicial sets carries marked edges to marked edges. -/
theorem comp_mem {X Y : MarkedSSet.{u}} (f : X ⟶ Y) {e : (Δ[1] : SSet.{u}) ⟶ X.obj}
    (he : e ∈ X.marked) : e ≫ f.hom ∈ Y.marked :=
  f.map_mem he

/-- The image of a degenerate edge is marked. -/
theorem const_comp_mem (X : MarkedSSet.{u}) {K : SSet.{u}} (x : K _⦋0⦌) (f : K ⟶ X.obj) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ K) ≫ f ∈ X.marked := by
  rw [SSet.const_comp]
  exact X.const_mem _

/-- An edge `Δ[1] ⟶ Δ[0] ⟶ X` through a vertex is degenerate, hence marked. -/
theorem comp_vertex_mem (X : MarkedSSet.{u}) (r : (Δ[1] : SSet.{u}) ⟶ Δ[0])
    (x : (Δ[0] : SSet.{u}) ⟶ X.obj) : r ≫ x ∈ X.marked := by
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv x, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact X.const_mem _

/-- The forgetful functor `Set⁺_Δ ⥤ Set_Δ`. -/
@[simps]
def forget : MarkedSSet.{u} ⥤ SSet.{u} where
  obj X := X.obj
  map f := f.hom

instance : forget.{u}.Faithful where
  map_injective h := hom_ext h

/-- The marking of a simplicial set by its degenerate edges, `K♭` in the source. -/
@[simps]
abbrev flat : SSet.{u} ⥤ MarkedSSet.{u} where
  obj K :=
    { obj := K
      marked := Set.range SSet.const
      const_mem x := ⟨x, rfl⟩ }
  map f :=
    { hom := f
      map_mem := by
        rintro _ ⟨x, rfl⟩
        exact ⟨f.app _ x, (SSet.const_comp x f).symm⟩ }

/-- The marking of a simplicial set by all of its edges, `K♯` in the source. -/
@[simps]
abbrev sharp : SSet.{u} ⥤ MarkedSSet.{u} where
  obj K :=
    { obj := K
      marked := Set.univ
      const_mem _ := trivial }
  map f :=
    { hom := f
      map_mem _ := trivial }

@[simp]
theorem mem_flat_marked_iff (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    e ∈ (flat.obj K).marked ↔ ∃ x : K _⦋0⦌, SSet.const x = e :=
  Iff.rfl

@[simp]
theorem mem_sharp_marked (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    e ∈ (sharp.obj K).marked :=
  trivial

/-- The identity of `K` as a morphism `K♭ ⟶ K♯`. -/
@[simps]
def flatToSharp : flat.{u} ⟶ sharp.{u} where
  app K :=
    { hom := 𝟙 K
      map_mem _ := trivial }

/-- A map `K♭ ⟶ X` is a map of simplicial sets `K ⟶ X.obj`: degenerate edges go to degenerate
edges. -/
@[simps apply symm_apply_hom]
def flatHomEquiv (K : SSet.{u}) (X : MarkedSSet.{u}) : (flat.obj K ⟶ X) ≃ (K ⟶ X.obj) where
  toFun f := f.hom
  invFun f :=
    { hom := f
      map_mem := by
        rintro _ ⟨x, rfl⟩
        exact X.const_comp_mem x f }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A map `X ⟶ S♯` is a map of simplicial sets `X.obj ⟶ S`. -/
@[simps apply symm_apply_hom]
def sharpHomEquiv (X : MarkedSSet.{u}) (S : SSet.{u}) : (X ⟶ sharp.obj S) ≃ (X.obj ⟶ S) where
  toFun f := f.hom
  invFun f :=
    { hom := f
      map_mem _ := trivial }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The minimal marking is left adjoint to the forgetful functor. -/
def flatAdjunction : flat.{u} ⊣ forget.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := flatHomEquiv
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right f g := by
        change Hom.hom (f ≫ g) = Hom.hom f ≫ Hom.hom g
        rfl }

/-- The maximal marking is right adjoint to the forgetful functor. -/
def sharpAdjunction : forget.{u} ⊣ sharp.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X S := (sharpHomEquiv X S).symm
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-! ### Constructions -/

/-- The marked simplicial set on `X` whose marked edges are those in `E` and the degenerate
edges. -/
@[simps]
abbrev ofEdges (X : SSet.{u}) (E : Set ((Δ[1] : SSet.{u}) ⟶ X)) : MarkedSSet.{u} where
  obj := X
  marked := E ∪ Set.range SSet.const
  const_mem x := Or.inr ⟨x, rfl⟩

/-- A map from `ofEdges A E` is marked if it carries `E` to marked edges. -/
@[simps]
def ofEdgesLift {A : SSet.{u}} (E : Set ((Δ[1] : SSet.{u}) ⟶ A)) (X : MarkedSSet.{u})
    (f : A ⟶ X.obj) (hf : ∀ e ∈ E, e ≫ f ∈ X.marked) : ofEdges A E ⟶ X where
  hom := f
  map_mem := by
    rintro _ (he | ⟨x, rfl⟩)
    · exact hf _ he
    · exact X.const_comp_mem x f

/-- The restriction of the marking of `X` along a map `i : A ⟶ X.obj`: an edge of `A` is marked
when its image is. For a simplicial subset `A ⊆ X.obj` this is the marking `E ∩ A₁`. -/
@[simps]
abbrev comap (X : MarkedSSet.{u}) {A : SSet.{u}} (i : A ⟶ X.obj) : MarkedSSet.{u} where
  obj := A
  marked := {e | e ≫ i ∈ X.marked}
  const_mem a := by
    change SSet.const a ≫ i ∈ X.marked
    rw [SSet.const_comp]
    exact X.const_mem _

/-- The map `X.comap i ⟶ X` given by `i`. -/
@[simps]
def comapHom (X : MarkedSSet.{u}) {A : SSet.{u}} (i : A ⟶ X.obj) : X.comap i ⟶ X where
  hom := i
  map_mem he := he

/-- For a simplicial subset `A ⊆ X`, the marked simplicial set `A♯ ⊔_{A♭} X♭`: the edges of `A`
and the degenerate edges of `X` are marked (`isPushout_markSubcomplex`). -/
abbrev markSubcomplex {X : SSet.{u}} (A : X.Subcomplex) : MarkedSSet.{u} :=
  ofEdges X (Set.range fun e : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}) ↦ e ≫ A.ι)

/-- The inclusion `A♯ ⟶ A♯ ⊔_{A♭} X♭`. -/
@[simps]
def markSubcomplexInl {X : SSet.{u}} (A : X.Subcomplex) :
    sharp.obj (A : SSet.{u}) ⟶ markSubcomplex A where
  hom := A.ι
  map_mem {e} _ := Or.inl ⟨e, rfl⟩

/-- The identity `X♭ ⟶ A♯ ⊔_{A♭} X♭`. -/
@[simps]
def markSubcomplexInr {X : SSet.{u}} (A : X.Subcomplex) : flat.obj X ⟶ markSubcomplex A where
  hom := 𝟙 X
  map_mem := by
    rintro _ ⟨x, rfl⟩
    exact Or.inr ⟨x, rfl⟩

/-- The identity `A♯ ⊔_{A♭} X♭ ⟶ X♯`. -/
@[simps]
def markSubcomplexToSharp {X : SSet.{u}} (A : X.Subcomplex) : markSubcomplex A ⟶ sharp.obj X where
  hom := 𝟙 X
  map_mem _ := trivial

/-- `markSubcomplex A` is the pushout `A♯ ⊔_{A♭} X♭` of `A♭ ⟶ A♯` and `A♭ ⟶ X♭`. -/
theorem isPushout_markSubcomplex {X : SSet.{u}} (A : X.Subcomplex) :
    IsPushout (flatToSharp.app (A : SSet.{u})) (flat.map A.ι) (markSubcomplexInl A)
      (markSubcomplexInr A) := by
  have cond (s : PushoutCocone (flatToSharp.app (A : SSet.{u})) (flat.map A.ι)) :
      A.ι ≫ s.inr.hom = s.inl.hom :=
    (congrArg Hom.hom s.condition).symm
  refine ⟨⟨hom_ext rfl⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) ?_ ?_ ?_⟩⟩
  · refine ofEdgesLift _ s.pt s.inr.hom ?_
    rintro _ ⟨e, rfl⟩
    have h : (e ≫ A.ι) ≫ s.inr.hom = e ≫ s.inl.hom :=
      (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (cond s))
    exact (congrArg (· ∈ s.pt.marked) h).mpr
      (s.inl.map_mem (show e ∈ (sharp.obj (A : SSet.{u})).marked from trivial))
  · intro s
    exact hom_ext (cond s)
  · intro s
    exact hom_ext (Category.id_comp _)
  · intro s m _ hm
    have h : (markSubcomplexInr A ≫ m).hom = s.inr.hom := congrArg Hom.hom hm
    exact hom_ext ((Category.id_comp m.hom).symm.trans h)

end MarkedSSet

/-! ### Notation 3.1.0.2 -/

/-- HTT Notation 3.1.0.2. For a simplicial set `S`, `(Set⁺_Δ)/S` is the category of marked
simplicial sets with a map to `S`. A map of simplicial sets `X.obj ⟶ S` is the same as a map of
marked simplicial sets `X ⟶ S♯` (`MarkedSSet.sharpHomEquiv`), so this is the overcategory of
`S♯`, as the source notes. -/
abbrev MarkedSSetOver (S : SSet.{u}) : Type (u + 1) :=
  Over (MarkedSSet.sharp.obj S)

/-- An object of `(Set⁺_Δ)/S` from a marked simplicial set and a map of simplicial sets to `S`. -/
abbrev MarkedSSetOver.mk {S : SSet.{u}} (X : MarkedSSet.{u}) (p : X.obj ⟶ S) : MarkedSSetOver S :=
  Over.mk ((MarkedSSet.sharpHomEquiv X S).symm p)

end HigherToposTheory
