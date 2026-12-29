module

public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter3.MarkedLimits
public import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Internal homs of marked simplicial sets

HTT §3.1.3 (April 9, 2017, printed p. 154,
[PDF p. 172](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=172)) notes before Remark 3.1.3.1
that `Set⁺_Δ` is Cartesian closed. We construct the internal hom and use it to study
pushout-products, the smash products of Proposition 3.1.2.3.

## The internal hom

For marked simplicial sets `X` and `Y`, the internal hom `ihomObj X Y` is a simplicial subset of
the internal hom `X.obj ⟶[SSet] Y.obj` of the underlying simplicial sets. An `n`-simplex
`Δⁿ ⟶ (X.obj ⟶[SSet] Y.obj)` lies in it when its transpose `X.obj ⊗ Δⁿ ⟶ Y.obj` is a map of marked
simplicial sets `X × (Δⁿ)♭ ⟶ Y`. An edge is marked when its transpose is a map
`X × (Δ¹)♯ ⟶ Y`. Maps `Z ⟶ ihomObj X Y` are then maps `X × Z ⟶ Y` (`ihomEquiv`), naturally in
`Z`, so `MarkedSSet` is monoidal closed for its Cartesian structure (`monoidalClosed`).

## Pushout-products and weak saturation

Mathlib's pushout-product `f □ g` (`MonoidalCategory.Arrow.pushoutProduct`) lifts against `p`
exactly when `f` lifts against the pullback-hom of `g` and `p`. Hence for a class `T`, the maps
`f` such that `f □ g` has the left lifting property against `T` form a weakly saturated class
(`isWeaklySaturated_pushoutProduct_left`), and likewise in the second variable
(`isWeaklySaturated_pushoutProduct_right`). The marked anodyne maps are such a class
(`llp_rlp_markedAnodyne`), so it suffices to check the stability of Proposition 3.1.2.3 on
generators in each variable (`weakSaturation_le_pushoutProduct_left`,
`weakSaturation_le_pushoutProduct_right`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace MarkedSSet

/-! ### Marked edges and maps out of products -/

/-- An edge of `Δ¹` is degenerate or the identity. -/
private theorem edge_stdSimplex_one_cases (a : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    (∃ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x = a) ∨ a = 𝟙 _ := by
  have h₀₁ : SSet.yonedaEquiv a 0 ≤ SSet.yonedaEquiv a 1 :=
    (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv a)).monotone (Fin.zero_le _)
  by_cases h : SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1
  · refine Or.inl ⟨SSet.stdSimplex.obj₀Equiv.symm (SSet.yonedaEquiv a 0), ?_⟩
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    exacts [rfl, h]
  · refine Or.inr ?_
    have h' : (SSet.yonedaEquiv a 0).val < (SSet.yonedaEquiv a 1).val :=
      lt_of_le_of_ne h₀₁ (fun h'' ↦ h (Fin.ext h''))
    have h1 := (SSet.yonedaEquiv a 1).isLt
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    · exact Fin.ext (by change (SSet.yonedaEquiv a 0).val = 0; omega)
    · exact Fin.ext (by change (SSet.yonedaEquiv a 1).val = 1; omega)

/-- The image of every edge of `Δ¹` under a marked edge is marked. -/
theorem stdSimplex_one_comp_mem {Z : MarkedSSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ Z.obj}
    (he : e ∈ Z.marked) (a : (Δ[1] : SSet.{u}) ⟶ Δ[1]) : a ≫ e ∈ Z.marked := by
  rcases edge_stdSimplex_one_cases a with ⟨x, rfl⟩ | rfl
  · exact Z.const_comp_mem x e
  · rwa [Category.id_comp]

/-- A marked edge as a map `(Δ¹)♯ ⟶ Z`. -/
@[simps]
def sharpEdge {Z : MarkedSSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Z.obj) (he : e ∈ Z.marked) :
    sharp.obj Δ[1] ⟶ Z where
  hom := e
  map_mem {a} _ := stdSimplex_one_comp_mem he a

/-- A map `X.obj ⊗ K.obj ⟶ Y.obj` carries the marked edges of `X × K` to marked edges of `Y`. -/
def IsMarkedTensorHom (X K Y : MarkedSSet.{u}) (f : X.obj ⊗ K.obj ⟶ Y.obj) : Prop :=
  ∀ ⦃c : (Δ[1] : SSet.{u}) ⟶ X.obj ⊗ K.obj⦄, c ≫ fst _ _ ∈ X.marked → c ≫ snd _ _ ∈ K.marked →
    c ≫ f ∈ Y.marked

/-- The map `X × K ⟶ Y` given by a map of underlying simplicial sets that preserves markings. -/
@[simps]
def tensorHomOfIsMarked {X K Y : MarkedSSet.{u}} (f : X.obj ⊗ K.obj ⟶ Y.obj)
    (hf : IsMarkedTensorHom X K Y f) : X ⊗ K ⟶ Y where
  hom := f
  map_mem he := hf he.1 he.2

theorem IsMarkedTensorHom.whiskerLeft {X K K' Y : MarkedSSet.{u}} {f : X.obj ⊗ K.obj ⟶ Y.obj}
    (hf : IsMarkedTensorHom X K Y f) (g : K' ⟶ K) :
    IsMarkedTensorHom X K' Y (X.obj ◁ g.hom ≫ f) := by
  intro c h₁ h₂
  rw [← Category.assoc]
  refine hf ?_ ?_
  · rwa [Category.assoc, whiskerLeft_fst]
  · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]
    exact g.map_mem h₂

theorem IsMarkedTensorHom.whiskerLeft_flat {X K' Y : MarkedSSet.{u}} {K : SSet.{u}}
    {f : X.obj ⊗ K'.obj ⟶ Y.obj} (hf : IsMarkedTensorHom X K' Y f) (g : K ⟶ K'.obj) :
    IsMarkedTensorHom X (flat.obj K) Y (X.obj ◁ g ≫ f) :=
  hf.whiskerLeft ((flatHomEquiv K K').symm g)

/-! ### The internal hom -/

variable (X Y : MarkedSSet.{u})

/-- The simplices of `X.obj ⟶[SSet] Y.obj` whose transpose `X × (Δⁿ)♭ ⟶ Y` preserves markings. -/
def ihomSubcomplex : ((ihom X.obj).obj Y.obj).Subcomplex where
  obj n := {x | IsMarkedTensorHom X (flat.obj (SSet.stdSimplex.obj n.unop)) Y
    (uncurry (SSet.yonedaEquiv.symm x))}
  map {n m} f x hx := by
    change IsMarkedTensorHom X (flat.obj (SSet.stdSimplex.obj m.unop)) Y
      (uncurry (SSet.yonedaEquiv.symm (((ihom X.obj).obj Y.obj).map f x)))
    rw [show f = f.unop.op from rfl, ← SSet.yonedaEquiv_symm_naturality_left,
      uncurry_natural_left]
    exact hx.whiskerLeft_flat (SSet.stdSimplex.map f.unop)

theorem mem_ihomSubcomplex_iff {n : SimplexCategoryᵒᵖ} (x : ((ihom X.obj).obj Y.obj).obj n) :
    x ∈ (ihomSubcomplex X Y).obj n ↔
      IsMarkedTensorHom X (flat.obj (SSet.stdSimplex.obj n.unop)) Y
        (uncurry (SSet.yonedaEquiv.symm x)) :=
  Iff.rfl

/-- The transpose `K ⟶ (X.obj ⟶[SSet] Y.obj)` of a map `X.obj ⊗ K ⟶ Y.obj` factors through
`ihomSubcomplex X Y` when the map preserves markings from `X × K♭`. -/
theorem range_curry_le_ihomSubcomplex {K : SSet.{u}} (f : X.obj ⊗ K ⟶ Y.obj)
    (hf : IsMarkedTensorHom X (flat.obj K) Y f) :
    SSet.Subcomplex.range (curry f) ≤ ihomSubcomplex X Y := by
  rintro n _ ⟨k, rfl⟩
  rw [mem_ihomSubcomplex_iff, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left,
    uncurry_curry]
  exact hf.whiskerLeft_flat (SSet.yonedaEquiv.symm k)

/-- The internal hom `Y^X` of marked simplicial sets. Its underlying simplicial set consists of
the simplices whose transpose `X × (Δⁿ)♭ ⟶ Y` preserves markings, and an edge is marked when its
transpose `X × (Δ¹)♯ ⟶ Y` preserves markings. -/
abbrev ihomObj : MarkedSSet.{u} where
  obj := ihomSubcomplex X Y
  marked := {e | IsMarkedTensorHom X (sharp.obj Δ[1]) Y (uncurry (e ≫ (ihomSubcomplex X Y).ι))}
  const_mem x := by
    change IsMarkedTensorHom X (sharp.obj Δ[1]) Y
      (uncurry (SSet.const x ≫ (ihomSubcomplex X Y).ι))
    let r : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.σ 0)
    have hr : SSet.const x ≫ (ihomSubcomplex X Y).ι =
        r ≫ SSet.yonedaEquiv.symm ((ihomSubcomplex X Y).ι.app _ x) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp]
    rw [hr, uncurry_natural_left]
    exact (x.2 : IsMarkedTensorHom X (flat.obj Δ[0]) Y _).whiskerLeft
      (⟨r, fun {e} _ ↦ by simpa using comp_vertex_mem (flat.obj Δ[0]) (e ≫ r) (𝟙 _)⟩ :
        sharp.obj Δ[1] ⟶ flat.obj Δ[0])

theorem mem_ihomObj_marked_iff (e : (Δ[1] : SSet.{u}) ⟶ (ihomSubcomplex X Y : SSet.{u})) :
    e ∈ (ihomObj X Y).marked ↔
      IsMarkedTensorHom X (sharp.obj Δ[1]) Y (uncurry (e ≫ (ihomSubcomplex X Y).ι)) :=
  Iff.rfl

variable {X Y}

/-- The underlying map of `φ : X × Z ⟶ Y`, as a map out of the product of the underlying
simplicial sets. -/
def tensorHomUnderlying {Z : MarkedSSet.{u}} (φ : X ⊗ Z ⟶ Y) : X.obj ⊗ Z.obj ⟶ Y.obj :=
  φ.hom

theorem isMarkedTensorHom_tensorHomUnderlying {K : MarkedSSet.{u}} (φ : X ⊗ K ⟶ Y) :
    IsMarkedTensorHom X K Y (tensorHomUnderlying φ) :=
  fun _ h₁ h₂ ↦ φ.map_mem ⟨h₁, h₂⟩

theorem tensorHomUnderlying_comp {Z Z' : MarkedSSet.{u}} (f : Z' ⟶ Z) (φ : X ⊗ Z ⟶ Y) :
    tensorHomUnderlying (X ◁ f ≫ φ) = X.obj ◁ f.hom ≫ tensorHomUnderlying φ := by
  change (X ◁ f).hom ≫ φ.hom = _
  rw [whiskerLeft_hom]
  rfl

/-- The transpose `Z ⟶ Y^X` of a map `X × Z ⟶ Y`. -/
noncomputable def curryHom {Z : MarkedSSet.{u}} (φ : X ⊗ Z ⟶ Y) : Z ⟶ ihomObj X Y where
  hom := SSet.Subcomplex.lift (curry (tensorHomUnderlying φ))
    (range_curry_le_ihomSubcomplex X Y _ fun _ h₁ h₂ ↦ by
      obtain ⟨x, hx⟩ := h₂
      exact isMarkedTensorHom_tensorHomUnderlying φ h₁ (hx ▸ Z.const_mem x))
  map_mem {e} he := by
    rw [mem_ihomObj_marked_iff, Category.assoc, SSet.Subcomplex.lift_ι, uncurry_natural_left,
      uncurry_curry]
    exact (isMarkedTensorHom_tensorHomUnderlying φ).whiskerLeft (sharpEdge e he)

theorem curryHom_hom_ι {Z : MarkedSSet.{u}} (φ : X ⊗ Z ⟶ Y) :
    (curryHom φ).hom ≫ (ihomSubcomplex X Y).ι = curry (tensorHomUnderlying φ) :=
  rfl

/-- The transpose `X × Z ⟶ Y` of a map `Z ⟶ Y^X`. -/
noncomputable def uncurryHom {Z : MarkedSSet.{u}} (ψ : Z ⟶ ihomObj X Y) : X ⊗ Z ⟶ Y :=
  tensorHomOfIsMarked (uncurry (ψ.hom ≫ (ihomSubcomplex X Y).ι)) (by
    intro c h₁ h₂
    have hc : c = lift (c ≫ fst _ _) (𝟙 _) ≫ (X.obj ◁ (c ≫ snd _ _)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have key := (mem_ihomObj_marked_iff X Y _).1 (ψ.map_mem h₂)
    rw [Category.assoc, uncurry_natural_left] at key
    rw [hc, Category.assoc]
    refine key ?_ trivial
    rwa [lift_fst])

theorem tensorHomUnderlying_uncurryHom {Z : MarkedSSet.{u}} (ψ : Z ⟶ ihomObj X Y) :
    tensorHomUnderlying (uncurryHom ψ) = uncurry (ψ.hom ≫ (ihomSubcomplex X Y).ι) :=
  rfl

/-- Maps `X × Z ⟶ Y` are maps `Z ⟶ Y^X`. -/
noncomputable def ihomEquiv (Z : MarkedSSet.{u}) : (X ⊗ Z ⟶ Y) ≃ (Z ⟶ ihomObj X Y) where
  toFun := curryHom
  invFun := uncurryHom
  left_inv φ := by
    apply hom_ext
    change tensorHomUnderlying (uncurryHom (curryHom φ)) = tensorHomUnderlying φ
    rw [tensorHomUnderlying_uncurryHom, curryHom_hom_ι, uncurry_curry]
  right_inv ψ := by
    apply hom_ext
    rw [← cancel_mono (ihomSubcomplex X Y).ι, curryHom_hom_ι, tensorHomUnderlying_uncurryHom,
      curry_uncurry]

theorem ihomEquiv_naturality {Z Z' : MarkedSSet.{u}} (f : Z' ⟶ Z) (φ : X ⊗ Z ⟶ Y) :
    ihomEquiv Z' ((tensorLeft X).map f ≫ φ) = f ≫ ihomEquiv Z φ := by
  apply hom_ext
  change (curryHom (X ◁ f ≫ φ)).hom = f.hom ≫ (curryHom φ).hom
  rw [← cancel_mono (ihomSubcomplex X Y).ι, Category.assoc, curryHom_hom_ι, curryHom_hom_ι,
    tensorHomUnderlying_comp, curry_natural_left]

variable (X)

/-- `X × -` is left adjoint to `(-)^X`. -/
noncomputable instance closed : Closed X where
  rightAdj := Adjunction.rightAdjointOfEquiv (G_obj := ihomObj X) (fun Z _ ↦ ihomEquiv Z)
    fun _ _ _ f φ ↦ ihomEquiv_naturality f φ
  adj := Adjunction.adjunctionOfEquivRight _ _

/-- `Set⁺_Δ` is Cartesian closed (HTT §3.1.3). -/
noncomputable instance monoidalClosed : MonoidalClosed MarkedSSet.{u} where

/-- The adjunction of the Cartesian closed structure transposes maps by `ihomEquiv`. -/
theorem ihom_adjunction_homEquiv (Y Z : MarkedSSet.{u}) :
    (ihom.adjunction X).homEquiv Z Y = ihomEquiv Z := by
  change (Adjunction.adjunctionOfEquivRight _ _).homEquiv Z Y = _
  unfold Adjunction.adjunctionOfEquivRight
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- The symmetry of the Cartesian product of marked simplicial sets. -/
instance braidedCategory : BraidedCategory MarkedSSet.{u} :=
  .ofCartesianMonoidalCategory

/-! ### Pushout-products and weak saturation -/

variable (T : MorphismProperty MarkedSSet.{u})

/-- For a fixed map `g`, the maps `f` such that the pushout-product `f □ g` has the left lifting
property against `T` form a weakly saturated class: they are the maps with the left lifting
property against the pullback-homs of `g` and the maps in `T`. -/
theorem isWeaklySaturated_pushoutProduct_left (g : Arrow MarkedSSet.{u}) :
    IsWeaklySaturated.{u} (fun _ _ f ↦ T.llp (Arrow.mk f □ g).hom) := by
  let F := fun p : {p : Arrow MarkedSSet.{u} // T p.hom} ↦ ((op g) ⋔ p.1).hom
  have h : (fun _ _ f ↦ T.llp (Arrow.mk f □ g).hom : MorphismProperty MarkedSSet.{u}) =
      (MorphismProperty.ofHoms F).llp := by
    ext X Y f
    constructor
    · rintro hf _ _ _ ⟨p⟩
      exact Arrow.PushoutProduct.hasLiftingProperty_iff'.1 (hf _ p.2)
    · intro hf _ _ q hq
      exact (Arrow.PushoutProduct.hasLiftingProperty_iff' (Z := Arrow.mk q) (X := Arrow.mk f)
        (Y := g)).2 (hf (F ⟨Arrow.mk q, hq⟩) (MorphismProperty.ofHoms.mk _))
  rw [h]
  exact isWeaklySaturated_llp _

/-- For a fixed map `f`, the maps `g` such that the pushout-product `f □ g` has the left lifting
property against `T` form a weakly saturated class. -/
theorem isWeaklySaturated_pushoutProduct_right (f : Arrow MarkedSSet.{u}) :
    IsWeaklySaturated.{u} (fun _ _ g ↦ T.llp (f □ Arrow.mk g).hom) := by
  let F := fun p : {p : Arrow MarkedSSet.{u} // T p.hom} ↦ ((op f) ⋔ p.1).hom
  have h : (fun _ _ g ↦ T.llp (f □ Arrow.mk g).hom : MorphismProperty MarkedSSet.{u}) =
      (MorphismProperty.ofHoms F).llp := by
    ext X Y g
    constructor
    · rintro hg _ _ _ ⟨p⟩
      exact Arrow.PushoutProduct.hasLiftingProperty_iff.1 (hg _ p.2)
    · intro hg _ _ q hq
      exact (Arrow.PushoutProduct.hasLiftingProperty_iff (Z := Arrow.mk q) (X := f)
        (Y := Arrow.mk g)).2 (hg (F ⟨Arrow.mk q, hq⟩) (MorphismProperty.ofHoms.mk _))
  rw [h]
  exact isWeaklySaturated_llp _

variable {T}

/-- To check that `f □ g` has the left lifting property against `T` for all `f` in the weakly
saturated class generated by `G`, it suffices to check it for `f` in `G`. -/
theorem weakSaturation_le_pushoutProduct_left {G : MorphismProperty MarkedSSet.{u}}
    (g : Arrow MarkedSSet.{u}) (h : ∀ ⦃A B : MarkedSSet.{u}⦄ (f : A ⟶ B), G f →
      T.llp (Arrow.mk f □ g).hom) {A B : MarkedSSet.{u}} {f : A ⟶ B}
    (hf : weakSaturation.{u} G f) : T.llp (Arrow.mk f □ g).hom :=
  have := isWeaklySaturated_pushoutProduct_left T g
  weakSaturation_le (W := fun _ _ f ↦ T.llp (Arrow.mk f □ g).hom) h f hf

/-- To check that `f □ g` has the left lifting property against `T` for all `g` in the weakly
saturated class generated by `G`, it suffices to check it for `g` in `G`. -/
theorem weakSaturation_le_pushoutProduct_right {G : MorphismProperty MarkedSSet.{u}}
    (f : Arrow MarkedSSet.{u}) (h : ∀ ⦃A B : MarkedSSet.{u}⦄ (g : A ⟶ B), G g →
      T.llp (f □ Arrow.mk g).hom) {A B : MarkedSSet.{u}} {g : A ⟶ B}
    (hg : weakSaturation.{u} G g) : T.llp (f □ Arrow.mk g).hom :=
  have := isWeaklySaturated_pushoutProduct_right T f
  weakSaturation_le (W := fun _ _ g ↦ T.llp (f □ Arrow.mk g).hom) h g hg

end MarkedSSet

end HigherToposTheory
