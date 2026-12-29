module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import HigherToposTheory.Chapter2.NerveSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The nerve of the category of elements of a set-valued functor

In the discrete groupoid case of [HTT §2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=74),
the nerve of the forgetful functor from the category of elements is a left fibration. Its strict
fiber at `x` is the constant simplicial set on the values at `x`, and its edge lifts act by the
ordinary functor on those values.

The base and the category of elements use the common object universe required by Mathlib's
`nerveMap`. The hom universe is independent. The fiber proof uses the same pointwise pullback
criterion as `HigherToposTheory.posetNerveFiber_isPullback`.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v w

namespace HigherToposTheory

section Elements

variable {C : Type (max u w)} [Category.{v} C] (F : C ⥤ Type w)

/-- The canonical lift of an arrow from a prescribed element. -/
def elementsArrowLift {x y : C} (f : x ⟶ y) (a : F.obj x) :
    F.elementsMk x a ⟶ F.elementsMk y (F.map f a) :=
  Functor.Elements.homMk f

/-- The nerve of the projection from a category of elements is a left fibration. -/
theorem isLeftFibration_nerveMap_elementsπ :
    IsLeftFibration (nerveMap (Functor.Elements.π F)) := by
  apply (cofiberedInGroupoids_iff_isLeftFibration_nerveMap _).mp
  constructor
  · intro x y f
    exact ⟨_, elementsArrowLift F f x.val, rfl, Category.comp_id f⟩
  · intro x y f z
    constructor
    · intro g h e
      exact Functor.Elements.hom_ext (congrArg (fun p ↦ p.val.2) e)
    · rintro ⟨⟨g, k⟩, hk⟩
      change f.hom ≫ k = g.hom at hk
      have hval : F.map k y.val = z.val := by
        rw [← f.map_val, ← CategoryTheory.comp_apply, ← F.map_comp, hk, g.map_val]
      refine ⟨Functor.Elements.homMk k hval, Subtype.ext (Prod.ext ?_ rfl)⟩
      exact Functor.Elements.hom_ext hk

/-- The constant simplicial set on the values of a set-valued functor at a point. -/
abbrev elementsConstant (x : C) : SSet.{max u v w} :=
  (Functor.const _).obj (ULift.{max u v} (F.obj x))

/-- A value at `x` gives the constant simplex on the corresponding element in every degree. -/
def elementsConstantInclusion (x : C) : elementsConstant F x ⟶ nerve F.Elements where
  app _ := ↾fun a ↦ (Functor.const _).obj (F.elementsMk x a.down)
  naturality _ _ _ := rfl

private theorem nervePoint_app {D : Type u} [Category.{v} D] (x : D)
    (d : SimplexCategoryᵒᵖ) (t : (Δ[0] : SSet.{max u v}).obj d) :
    (NerveSimplices.point x).app d t = (Functor.const _).obj x := by
  have h : NerveSimplices.point x = SSet.const (nerveEquiv.symm x) :=
    SSet.yonedaEquiv_symm_zero (X := nerve D) _
  rw [h]
  rfl

private theorem elementsSimplex_eq_const {n : ℕ} {x : C}
    (s : ComposableArrows F.Elements n) (h : s ⋙ Functor.Elements.π F = (Functor.const _).obj x) :
    s = (Functor.const _).obj
      (F.elementsMk x (F.map (eqToHom (Functor.congr_obj h 0)) (s.obj 0).val)) := by
  let b (i : Fin (n + 1)) : (s.obj i).obj = x := Functor.congr_obj h i
  let a := F.map (eqToHom (b 0)) (s.obj 0).val
  have ho (i : Fin (n + 1)) : s.obj i = F.elementsMk x a := by
    refine Functor.Elements.ext _ _ (b i) ?_
    let g : (0 : Fin (n + 1)) ⟶ i := homOfLE (Fin.zero_le i)
    have hg : (s.map g).hom ≫ eqToHom (b i) = eqToHom (b 0) := by
      change (s ⋙ Functor.Elements.π F).map g ≫ eqToHom (b i) = _
      rw [Functor.congr_hom h g]
      simp [b]
    simpa only [F.map_comp, CategoryTheory.comp_apply, Functor.Elements.Hom.map_val]
      using congrArg (fun k ↦ F.map k (s.obj 0).val) hg
  refine CategoryTheory.Functor.ext ho fun i j g ↦ Functor.Elements.hom_ext ?_
  change (Functor.Elements.π F).map (s.map g) =
    (Functor.Elements.π F).map (eqToHom (ho i) ≫ 𝟙 _ ≫ eqToHom (ho j).symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map,
    CategoryTheory.Functor.map_id]
  exact Functor.congr_hom h g

/-- The constant simplicial set on the elements at `x` is a strict pullback of the nerve
projection along the vertex at `x`. -/
theorem elementsConstant_isPullback (x : C) :
    IsPullback (elementsConstantInclusion F x) (SSet.stdSimplex.isTerminalObj₀.from _)
      (nerveMap (Functor.Elements.π F)) (NerveSimplices.point x) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro a
    change (Functor.const _).obj (F.elementsMk x a.down) ⋙ Functor.Elements.π F =
      (NerveSimplices.point x).app d _
    rw [nervePoint_app]
    rfl
  · intro a b hab
    apply ULift.ext
    have h : F.elementsMk x a.down = F.elementsMk x b.down :=
      congrArg (fun s : (nerve F.Elements).obj d ↦ s.obj 0) hab.1
    exact eq_of_heq (Functor.Elements.mk.inj h).2
  · intro s t h
    rw [nervePoint_app] at h
    let a : ULift.{max u v} (F.obj x) :=
      ⟨F.map (eqToHom (Functor.congr_obj h 0)) (s.obj 0).val⟩
    refine ⟨a, (elementsSimplex_eq_const F s h).symm, ?_⟩
    exact SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The actual strict fiber over `x` is isomorphic to the constant simplicial set. -/
noncomputable def elementsStrictFiberIso (x : C) :
    pullback (nerveMap (Functor.Elements.π F)) (NerveSimplices.point x) ≅
      elementsConstant F x :=
  (elementsConstant_isPullback F x).isoPullback.symm

/-- The inverse of the fiber comparison sends each simplex to its constant element simplex. -/
@[reassoc]
theorem elementsStrictFiberIso_inv_fst (x : C) :
    (elementsStrictFiberIso F x).inv ≫ pullback.fst _ _ = elementsConstantInclusion F x :=
  (elementsConstant_isPullback F x).isoPullback_hom_fst

/-- The actual edge in the nerve that lifts `f` from the prescribed element `a`. -/
abbrev elementsEdgeLift {x y : C} (f : x ⟶ y) (a : F.obj x) :
    (Δ[1] : SSet.{max u v w}) ⟶ nerve F.Elements :=
  NerveSimplices.edge (elementsArrowLift F f a)

@[reassoc]
theorem elementsEdgeLift_projection {x y : C} (f : x ⟶ y) (a : F.obj x) :
    elementsEdgeLift F f a ≫ nerveMap (Functor.Elements.π F) = NerveSimplices.edge f :=
  NerveSimplices.edge_map _ _

/-- The source of the lifted arrow is the prescribed element in its strict fiber. -/
theorem elementsEdgeLift_source {x y : C} (f : x ⟶ y) (a : F.obj x) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ elementsEdgeLift F f a =
      NerveSimplices.point (F.elementsMk x a) :=
  NerveSimplices.edge_source _

/-- Under the fiber identification, the endpoint of the lifted arrow is `F.map f a`. -/
theorem elementsEdgeLift_target {x y : C} (f : x ⟶ y) (a : F.obj x) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ elementsEdgeLift F f a =
      NerveSimplices.point (F.elementsMk y (F.map f a)) :=
  NerveSimplices.edge_target _

/-- The projection of the lift and its source determine the edge, and hence its target. -/
theorem elementsEdgeLift_unique {x y : C} (f : x ⟶ y) (a : F.obj x)
    (e : (Δ[1] : SSet.{max u v w}) ⟶ nerve F.Elements)
    (he : e ≫ nerveMap (Functor.Elements.π F) = NerveSimplices.edge f)
    (hs : SSet.stdSimplex.δ (1 : Fin 2) ≫ e =
      NerveSimplices.point (F.elementsMk x a)) :
    e = elementsEdgeLift F f a := by
  obtain ⟨s, t, g, rfl⟩ := NerveSimplices.edge_exists e
  have hsource := NerveSimplices.point_injective ((NerveSimplices.edge_source g).symm.trans hs)
  subst s
  rw [NerveSimplices.edge_map] at he
  have hArrow := NerveSimplices.arrow_eq_of_edge_eq he
  cases t with
  | @mk z b =>
    have hz : z = y := congrArg Arrow.right hArrow
    subst z
    have hg : g.hom = f := (Arrow.mk_inj _ _).mp hArrow
    have hb : F.map f a = b := hg ▸ g.map_val
    subst b
    exact congrArg NerveSimplices.edge (Functor.Elements.hom_ext hg)

end Elements

section Corepresentable

variable {C : Type u} [Category.{v} C] (x : C)

/-- The category of elements of the covariant hom functor is the ordinary undercategory. -/
def elementsCoyonedaEquivUnder : (coyoneda.obj (op x)).Elements ≌ Under x where
  functor :=
    { obj := fun a ↦ Under.mk a.val
      map := fun f ↦ Under.homMk f.hom f.map_val }
  inverse :=
    { obj := fun y ↦ (coyoneda.obj (op x)).elementsMk y.right y.hom
      map := fun f ↦ Functor.Elements.homMk f.right (Under.w f) }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- The comparison with the undercategory uses its usual forgetful projection. -/
theorem elementsCoyonedaEquivUnder_comp_forget :
    (elementsCoyonedaEquivUnder x).functor ⋙ Under.forget x =
      Functor.Elements.π (coyoneda.obj (op x)) :=
  rfl

end Corepresentable

end HigherToposTheory
