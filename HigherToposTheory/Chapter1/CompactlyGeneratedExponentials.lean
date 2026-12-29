module

public import HigherToposTheory.Chapter1.TopologicalCategories
public import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Topology.CompactOpen

import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Function spaces of compactly generated weakly Hausdorff spaces

The mapping object has the compact generation of the compact-open
topology. It is right adjoint to the compactly generated product with its
source, using the Book's existing cartesian monoidal structure.

This supplies function spaces for the topological model in
[HTT Remark 1.2.16.3, printed p. 52](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
The comparison with the nerve of the category of Kan complexes is separate.
-/

public section

open CategoryTheory Topology
open scoped MonoidalCategory Topology

universe u

set_option autoImplicit false

namespace HigherToposTheory

private theorem isClosed_eq_on_compHaus {Y : Type u} [TopologicalSpace Y]
    (h : IsWeakHausdorff Y) (K : CompHaus.{u}) (f g : C(K, Y)) :
    IsClosed {k : K | f k = g k} := by
  let L := CompHaus.of (K ⊕ K)
  let t : C(L, Y) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  let : T2Space (Set.range t) := h.t2Space_range L t
  let f' : C(K, Set.range t) := ⟨fun k ↦ ⟨f k, ⟨Sum.inl k, rfl⟩⟩,
    f.continuous.subtype_mk _⟩
  let g' : C(K, Set.range t) := ⟨fun k ↦ ⟨g k, ⟨Sum.inr k, rfl⟩⟩,
    g.continuous.subtype_mk _⟩
  convert isClosed_eq f'.continuous g'.continuous using 1
  ext k
  change f k = g k ↔ f' k = g' k
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

-- The preimage of a compact test image is the projection of the closed
-- relation on the two compact test spaces defined by equality in every coordinate.
private theorem isWeakHausdorff_of_evaluations {A Y : Type u}
    [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A] [TopologicalSpace Y]
    (hY : IsWeakHausdorff Y) {ι : Type u} (e : ι → C(A, Y))
    (he : ∀ a b, (∀ i, e i a = e i b) → a = b) : IsWeakHausdorff A := by
  intro K f
  apply UCompactlyGeneratedSpace.isClosed
  intro L g
  let equalPairs : Set (K × L) := {p | f p.1 = g p.2}
  have hPairs : IsClosed equalPairs := by
    have hEq : equalPairs = ⋂ i, {p : K × L | e i (f p.1) = e i (g p.2)} := by
      ext p
      exact ⟨fun h ↦ Set.mem_iInter.2 (fun i ↦ congrArg (e i) h),
        fun h ↦ he _ _ (Set.mem_iInter.1 h)⟩
    rw [hEq]
    apply isClosed_iInter
    intro i
    exact isClosed_eq_on_compHaus hY (CompHaus.of (K × L))
      ⟨fun p ↦ e i (f p.1), (e i).continuous.comp (f.continuous.comp continuous_fst)⟩
      ⟨fun p ↦ e i (g p.2), (e i).continuous.comp (g.continuous.comp continuous_snd)⟩
  have hPreimage : g ⁻¹' Set.range f = Prod.snd '' equalPairs := by
    ext l
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(k, l), hk, rfl⟩
    · rintro ⟨⟨k, l'⟩, hk, rfl⟩
      exact ⟨k, hk⟩
  rw [hPreimage]
  exact isClosedMap_snd_of_compactSpace _ hPairs

/-- The compact generation of the compact-open topology is weakly Hausdorff
when the codomain is weakly Hausdorff. -/
theorem IsWeakHausdorff.compactOpen_compactlyGenerated {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsWeakHausdorff Y) :
    @IsWeakHausdorff C(X, Y) (TopologicalSpace.compactlyGenerated.{u} C(X, Y)) := by
  let generated := TopologicalSpace.compactlyGenerated.{u} C(X, Y)
  have hA : @UCompactlyGeneratedSpace.{u} C(X, Y) generated :=
    @compactGeneration_isCompactlyGenerated C(X, Y) ContinuousMap.compactOpen
  let eval (x : X) : @ContinuousMap C(X, Y) Y generated _ :=
    @ContinuousMap.mk C(X, Y) Y generated _ (fun f ↦ f x)
      (@continuous_le_dom _ _ (fun f : C(X, Y) ↦ f x) ContinuousMap.compactOpen generated _
        (@compactGeneration_refines _ ContinuousMap.compactOpen) (continuous_eval_const x))
  refine @isWeakHausdorff_of_evaluations C(X, Y) Y generated hA _ hY X eval ?_
  intro a b h
  apply ContinuousMap.ext
  intro x
  exact h x

local notation "CG" => CompactlyGeneratedWeakHausdorff

/-- The function space with the compact generation of the compact-open topology. -/
@[expose]
def cgFunctionSpace (X Y : CG) : CG :=
  let A := C(X.obj, Y.obj)
  ⟨{ toTop := @TopCat.of A (TopologicalSpace.compactlyGenerated.{u} A)
     is_compactly_generated := compactGeneration_isCompactlyGenerated A },
    Y.property.compactOpen_compactlyGenerated⟩

/-- A point of the function space is a continuous map. -/
abbrev cgFunction (X Y : CG) (f : (cgFunctionSpace X Y).obj) : C(X.obj, Y.obj) := f

private def toCompactOpen (X Y : CG) :
    @ContinuousMap (cgFunctionSpace X Y).obj C(X.obj, Y.obj)
      (cgFunctionSpace X Y).obj.toTop.str ContinuousMap.compactOpen :=
  @ContinuousMap.mk _ _ (cgFunctionSpace X Y).obj.toTop.str ContinuousMap.compactOpen
    (cgFunction X Y)
    (@continuous_le_dom _ _ (cgFunction X Y) ContinuousMap.compactOpen
      (cgFunctionSpace X Y).obj.toTop.str ContinuousMap.compactOpen
      (@compactGeneration_refines _ ContinuousMap.compactOpen)
      (@continuous_id _ ContinuousMap.compactOpen))

noncomputable section

/-- Evaluation on the compactly generated product. -/
def cgEvaluate (X Y : CG) : X ⊗ cgFunctionSpace X Y ⟶ Y :=
  cgHom ⟨fun p ↦ cgFunction X Y p.2 p.1, by
    apply continuous_from_uCompactlyGeneratedSpace
    intro K g
    -- Restriction along the projected input lets us evaluate on K itself.
    let x : C(K, X.obj) := ⟨fun k ↦ (g k).1,
      (cgContinuousMap (CartesianMonoidalCategory.fst X (cgFunctionSpace X Y))).continuous.comp
        g.continuous⟩
    let f : C(K, C(X.obj, Y.obj)) := (toCompactOpen X Y).comp
      ((cgContinuousMap (CartesianMonoidalCategory.snd X (cgFunctionSpace X Y))).comp g)
    have h : Continuous (fun k : K ↦ (f k).comp x) :=
      (ContinuousMap.continuous_precomp x).comp f.continuous
    convert h.eval continuous_id using 1
    funext k
    rfl⟩

@[simp]
theorem cgEvaluate_apply (X Y : CG) (x : X.obj) (f : (cgFunctionSpace X Y).obj) :
    cgContinuousMap (cgEvaluate X Y) (x, f) = cgFunction X Y f x := by
  rfl

/-- Transpose a continuous map on the compactly generated product. -/
def cgCurry {X Z Y : CG} (f : X ⊗ Z ⟶ Y) : Z ⟶ cgFunctionSpace X Y :=
  let transpose : C(Z.obj, C(X.obj, Y.obj)) :=
    ⟨fun z ↦ (cgContinuousMap f).comp
        (cgContinuousMap (CartesianMonoidalCategory.lift (𝟙 X)
          (cgHom (ContinuousMap.const X.obj z)))), by
      apply continuous_from_uCompactlyGeneratedSpace
      intro K g
      -- Currying on the probe uses the ordinary product with the compact space K.
      let : UCompactlyGeneratedSpace.{u} (K × X.obj) :=
        compactlyGenerated_prod_of_compactHausdorff K X.obj
      let v : C(K × X.obj, X.obj × Z.obj) :=
        ⟨fun p ↦ (p.2, g p.1), continuous_snd.prodMk (g.continuous.comp continuous_fst)⟩
      let w : C(K × X.obj, (X ⊗ Z).obj) :=
        ⟨v, continuous_into_compactGeneration v⟩
      exact (ContinuousMap.curry ((cgContinuousMap f).comp w)).continuous⟩
  cgHom ⟨transpose, continuous_into_compactGeneration transpose⟩

@[simp]
theorem cgCurry_apply {X Z Y : CG} (f : X ⊗ Z ⟶ Y) (z : Z.obj) (x : X.obj) :
    cgFunction X Y (cgContinuousMap (cgCurry f) z) x = cgContinuousMap f (x, z) := by
  rfl

/-- Uncurrying is evaluation after pairing with the input point. -/
def cgUncurry {X Z Y : CG} (g : Z ⟶ cgFunctionSpace X Y) : X ⊗ Z ⟶ Y :=
  (𝟙 X ⊗ₘ g) ≫ cgEvaluate X Y

@[simp]
theorem cgUncurry_apply {X Z Y : CG} (g : Z ⟶ cgFunctionSpace X Y) (x : X.obj) (z : Z.obj) :
    cgContinuousMap (cgUncurry g) (x, z) = cgFunction X Y (cgContinuousMap g z) x := by
  rfl

private theorem cgHom_ext {X Y : CG} {f g : X ⟶ Y}
    (h : ∀ x, cgContinuousMap f x = cgContinuousMap g x) : f = g :=
  ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext f.hom g.hom h)

/-- The bijection between maps out of a product and maps into the function space. -/
def cgFunctionHomEquiv (X Z Y : CG) : (X ⊗ Z ⟶ Y) ≃ (Z ⟶ cgFunctionSpace X Y) where
  toFun := cgCurry
  invFun := cgUncurry
  left_inv _ := cgHom_ext (fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := cgHom_ext (fun _ ↦ ContinuousMap.ext (fun _ ↦ rfl))

/-- Postcomposition is continuous between the compactly generated function spaces. -/
def cgFunctionSpacePostcomp {X Y Y' : CG} (f : Y ⟶ Y') :
    cgFunctionSpace X Y ⟶ cgFunctionSpace X Y' :=
  let postcompose : C((cgFunctionSpace X Y).obj, C(X.obj, Y'.obj)) :=
    ⟨fun g ↦ (cgContinuousMap f).comp (toCompactOpen X Y g),
      (ContinuousMap.continuous_postcomp _).comp (toCompactOpen X Y).continuous⟩
  cgHom ⟨postcompose, continuous_into_compactGeneration postcompose⟩

/-- The function-space functor acts by continuous postcomposition. -/
@[expose]
def cgFunctionSpaceFunctor (X : CG) : CG ⥤ CG where
  obj := cgFunctionSpace X
  map f := cgFunctionSpacePostcomp f
  map_id _ := by
    exact cgHom_ext (fun _ ↦ ContinuousMap.ext (fun _ ↦ rfl))
  map_comp _ _ := by
    exact cgHom_ext (fun _ ↦ ContinuousMap.ext (fun _ ↦ rfl))

/-- The function-space functor is right adjoint to product with the source. -/
def cgFunctionAdjunction (X : CG) :
    MonoidalCategory.tensorLeft X ⊣ cgFunctionSpaceFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z Y ↦ cgFunctionHomEquiv X Z Y
      homEquiv_naturality_left_symm := fun _ _ ↦ cgHom_ext (fun ⟨_, _⟩ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ cgHom_ext (fun _ ↦ ContinuousMap.ext (fun _ ↦ rfl)) }

theorem cgFunctionAdjunction_homEquiv_apply (X Z Y : CG) (f : X ⊗ Z ⟶ Y) :
    (cgFunctionAdjunction X).homEquiv Z Y f = cgCurry f := by
  rfl

@[simp]
theorem cgUncurry_cgCurry {X Z Y : CG} (f : X ⊗ Z ⟶ Y) :
    cgUncurry (cgCurry f) = f :=
  (cgFunctionHomEquiv X Z Y).left_inv f

@[simp]
theorem cgCurry_cgUncurry {X Z Y : CG} (g : Z ⟶ cgFunctionSpace X Y) :
    cgCurry (cgUncurry g) = g :=
  (cgFunctionHomEquiv X Z Y).right_inv g

/-- The Book's compactly generated product is cartesian closed. -/
instance cgMonoidalClosed : MonoidalClosed (CompactlyGeneratedWeakHausdorff.{u}) where
  closed X := ⟨cgFunctionSpaceFunctor X, cgFunctionAdjunction X⟩

end

end HigherToposTheory
