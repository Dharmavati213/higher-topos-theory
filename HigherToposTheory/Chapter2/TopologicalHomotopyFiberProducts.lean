module

public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import Mathlib.Topology.CompactOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment

/-!
# Homotopy fiber products in topological categories

[HTT Example 1.2.13.2, printed pp. 46–47](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65).
The presheaf of a cospan records maps to its two source objects and a path
between their composites. A homotopy fiber product represents this
presheaf by weak homotopy equivalences. The comparison from an ordinary
pullback is determined in the path-component category, and the two
projections determine a map to a pullback in that category when one exists.

The example file distinguishes the strict and path-space fibers of the
two endpoint maps into the real line. Comparison examples involving
representing objects remain open.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite
open scoped MonoidalCategory Topology

set_option autoImplicit false

universe u v

namespace HigherToposTheory

/-- The path-space model for a cospan of spaces, with the subspace topology
from the two sources and the compact-open path space in the target. -/
abbrev PathSpacePullback {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) :=
  {p : X × Y × C(unitInterval, Z) // p.2.2 0 = f p.1 ∧ p.2.2 1 = g p.2.1}

namespace PathSpacePullback

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Z)} {g : C(Y, Z)}

/-- The left coordinate of a path-space point. -/
abbrev left (p : PathSpacePullback f g) : X := p.val.1

/-- The right coordinate of a path-space point. -/
abbrev right (p : PathSpacePullback f g) : Y := p.val.2.1

/-- The path between the two composites. -/
abbrev path (p : PathSpacePullback f g) : C(unitInterval, Z) := p.val.2.2

@[ext]
theorem ext {p q : PathSpacePullback f g}
    (h₁ : p.left = q.left) (h₂ : p.right = q.right) (h₃ : p.path = q.path) :
    p = q :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- A strictly commuting pair determines a point with constant path. -/
def ofStrict (x : X) (y : Y) (h : f x = g y) : PathSpacePullback f g :=
  ⟨(x, y, ContinuousMap.const _ (f x)), rfl, h⟩

private def map {X' Y' Z' : Type u}
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
    {f' : C(X', Z')} {g' : C(Y', Z')}
    (a : C(X, X')) (b : C(Y, Y')) (c : C(Z, Z'))
    (ha : f'.comp a = c.comp f) (hb : g'.comp b = c.comp g) :
    C(PathSpacePullback f g, PathSpacePullback f' g') where
  toFun p := ⟨(a p.left, b p.right, c.comp p.path),
    by
      change c (p.path 0) = f' (a p.left)
      rw [p.property.1]
      exact (ContinuousMap.congr_fun ha p.left).symm,
    by
      change c (p.path 1) = g' (b p.right)
      rw [p.property.2]
      exact (ContinuousMap.congr_fun hb p.right).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (a.continuous.comp continuous_subtype_val.fst).prodMk
      ((b.continuous.comp continuous_subtype_val.snd.fst).prodMk
        ((ContinuousMap.continuous_postcomp c).comp continuous_subtype_val.snd.snd))

end PathSpacePullback

namespace TopologicalCategory

noncomputable section

/-- The ordinary category with one morphism for each point of the corresponding hom space. -/
abbrev Underlying (C : TopologicalCategory.{u, v}) :=
  ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C

variable {C : TopologicalCategory.{u, v}}

/-- The enriched hom space for objects of the underlying ordinary category. -/
abbrev underlyingHomSpace (X Y : Underlying C) :=
  homSpace (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)

/-- Evaluate an ordinary morphism as a point of its enriched hom space. -/
abbrev pointOfUnderlyingHom {X Y : Underlying C} (f : X ⟶ Y) : underlyingHomSpace X Y :=
  underlyingPoint (x := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X) (y := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y) f

private theorem point_id (X : Underlying C) :
    pointOfUnderlyingHom (𝟙 X) = identityPoint (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X) := by
  simpa only [underlyingPoint, identityPoint] using
    congrArg (fun k ↦ cgContinuousMap k PUnit.unit) (ForgetEnrichment.homTo_id CompactlyGeneratedWeakHausdorff.{u} X)

private theorem point_comp {X Y Z : Underlying C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointOfUnderlyingHom (f ≫ g) = composePoints (pointOfUnderlyingHom f) (pointOfUnderlyingHom g) := rfl

private theorem compose_id {X Y : Underlying C} (a : underlyingHomSpace X Y) :
    composePoints a (identityPoint (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)) = a :=
  congrArg (fun k ↦ cgContinuousMap k a)
    (e_comp_id CompactlyGeneratedWeakHausdorff.{u} (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y))

private theorem id_compose {X Y : Underlying C} (a : underlyingHomSpace X Y) :
    composePoints (identityPoint (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X)) a = a :=
  congrArg (fun k ↦ cgContinuousMap k a)
    (e_id_comp CompactlyGeneratedWeakHausdorff.{u} (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y))

private theorem compose_assoc {X Y Z T : Underlying C}
    (a : underlyingHomSpace X Y) (b : underlyingHomSpace Y Z) (c : underlyingHomSpace Z T) :
    composePoints (composePoints a b) c = composePoints a (composePoints b c) :=
  congrArg (fun k ↦ cgContinuousMap k (a, b, c))
    (e_assoc CompactlyGeneratedWeakHausdorff.{u} (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Y)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} T))

private def postcomposePoint (W : Underlying C) {X Z : Underlying C} (b : underlyingHomSpace X Z) :
    C(underlyingHomSpace W X, underlyingHomSpace W Z) :=
  cgContinuousMap (CartesianMonoidalCategory.lift (𝟙 _)
    (cgHom (ContinuousMap.const (underlyingHomSpace W X) b)) ≫ eComp CompactlyGeneratedWeakHausdorff.{u}
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} W)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X)
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z))

/-- Continuous postcomposition with an underlying morphism. -/
def postcomposeUnderlyingHom (W : Underlying C) {X Z : Underlying C} (f : X ⟶ Z) :
    C(underlyingHomSpace W X, underlyingHomSpace W Z) :=
  postcomposePoint W (pointOfUnderlyingHom f)

private def precompose {V W : Underlying C} (a : underlyingHomSpace V W) (X : Underlying C) :
    C(underlyingHomSpace W X, underlyingHomSpace V X) :=
  cgContinuousMap (CartesianMonoidalCategory.lift
    (cgHom (ContinuousMap.const (underlyingHomSpace W X) a)) (𝟙 _) ≫ eComp CompactlyGeneratedWeakHausdorff.{u}
      (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} V) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} W) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} X))

private theorem compose_precompose {V W X Z : Underlying C} (k : V ⟶ W) (f : X ⟶ Z) :
    (postcomposeUnderlyingHom V f).comp (precompose (pointOfUnderlyingHom k) X) =
      (precompose (pointOfUnderlyingHom k) Z).comp (postcomposeUnderlyingHom W f) := by
  apply ContinuousMap.ext
  intro x
  exact compose_assoc (pointOfUnderlyingHom k) x (pointOfUnderlyingHom f)

variable {X Y Z : Underlying C} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The mapping-space value of the homotopy fiber product at a test object. -/
abbrev homotopyFiberProductSpace {X Y Z : Underlying C} (f : X ⟶ Z) (g : Y ⟶ Z) (W : Underlying C) : Type u :=
  PathSpacePullback (X := underlyingHomSpace W X) (Y := underlyingHomSpace W Y)
    (Z := underlyingHomSpace W Z) (postcomposeUnderlyingHom W f) (postcomposeUnderlyingHom W g)

/-- Precomposition acts continuously on the two morphisms and on the
path between their composites. -/
def precomposeHomotopyFiberProduct {V W : Underlying C} (k : V ⟶ W) :
    C(homotopyFiberProductSpace (C := C) f g W, homotopyFiberProductSpace (C := C) f g V) :=
  PathSpacePullback.map
    (X := underlyingHomSpace W X) (Y := underlyingHomSpace W Y) (Z := underlyingHomSpace W Z)
    (X' := underlyingHomSpace V X) (Y' := underlyingHomSpace V Y) (Z' := underlyingHomSpace V Z)
    (f := postcomposeUnderlyingHom W f) (g := postcomposeUnderlyingHom W g)
    (f' := postcomposeUnderlyingHom V f) (g' := postcomposeUnderlyingHom V g)
    (precompose (pointOfUnderlyingHom k) X) (precompose (pointOfUnderlyingHom k) Y)
    (precompose (pointOfUnderlyingHom k) Z) (compose_precompose k f) (compose_precompose k g)

/-- The presheaf of path-space triples on the ordinary category underlying
the topological category. It acts by precomposition in each coordinate. -/
@[expose] def homotopyFiberProductPresheaf : (Underlying C)ᵒᵖ ⥤ TopCat.{u} where
  obj W := TopCat.of (homotopyFiberProductSpace (C := C) f g W.unop)
  map k := TopCat.ofHom (precomposeHomotopyFiberProduct (C := C) f g k.unop)
  map_id W := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    apply PathSpacePullback.ext
    · change composePoints (pointOfUnderlyingHom (𝟙 W.unop)) p.left = p.left
      rw [point_id]
      exact id_compose p.left
    · change composePoints (pointOfUnderlyingHom (𝟙 W.unop)) p.right = p.right
      rw [point_id]
      exact id_compose p.right
    · apply ContinuousMap.ext
      intro t
      change composePoints (pointOfUnderlyingHom (𝟙 W.unop)) (p.path t) = p.path t
      rw [point_id]
      exact id_compose (p.path t)
  map_comp {W V U} k l := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    apply PathSpacePullback.ext
    · change composePoints (pointOfUnderlyingHom (l.unop ≫ k.unop)) p.left =
        composePoints (pointOfUnderlyingHom l.unop) (composePoints (pointOfUnderlyingHom k.unop) p.left)
      rw [point_comp]
      exact compose_assoc (pointOfUnderlyingHom l.unop) (pointOfUnderlyingHom k.unop) p.left
    · change composePoints (pointOfUnderlyingHom (l.unop ≫ k.unop)) p.right =
        composePoints (pointOfUnderlyingHom l.unop) (composePoints (pointOfUnderlyingHom k.unop) p.right)
      rw [point_comp]
      exact compose_assoc (pointOfUnderlyingHom l.unop) (pointOfUnderlyingHom k.unop) p.right
    · apply ContinuousMap.ext
      intro t
      change composePoints (pointOfUnderlyingHom (l.unop ≫ k.unop)) (p.path t) =
        composePoints (pointOfUnderlyingHom l.unop) (composePoints (pointOfUnderlyingHom k.unop) (p.path t))
      rw [point_comp]
      exact compose_assoc (pointOfUnderlyingHom l.unop) (pointOfUnderlyingHom k.unop) (p.path t)

private theorem continuous_composePath {W P Z' : Underlying C}
    (p : C(unitInterval, underlyingHomSpace P Z')) :
    Continuous (fun a : underlyingHomSpace W P ↦ (precompose a Z').comp p) := by
  apply continuous_from_uCompactlyGeneratedSpace
  intro K k
  let A : CompactlyGeneratedWeakHausdorff.{u} := ⟨CompactlyGenerated.of (K × unitInterval), isWeakHausdorff_of_t2 _⟩
  exact (ContinuousMap.curry (cgContinuousMap (CartesianMonoidalCategory.lift
    (cgHom (X := A) (k.comp ContinuousMap.fst)) (cgHom (p.comp ContinuousMap.snd)) ≫
      eComp CompactlyGeneratedWeakHausdorff.{u} (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} W) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} P)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} Z')))).continuous

/-- The comparison determined by a path-space point at a proposed
representing object. On the path coordinate this composes every point of
the path with the input morphism. -/
def homotopyFiberProductComparison {P : Underlying C} (p : homotopyFiberProductSpace (C := C) f g P)
    (W : Underlying C) : C(underlyingHomSpace W P, homotopyFiberProductSpace (C := C) f g W) where
  toFun a := ⟨(composePoints a p.left, composePoints a p.right, (precompose a Z).comp p.path),
    by
      change composePoints a (p.path 0) = composePoints (composePoints a p.left) (pointOfUnderlyingHom f)
      rw [p.property.1]
      exact (compose_assoc a p.left (pointOfUnderlyingHom f)).symm,
    by
      change composePoints a (p.path 1) = composePoints (composePoints a p.right) (pointOfUnderlyingHom g)
      rw [p.property.2]
      exact (compose_assoc a p.right (pointOfUnderlyingHom g)).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (postcomposePoint W p.left).continuous.prodMk
      ((postcomposePoint W p.right).continuous.prodMk (continuous_composePath p.path))

/-- On an actual morphism the comparison evaluates the presheaf action
on the chosen representing point. -/
theorem homotopyFiberProductComparison_apply_point {P W : Underlying C}
    (p : homotopyFiberProductSpace (C := C) f g P) (a : W ⟶ P) :
    homotopyFiberProductComparison f g (P := P) p W (pointOfUnderlyingHom a) =
      (homotopyFiberProductPresheaf f g).map a.op p := by
  rfl

/-- A point of the path-space presheaf that represents it up to weak
homotopy equivalence at every object. -/
structure HomotopyFiberProduct (P : Underlying C) where
  point : homotopyFiberProductSpace (C := C) f g P
  weakEquivalence (W : Underlying C) :
    IsWeakHomotopyEquivalence (homotopyFiberProductComparison f g (P := P) point W)

/-- A strict cone gives the point of the presheaf with constant path. -/
def strictConePoint (s : PullbackCone f g) : homotopyFiberProductSpace (C := C) f g s.pt :=
  PathSpacePullback.ofStrict (pointOfUnderlyingHom s.fst) (pointOfUnderlyingHom s.snd) <| by
    exact congrArg (fun k : s.pt ⟶ Z ↦ pointOfUnderlyingHom k) s.condition

variable {f g} {P : Underlying C}

/-- The canonical morphism in the path-component category from a strict cone,
in particular from an ordinary pullback, to the homotopy fiber product. -/
def HomotopyFiberProduct.fromStrictCone (p : HomotopyFiberProduct f g P) (s : PullbackCone f g) :
    (toHomotopyCategory C).obj s.pt ⟶ (toHomotopyCategory C).obj P :=
  (Equiv.ofBijective _ (p.weakEquivalence s.pt).1).symm (ZerothHomotopy.mk (strictConePoint f g s))

theorem HomotopyFiberProduct.fromStrictCone_spec (p : HomotopyFiberProduct f g P)
    (s : PullbackCone f g) :
    zerothHomotopyMap (homotopyFiberProductComparison f g (P := P) p.point s.pt) (p.fromStrictCone s) =
      ZerothHomotopy.mk (strictConePoint f g s) :=
  (Equiv.ofBijective _ (p.weakEquivalence s.pt).1).apply_symm_apply _

/-- The strict cone determines a unique class whose image is the class of
its constant-path point. -/
theorem HomotopyFiberProduct.fromStrictCone_unique (p : HomotopyFiberProduct f g P)
    (s : PullbackCone f g) (k : (toHomotopyCategory C).obj s.pt ⟶ (toHomotopyCategory C).obj P)
    (hk : zerothHomotopyMap (homotopyFiberProductComparison f g (P := P) p.point s.pt) k =
      ZerothHomotopy.mk (strictConePoint f g s)) :
    k = p.fromStrictCone s :=
  (p.weakEquivalence s.pt).1.injective (hk.trans (p.fromStrictCone_spec s).symm)

/-- The two projections commute in the path-component category. The
representing path gives the required equality of classes. -/
def HomotopyFiberProduct.homotopyCategoryCone (p : HomotopyFiberProduct f g P) :
    PullbackCone ((toHomotopyCategory C).map f) ((toHomotopyCategory C).map g) :=
  PullbackCone.mk (classOf p.point.left) (classOf p.point.right) (by
    change classOf p.point.left ≫ classOf (pointOfUnderlyingHom f) = classOf p.point.right ≫ classOf (pointOfUnderlyingHom g)
    rw [← classOf_composePoints, ← classOf_composePoints]
    exact (classOf_eq_iff _ _).mpr ⟨{
      toContinuousMap := p.point.path
      source' := p.point.property.1
      target' := p.point.property.2 }⟩)

/-- The map from the homotopy fiber product to an ordinary pullback formed
in the path-component category. -/
def HomotopyFiberProduct.toHomotopyCategoryPullback (p : HomotopyFiberProduct f g P)
    {s : PullbackCone ((toHomotopyCategory C).map f) ((toHomotopyCategory C).map g)}
    (hs : IsLimit s) : (toHomotopyCategory C).obj P ⟶ s.pt :=
  hs.lift p.homotopyCategoryCone

theorem HomotopyFiberProduct.toHomotopyCategoryPullback_fst (p : HomotopyFiberProduct f g P)
    {s : PullbackCone ((toHomotopyCategory C).map f) ((toHomotopyCategory C).map g)}
    (hs : IsLimit s) : p.toHomotopyCategoryPullback hs ≫ s.fst = classOf p.point.left :=
  hs.fac p.homotopyCategoryCone WalkingCospan.left

theorem HomotopyFiberProduct.toHomotopyCategoryPullback_snd (p : HomotopyFiberProduct f g P)
    {s : PullbackCone ((toHomotopyCategory C).map f) ((toHomotopyCategory C).map g)}
    (hs : IsLimit s) : p.toHomotopyCategoryPullback hs ≫ s.snd = classOf p.point.right :=
  hs.fac p.homotopyCategoryCone WalkingCospan.right

end
end TopologicalCategory
end HigherToposTheory
