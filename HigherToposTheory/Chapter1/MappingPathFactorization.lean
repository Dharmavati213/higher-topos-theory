module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# The topological mapping-path factorization

A map factors through the space of pairs consisting of a source point
and a path starting at its image. The inclusion by constant paths is a
homotopy equivalence. Evaluation at the end is a Kan fibration after
taking singular complexes. If the original map is a weak homotopy
equivalence, the endpoint map lifts against realized simplicial
monomorphisms.

This uses the path-space construction of
[HTT Example 1.2.13.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65)
and gives a lifting step toward Whitehead's theorem for arbitrary CW
complexes as discussed in [HTT §1.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=34).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Topology SSet
open scoped unitInterval Topology SSet.modelCategoryQuillen

universe u

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

/-- The space of pairs `(x,p)` with a path starting at the image of `x`.
It has the subtype topology from the product with the compact-open path space. -/
@[expose]
def mappingPathSpace {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.{u} :=
  TopCat.of {p : X × C(I, Y) // p.2 0 = f p.1}

/-- The source includes by the constant path at its image. -/
def mappingPathIncl {X Y : TopCat.{u}} (f : X ⟶ Y) : X ⟶ mappingPathSpace f :=
  TopCat.ofHom ⟨fun x ↦ ⟨(x, ContinuousMap.const _ (f x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.hom.continuous)).subtype_mk _⟩

/-- Evaluation of the path at its final endpoint. -/
def mappingPathEnd {X Y : TopCat.{u}} (f : X ⟶ Y) : mappingPathSpace f ⟶ Y :=
  TopCat.ofHom ⟨fun p ↦ p.val.2 1,
    (continuous_eval_const 1).comp continuous_subtype_val.snd⟩

@[simp]
theorem mappingPathIncl_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    mappingPathIncl f x = ⟨(x, ContinuousMap.const _ (f x)), rfl⟩ := by
  rfl

@[simp]
theorem mappingPathEnd_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (p : mappingPathSpace f) :
    mappingPathEnd f p = p.val.2 1 := by
  rfl

/-- The source inclusion followed by endpoint evaluation is the original map. -/
@[reassoc (attr := simp)]
theorem mappingPathIncl_end {X Y : TopCat.{u}} (f : X ⟶ Y) :
    mappingPathIncl f ≫ mappingPathEnd f = f := by
  apply TopCat.ext
  intro x
  rfl

private def scaleTime (t s : I) : I :=
  ⟨t.val * s.val, mul_nonneg t.property.1 s.property.1,
    (mul_le_mul_of_nonneg_right t.property.2 s.property.1).trans (by simpa using s.property.2)⟩

private theorem continuous_scaleTime : Continuous (fun p : I × I ↦ scaleTime p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def shortenPath {Y : TopCat.{u}} (t : I) (p : C(I, Y)) : C(I, Y) :=
  p.comp ⟨scaleTime t, continuous_scaleTime.comp (continuous_const.prodMk continuous_id)⟩

private theorem continuous_shortenPath {Y : TopCat.{u}} :
    Continuous (fun p : I × C(I, Y) ↦ shortenPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.snd.eval (continuous_scaleTime.comp (continuous_fst.fst.prodMk continuous_snd))

/-- Shortening the path to its first endpoint gives a homotopy inverse to
the original constant-path inclusion. -/
def mappingPathHomotopyEquiv {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ContinuousMap.HomotopyEquiv X (mappingPathSpace f) where
  toFun := (mappingPathIncl f).hom
  invFun := ⟨fun p ↦ p.val.1, continuous_subtype_val.fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun ⟨t, p⟩ ↦ ⟨(p.val.1, shortenPath t p.val.2), by
      change p.val.2 (scaleTime t 0) = f p.val.1
      have hz : scaleTime t 0 = 0 := Subtype.ext (mul_zero _)
      rw [hz]
      exact p.property⟩
    continuous_toFun :=
      ((continuous_subtype_val.fst.comp continuous_snd).prodMk
        (continuous_shortenPath.comp
          (continuous_fst.prodMk (continuous_subtype_val.snd.comp continuous_snd)))).subtype_mk _
    map_zero_left := by
      intro p
      apply Subtype.ext
      refine Prod.ext rfl (ContinuousMap.ext (fun s ↦ ?_))
      change p.val.2 (scaleTime 0 s) = f p.val.1
      rw [show scaleTime 0 s = 0 from Subtype.ext (zero_mul _)]
      exact p.property
    map_one_left := by
      intro p
      apply Subtype.ext
      refine Prod.ext rfl (ContinuousMap.ext (fun s ↦ ?_))
      change p.val.2 (scaleTime 1 s) = p.val.2 s
      rw [show scaleTime 1 s = s from Subtype.ext (one_mul _)] }⟩

theorem mappingPathHomotopyEquiv_toFun {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (mappingPathHomotopyEquiv f).toFun = (mappingPathIncl f).hom := by
  rfl

private def mappingPathPath {X Y : TopCat.{u}} (f : X ⟶ Y) : mappingPathSpace f ⟶ TopCat.of C(I, Y) :=
  TopCat.ofHom ⟨fun p ↦ p.val.2, continuous_subtype_val.snd⟩

private def mappingPathPair {X Y : TopCat.{u}} (f : X ⟶ Y) : mappingPathSpace f ⟶ TopCat.of (X × Y) :=
  TopCat.ofHom ⟨fun p ↦ (p.val.1, p.val.2 1),
    continuous_subtype_val.fst.prodMk (mappingPathEnd f).hom.continuous⟩

private def mappingPathGraph {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.of (X × Y) ⟶ TopCat.of (Y × Y) :=
  TopCat.ofHom (f.hom.prodMap (ContinuousMap.id _))

private theorem mappingPathCone_eq {X Y : TopCat.{u}} (f : X ⟶ Y)
    (s : PullbackCone (pathEndpoints Y) (mappingPathGraph f)) (z : s.pt) :
    (s.fst z 0, s.fst z 1) = (f (s.snd z).1, (s.snd z).2) := by
  have h := ConcreteCategory.congr_hom s.condition z
  change pathEndpoints Y (s.fst z) = mappingPathGraph f (s.snd z) at h
  rw [pathEndpoints_apply] at h
  exact h

private theorem mappingPath_isPullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    IsPullback (mappingPathPath f) (mappingPathPair f) (pathEndpoints Y) (mappingPathGraph f) := by
  have hw : mappingPathPath f ≫ pathEndpoints Y = mappingPathPair f ≫ mappingPathGraph f := by
    apply TopCat.ext
    intro p
    change pathEndpoints Y p.val.2 = (f p.val.1, p.val.2 1)
    rw [pathEndpoints_apply]
    exact Prod.ext p.property rfl
  let liftCone (s : PullbackCone (pathEndpoints Y) (mappingPathGraph f)) :
      s.pt ⟶ mappingPathSpace f :=
    TopCat.ofHom ⟨fun a ↦ ⟨((s.snd a).1, s.fst a),
        congrArg Prod.fst (mappingPathCone_eq f s a)⟩,
      ((s.snd.hom.continuous.fst).prodMk s.fst.hom.continuous).subtype_mk _⟩
  apply IsPullback.of_isLimit' ⟨hw⟩
  refine PullbackCone.IsLimit.mk _ liftCone (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · apply TopCat.ext
    intro a
    rfl
  · apply TopCat.ext
    intro a
    change ((s.snd a).1, s.fst a 1) = s.snd a
    have h : s.fst a 1 = (s.snd a).2 :=
      congrArg (fun q : Y × Y ↦ q.2) (mappingPathCone_eq f s a)
    exact Prod.ext rfl h
  · apply TopCat.ext
    intro a
    have h₁ : (m a).val.2 = s.fst a := ConcreteCategory.congr_hom hm₁ a
    have h₂ : ((m a).val.1, (m a).val.2 1) = s.snd a := ConcreteCategory.congr_hom hm₂ a
    have h : (m a).val.1 = (s.snd a).1 := congrArg (fun q : X × Y ↦ q.1) h₂
    exact Subtype.ext (Prod.ext h h₁)

private theorem fibration_of_pullback {P X Y Z : SSet.{u}}
    {s : P ⟶ X} {f : P ⟶ Y} {g : X ⟶ Z} {t : Y ⟶ Z}
    (h : IsPullback s f g t) [Fibration g] : Fibration f := by
  apply (modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  let : HasLiftingProperty i g := (modelCategoryQuillen.fibration_iff g).1 inferInstance _ hi
  exact h.hasLiftingProperty i

/-- The singular image of the endpoint map in the mapping-path factorization
is a Kan fibration. -/
theorem fibration_singular_mappingPathEnd {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Fibration (TopCat.toSSet.map (mappingPathEnd f)) := by
  let S := TopCat.toSSet.{u}
  let : S.IsRightAdjoint := sSetTopAdj.isRightAdjoint
  let : Fibration (S.map (pathEndpoints Y)) := fibration_singular_pathEndpoints Y
  have hPair : Fibration (S.map (mappingPathPair f)) :=
    fibration_of_pullback ((mappingPath_isPullback f).map S)
  let : Fibration (S.map (terminalIsTerminal.from X)) :=
    (isFibrant_iff_of_isTerminal (S.map (terminalIsTerminal.from X))
      (terminalIsTerminal.isTerminalObj S)).1
      (singularSet_kanComplex X)
  have hProj : Fibration (S.map (TopCat.prodSnd (X := X) (Y := Y))) :=
    fibration_of_pullback
      ((IsPullback.of_is_product (TopCat.prodBinaryFanIsLimit X Y) terminalIsTerminal).map S)
  have hEnd : mappingPathPair f ≫ TopCat.prodSnd = mappingPathEnd f := by
    apply TopCat.ext
    intro p
    rfl
  change Fibration (S.map (mappingPathEnd f))
  rw [← hEnd, Functor.map_comp]
  infer_instance

/-- Endpoint evaluation is a weak homotopy equivalence exactly when the
factored map is a weak homotopy equivalence. -/
theorem mappingPathEnd_weakHomotopyEquivalence_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence (mappingPathEnd f).hom ↔ IsWeakHomotopyEquivalence f.hom := by
  let e := mappingPathHomotopyEquiv f
  have h : IsWeakHomotopyEquivalence (mappingPathIncl f).hom :=
    isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun e.left_inv.some e.right_inv.some
  have he : (mappingPathEnd f).hom.comp (mappingPathIncl f).hom = f.hom :=
    congrArg TopCat.Hom.hom (mappingPathIncl_end f)
  rw [← h.comp_right_iff (mappingPathEnd f).hom, he]

/-- For a weak homotopy equivalence, the endpoint map in the mapping-path
factorization lifts against every realized simplicial monomorphism. -/
theorem mappingPathEnd_hasLiftingProperty {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : IsWeakHomotopyEquivalence f.hom) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty (toTop.map i) (mappingPathEnd f) := by
  let : (TopCat.toSSet.obj (mappingPathSpace f)).KanComplex := singularSet_kanComplex _
  let : (TopCat.toSSet.obj Y).KanComplex := singularSet_kanComplex Y
  let : Fibration (TopCat.toSSet.map (mappingPathEnd f)) := fibration_singular_mappingPathEnd f
  have h := (singular_map_weakEquivalence_iff (mappingPathEnd f)).2
    ((mappingPathEnd_weakHomotopyEquivalence_iff f).2 hf)
  exact (sSetTopAdj.hasLiftingProperty_iff i (mappingPathEnd f)).2
    (rlp_monomorphisms_of_simplicialGeometricWeakEquivalences _ h i (inferInstance : Mono i))

end
end HigherToposTheory
