module

public import HigherToposTheory.Chapter1.RealizedLiftingTests

/-!
# Relative path lifting along realized monomorphisms

A relative path for `p : E ⟶ B` consists of two specified points of `E`
and a path in `B` between their images. If `p` lifts against every realized
simplicial monomorphism, then the comparison from paths in `E` to these
relative paths also lifts against every realized simplicial monomorphism.
This prescribes both ends of the lifted homotopy and the entire side.

This is the fixed-endpoint step toward Whitehead's theorem for CW complexes
in [HTT §1.1.3, printed p. 16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=34).
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial Topology unitInterval

universe u

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

/-- Two points in the source and a path between their images, with the
subspace topology from the product with the compact-open path space. -/
@[expose]
def relativePathTarget {X Y : TopCat.{u}} (p : X ⟶ Y) : TopCat.{u} :=
  TopCat.of {q : X × X × C(I, Y) // q.2.2 0 = p q.1 ∧ q.2.2 1 = p q.2.1}

/-- Record both endpoints of a path and its image under a map. -/
def relativePathMap {X Y : TopCat.{u}} (p : X ⟶ Y) :
    TopCat.of C(I, X) ⟶ relativePathTarget p :=
  TopCat.ofHom ⟨fun h ↦ ⟨(h 0, h 1, p.hom.comp h), rfl, rfl⟩,
    ((continuous_eval_const 0).prodMk
      ((continuous_eval_const 1).prodMk (ContinuousMap.continuous_postcomp p.hom))).subtype_mk _⟩

theorem relativePathMap_apply {X Y : TopCat.{u}} (p : X ⟶ Y) (h : C(I, X)) :
    relativePathMap p h = ⟨(h 0, h 1, p.hom.comp h), rfl, rfl⟩ := by
  rfl

private theorem relativePathMap_hasLift_subcomplex {X Y : TopCat.{u}} (p : X ⟶ Y)
    {B : SSet.{u}} (A : B.Subcomplex)
    [HasLiftingProperty (toTop.map (Subcomplex.unionProd (boundary 1) A).ι) p] :
    HasLiftingProperty (toTop.map A.ι) (relativePathMap p) := by
  constructor
  intro u v sq
  let h : C(I × |(A : SSet.{u})|, X) := u.hom.uncurry.comp (Homeomorph.prodComm I |(A : SSet.{u})|)
  let f₀ : C(|B|, X) := ⟨fun b ↦ (v b).val.1, v.hom.continuous.subtype_val.fst⟩
  let f₁ : C(|B|, X) := ⟨fun b ↦ (v b).val.2.1, v.hom.continuous.subtype_val.snd.fst⟩
  let paths : C(|B|, C(I, Y)) := ⟨fun b ↦ (v b).val.2.2, v.hom.continuous.subtype_val.snd.snd⟩
  let H : C(I × |B|, Y) := paths.uncurry.comp (Homeomorph.prodComm I |B|)
  have hs (a : |(A : SSet.{u})|) : relativePathMap p (u a) = v (toTop.map A.ι a) :=
    ConcreteCategory.congr_hom sq.w a
  have hf₀ (a : |(A : SSet.{u})|) : h (0, a) = f₀ (toTop.map A.ι a) := by
    exact congrArg (fun q : relativePathTarget p ↦ q.val.1) ((relativePathMap_apply p (u a)).symm.trans (hs a))
  have hf₁ (a : |(A : SSet.{u})|) : h (1, a) = f₁ (toTop.map A.ι a) := by
    exact congrArg (fun q : relativePathTarget p ↦ q.val.2.1)
      ((relativePathMap_apply p (u a)).symm.trans (hs a))
  have hSide (t : I) (a : |(A : SSet.{u})|) : H (t, toTop.map A.ι a) = p (h (t, a)) := by
    exact (congrArg (fun q : relativePathTarget p ↦ q.val.2.2 t)
      ((relativePathMap_apply p (u a)).symm.trans (hs a))).symm
  obtain ⟨G, hg₀, hg₁, hgSide, hg⟩ := liftRealizedPrism A p f₀ f₁ h H hf₀ hf₁
    (fun b ↦ (v b).property.1) (fun b ↦ (v b).property.2) hSide
  let l : |B| ⟶ TopCat.of C(I, X) := TopCat.ofHom (G.comp (Homeomorph.prodComm |B| I)).curry
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply TopCat.ext
    intro a
    apply ContinuousMap.ext
    intro t
    exact hgSide t a
  · apply TopCat.ext
    intro b
    change relativePathMap p (l b) = v b
    rw [relativePathMap_apply]
    apply Subtype.ext
    exact Prod.ext (hg₀ b) (Prod.ext (hg₁ b) (ContinuousMap.ext (fun t ↦ hg (t, b))))

/-- Lifting against all realized simplicial monomorphisms is inherited by
the relative path map. In a lift, the side, both ends, and the path in
the target all agree strictly with the supplied data. -/
theorem relativePathMap_hasLiftingProperty {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : ∀ ⦃A B : SSet.{u}⦄ (i : A ⟶ B) [Mono i], HasLiftingProperty (toTop.map i) p)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty (toTop.map i) (relativePathMap p) := by
  let R := Subcomplex.range i
  let e : Arrow.mk i ≅ Arrow.mk R.ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl _) (by simp [R])
  let e' := toTop.mapArrow.mapIso e
  let : HasLiftingProperty (toTop.map (Subcomplex.unionProd (boundary 1) R).ι) p :=
    hp (Subcomplex.unionProd (boundary 1) R).ι
  exact (HasLiftingProperty.iff_of_arrow_iso_left e' (relativePathMap p)).2
    (relativePathMap_hasLift_subcomplex p R)

end
end HigherToposTheory
