module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import HigherToposTheory.Chapter4.CategoryOfSimplicesComma

/-!
# The left fibration of opposite simplices

In step (3) of [HTT Variant 4.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273)
(April 2017, printed p. 255), the projection from the opposite category of simplices to the
opposite simplex category induces a left fibration of nerves. Over an opposite ordinal map,
the lift out of a simplex is given by restricting the simplex along the underlying map of
standard simplices.

We use the Book category of simplices and its existing comma projection. The base is the
Mathlib universe lift of the opposite simplex category, so both nerves are in the universe
of the original simplicial set. This gives the right-hand vertical map of the pullback diagram
in step (3).
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.CategoryOfSimplices

noncomputable section

variable {K : SSet.{u}}

/-- The opposite of the ordinary simplex projection, with its base lifted to the universe
of the simplicial set. -/
@[expose]
def oppositeProjection (K : SSet.{u}) :
    (CategoryOfSimplices K)ᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ :=
  (toComma K ⋙ CostructuredArrow.proj SSet.stdSimplex K).op ⋙ AsSmall.up

/-- The base object of a simplex is its opposite ordinal. -/
@[simp]
theorem oppositeProjection_obj (x : (CategoryOfSimplices K)ᵒᵖ) :
    (oppositeProjection K).obj x = ⟨op ⦋x.unop.dim⦌⟩ :=
  rfl

/-- Forgetting the universe lift and the opposite recovers the same ordinal arrow
as the ordinary comma projection. -/
theorem oppositeProjection_map_down_unop {x y : (CategoryOfSimplices K)ᵒᵖ} (f : x ⟶ y) :
    ((oppositeProjection K).map f).down.unop = ((toComma K).map f.unop).left :=
  rfl

/-- The ordinal underlying the projection of an opposite arrow induces the arrow's
actual map of standard simplices. -/
theorem stdSimplex_map_oppositeProjection {x y : (CategoryOfSimplices K)ᵒᵖ} (f : x ⟶ y) :
    SSet.stdSimplex.map ((oppositeProjection K).map f).down.unop = f.unop.hom.left :=
  stdSimplex_map_toComma_map_left f.unop

instance : (oppositeProjection K).Faithful where
  map_injective {x y} {f g} h := Quiver.Hom.unop_inj <| hom_ext <| by
    rw [← stdSimplex_map_oppositeProjection f, ← stdSimplex_map_oppositeProjection g, h]

/-- Restrict a simplex along an ordinal map by precomposing with the associated
map of standard simplices. -/
abbrev restrictSimplex (x : CategoryOfSimplices K) {n : ℕ} (θ : ⦋n⦌ ⟶ ⦋x.dim⦌) :
    CategoryOfSimplices K :=
  mk (SSet.stdSimplex.map θ ≫ x.simplex)

/-- The map from the restricted simplex to the original simplex. Its opposite points in
the direction of the lift in the opposite simplex projection. -/
abbrev restrictSimplexHom (x : CategoryOfSimplices K) {n : ℕ} (θ : ⦋n⦌ ⟶ ⦋x.dim⦌) :
    restrictSimplex x θ ⟶ x :=
  homMk (SSet.stdSimplex.map θ) rfl

/-- The actual opposite lift of a restriction projects to the prescribed opposite ordinal map. -/
@[simp]
theorem oppositeProjection_map_restrictSimplexHom (x : CategoryOfSimplices K) {n : ℕ}
    (θ : ⦋n⦌ ⟶ ⦋x.dim⦌) :
    (oppositeProjection K).map (restrictSimplexHom x θ).op =
      AsSmall.up.map θ.op := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  apply SSet.stdSimplex.{u}.map_injective
  exact stdSimplex_map_oppositeProjection (restrictSimplexHom x θ).op

/-- A lift from the given simplex over the given opposite ordinal map has the restricted
simplex as its target, and agrees with the canonical lift after transporting that target. -/
theorem eq_restrictSimplex_of_oppositeProjection_map (x : CategoryOfSimplices K) {n : ℕ}
    (θ : ⦋n⦌ ⟶ ⦋x.dim⦌) {σ : (Δ[n] : SSet.{u}) ⟶ K}
    (f : op x ⟶ op (mk σ)) (hf : (oppositeProjection K).map f = AsSmall.up.map θ.op) :
    ∃ h : op (mk σ) = op (restrictSimplex x θ),
      f ≫ eqToHom h = (restrictSimplexHom x θ).op := by
  have hleft : f.unop.hom.left = SSet.stdSimplex.map θ := by
    rw [← stdSimplex_map_oppositeProjection f, hf]
    rfl
  have hσ : σ = SSet.stdSimplex.map θ ≫ x.simplex := by
    rw [← hleft]
    exact (w f.unop).symm
  subst σ
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact (oppositeProjection K).map_injective
    (hf.trans (oppositeProjection_map_restrictSimplexHom x θ).symm)

/-- The opposite simplex projection is cofibered in groupoids. The source lift is the
restriction of a simplex, and the hom-set comparison uses composition of restrictions. -/
theorem cofiberedInGroupoids_oppositeProjection (K : SSet.{u}) :
    CofiberedInGroupoids (oppositeProjection K) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x⟩ ⟨⟨⟨n⟩⟩⟩ f
    let θ : ⦋n⦌ ⟶ ⦋x.dim⦌ := f.down.unop
    refine ⟨op (restrictSimplex x θ), (restrictSimplexHom x θ).op, rfl, ?_⟩
    exact (Category.comp_id _).trans (oppositeProjection_map_restrictSimplexHom x θ)
  · intro x y f z
    constructor
    · intro g h e
      exact (oppositeProjection K).map_injective (congrArg (fun s ↦ s.val.2) e)
    · rintro ⟨⟨g, h⟩, e⟩
      let θ : ⦋z.unop.dim⦌ ⟶ ⦋y.unop.dim⦌ := h.down.unop
      let φ : ⦋y.unop.dim⦌ ⟶ ⦋x.unop.dim⦌ := ((oppositeProjection K).map f).down.unop
      have he : θ ≫ φ = ((oppositeProjection K).map g).down.unop :=
        congrArg (fun t ↦ t.down.unop) e
      have hcomp : SSet.stdSimplex.map θ ≫ f.unop.hom.left = g.unop.hom.left := calc
        _ = SSet.stdSimplex.map θ ≫ SSet.stdSimplex.map φ :=
          congrArg (_ ≫ ·) (stdSimplex_map_oppositeProjection f).symm
        _ = SSet.stdSimplex.map (θ ≫ φ) := (Functor.map_comp _ θ φ).symm
        _ = _ := (congrArg (SSet.stdSimplex.{u}.map) he).trans
          (stdSimplex_map_oppositeProjection g)
      have hw : SSet.stdSimplex.map θ ≫ y.unop.simplex = z.unop.simplex := by
        rw [← w f.unop, ← Category.assoc, hcomp, w g.unop]
      let lift : y ⟶ z := (homMk _ hw).op
      have hlift : (oppositeProjection K).map lift = h := by
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        apply SSet.stdSimplex.{u}.map_injective
        exact stdSimplex_map_oppositeProjection lift
      refine ⟨lift, Subtype.ext (Prod.ext ?_ hlift)⟩
      apply (oppositeProjection K).map_injective
      change (oppositeProjection K).map (f ≫ lift) = (oppositeProjection K).map g
      rw [Functor.map_comp, hlift]
      exact e

/-- The nerve of the opposite projection of the category of simplices is a left fibration.
This is the right-hand vertical map in step (3) of HTT Variant 4.2.3.15. -/
theorem isLeftFibration_nerveMap_oppositeProjection (K : SSet.{u}) :
    IsLeftFibration (nerveMap (oppositeProjection K)) :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap _).mp
    (cofiberedInGroupoids_oppositeProjection K)

end

end HigherToposTheory.CategoryOfSimplices
