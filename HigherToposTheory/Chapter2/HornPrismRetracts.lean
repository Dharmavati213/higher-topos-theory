module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!

# Horns as retracts of prisms

The proofs of HTT Propositions 2.1.2.6 and 2.3.2.1 exhibit a horn inclusion
`Λⁿᵢ ⊆ Δⁿ` as a retract of the pushout-product `(Λⁿᵢ × Δᵐ) ∪ (Δⁿ × T) ⊆ Δⁿ × Δᵐ`
with a subcomplex `T ⊆ Δᵐ`. Proposition 2.1.2.6 takes `T = {0} ⊆ Δ¹` and
Proposition 2.3.2.1 takes `T = Λ²₁ ⊆ Δ²`. In both cases the section and the
retraction come from order-preserving maps `[n] → [n] × [m]` and
`[n] × [m] → [n]`. This file builds them for an arbitrary `T` and turns a
compatible pair into a `RetractArrow`.

Both propositions also compare lifting against the prisms
`(∂Δᵏ × Y) ∪ (Δᵏ × T)` for all `k` with lifting against `f □ (T ⊆ Y)` for all
monomorphisms `f`. The Book proves the passage from the prisms to all
monomorphisms through the pullback-hom adjunction and Mathlib's boundary
criterion for trivial Kan fibrations, in place of a cell-by-cell induction.
That step is proved here for an arbitrary subcomplex `T ⊆ Y`.

-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.HornPrism

/-- The map `Δⁿ × Δᵐ ⟶ Δⁿ` induced by an order-preserving map
`[n] × [m] → [n]` on vertices. -/
@[expose] def retraction {n m : ℕ} (φ : Fin (n + 1) × Fin (m + 1) →o Fin (n + 1)) :
    (Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun x =>
    stdSimplex.objMk (φ.comp (prodStdSimplex.objEquiv (n := d.unop.len) x))
  naturality := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    ext x j
    rfl

theorem retraction_app {n m d : ℕ} (φ : Fin (n + 1) × Fin (m + 1) →o Fin (n + 1))
    (x : (Δ[n] ⊗ Δ[m] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    ((retraction φ).app _ x) j = φ (x.1 j, x.2 j) := rfl

/-- The map `Δⁿ ⟶ Δⁿ × Δᵐ` whose second coordinate is induced by an
order-preserving map `[n] → [m]`. -/
@[expose] def section_ {n m : ℕ} (g : Fin (n + 1) →o Fin (m + 1)) :
    (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[m] :=
  yonedaEquiv.symm (prodStdSimplex.objEquiv.symm (OrderHom.prod .id g))

theorem section_app {n m d : ℕ} (g : Fin (n + 1) →o Fin (m + 1))
    (x : (Δ[n] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    prodStdSimplex.objEquiv ((section_ g).app _ x) j = (x j, g (x j)) := rfl

/-- The first coordinate of `section_ g` is the identity. -/
@[reassoc (attr := simp)]
theorem section_fst {n m : ℕ} (g : Fin (n + 1) →o Fin (m + 1)) :
    section_.{u} g ≫ fst _ _ = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  exact congrArg Prod.fst (section_app g x j)

/-- `section_ g` is a section of `retraction φ` when `φ (a, g a) = a`. -/
@[reassoc]
theorem section_retraction {n m : ℕ} {φ : Fin (n + 1) × Fin (m + 1) →o Fin (n + 1)}
    {g : Fin (n + 1) →o Fin (m + 1)} (h : ∀ a, φ (a, g a) = a) :
    section_.{u} g ≫ retraction φ = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  exact h (x j)

/-- A map `X ⟶ X × Y` over `X` carries a subcomplex `A ⊆ X` into
`(A × Y) ∪ (X × T)`. -/
theorem range_le_unionProd {X Y : SSet.{u}} (A : X.Subcomplex) (T : Y.Subcomplex)
    {s : X ⟶ X ⊗ Y} (hs : s ≫ fst X Y = 𝟙 X) :
    Subcomplex.range (A.ι ≫ s) ≤ A.unionProd T := by
  rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
  refine (Subcomplex.mem_unionProd_iff A T _).2 (Or.inr ?_)
  have h : ((A.ι ≫ s).app (op ⦋d⦌) x).1 = x.val :=
    congrArg (fun f => f.app (op ⦋d⦌) x.val) hs
  rw [h]
  exact x.property

/-- The retraction carries `(Λⁿᵢ × Δᵐ) ∪ (Δⁿ × T)` into `Λⁿᵢ` if `φ (a, t)` is
always `a` or `i`, and if every simplex of `T` stays away, under `φ`, from some
vertex other than `i`. -/
theorem range_retraction_le {n m : ℕ} {i : Fin (n + 1)} (T : (Δ[m] : SSet.{u}).Subcomplex)
    {φ : Fin (n + 1) × Fin (m + 1) →o Fin (n + 1)} (hφ : ∀ a, φ a = a.1 ∨ φ a = i)
    (hT : ∀ ⦃d : ℕ⦄ (y : (Δ[m] : SSet.{u}) _⦋d⦌), y ∈ T.obj (op ⦋d⦌) →
      ∃ b ≠ i, ∀ a j, φ (a, y j) ≠ b) :
    Subcomplex.range (((horn n i).unionProd T).ι ≫ retraction φ) ≤ horn n i := by
  rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
  change (retraction φ).app _ x ∈ (horn n i).obj _
  rw [mem_horn_iff_notMem_range]
  rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with hx | hx
  · obtain ⟨b, hb, hφb⟩ := hT x.2 hx
    exact ⟨b, hb, fun ⟨j, hj⟩ => hφb (x.1 j) j hj⟩
  · obtain ⟨b, hb, hmiss⟩ := (mem_horn_iff_notMem_range x.1 _).1 hx
    refine ⟨b, hb, fun ⟨j, hj⟩ => ?_⟩
    rw [retraction_app] at hj
    rcases hφ (x.1 j, x.2 j) with h | h
    · exact hmiss ⟨j, h.symm.trans hj⟩
    · exact hb (hj.symm.trans h)

/-- A section `s` and a retraction `r` that carry the subcomplexes `A` and `B`
into each other exhibit the inclusion of `A` as a retract of the inclusion
of `B`. -/
noncomputable def retractArrowOfSection {X Y : SSet.{u}} {A : X.Subcomplex}
    {B : Y.Subcomplex} {s : X ⟶ Y} {r : Y ⟶ X} (hsr : s ≫ r = 𝟙 X)
    (hs : Subcomplex.range (A.ι ≫ s) ≤ B) (hr : Subcomplex.range (B.ι ≫ r) ≤ A) :
    RetractArrow A.ι B.ι where
  i := Arrow.homMk (B.lift (A.ι ≫ s) hs) s rfl
  r := Arrow.homMk (A.lift (B.ι ≫ r) hr) r rfl
  retract := by
    apply Arrow.hom_ext
    · apply (cancel_mono A.ι).1
      change (B.lift (A.ι ≫ s) hs ≫ A.lift (B.ι ≫ r) hr) ≫ A.ι = 𝟙 _ ≫ A.ι
      simp [Category.assoc, hsr]
    · exact hsr

/-- Lifting against the prisms `(∂Δᵏ × Y) ∪ (Δᵏ × T)` for all `k` gives
lifting against the pushout-product of every monomorphism with `T ⊆ Y`. -/
theorem pushoutProduct_hasLiftingProperty {Y : SSet.{u}} (T : Y.Subcomplex)
    {X Z : SSet.{u}} {p : X ⟶ Z}
    (hp : ∀ k : ℕ, HasLiftingProperty ((boundary k).unionProd T).ι p)
    {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    HasLiftingProperty (f □ T.ι).hom p := by
  rw [Arrow.PushoutProduct.hasLiftingProperty_mk_iff']
  have hq : (monomorphisms SSet.{u}).rlp ((op (Arrow.mk T.ι)) ⋔ Arrow.mk p).hom := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨k⟩
    rw [← Arrow.PushoutProduct.hasLiftingProperty_mk_iff']
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Subcomplex.unionProd.ιIso (boundary k) T) p).1 (hp k)
  exact hq f (monomorphisms.infer_property f)

end HigherToposTheory.HornPrism
