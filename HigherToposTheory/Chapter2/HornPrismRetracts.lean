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
compatible pair into a `RetractArrow`. It also defines the vertex map
`leftHornFold` of the retraction for the left horns in Proposition 2.1.2.6.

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

/-- The map `Δⁿ × Δᵐ ⟶ Δᵏ` induced by an order-preserving map
`[n] × [m] → [k]` on vertices. The horn retractions take `k = n`. -/
@[expose] def retraction {n m k : ℕ} (φ : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1)) :
    (Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ Δ[k] where
  app d := ↾fun x =>
    stdSimplex.objMk (φ.comp (prodStdSimplex.objEquiv (n := d.unop.len) x))
  naturality := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    ext x j
    rfl

theorem retraction_app {n m k d : ℕ} (φ : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1))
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

/-- The vertex map of the retraction `Δⁿ⁺¹ × Δ¹ ⟶ Δⁿ⁺¹` for the left horn
`Λⁿ⁺¹ᵢ` in the proof of HTT Proposition 2.1.2.6: it sends `(i + 1, 0)` to `i`
and every other `(a, t)` to `a`. -/
@[expose] def leftHornFold {n : ℕ} (i : Fin (n + 1)) : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun a := if a.2 = 0 ∧ a.1 = i.succ then i.castSucc else a.1
  monotone' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact i.castSucc_le_succ.trans (by rw [← ha.2]; exact hab.1)
    · obtain ⟨hb₂, hb₁⟩ := hb
      have ha₂ : a.2 = 0 := le_antisymm (hb₂ ▸ hab.2) (Fin.zero_le _)
      have ha₁ : a.1 ≠ i.succ := fun h => ha ⟨ha₂, h⟩
      have hle : a.1 ≤ i.succ := hb₁ ▸ hab.1
      rw [Fin.le_def] at hle ⊢
      rw [Ne, Fin.ext_iff] at ha₁
      simp only [Fin.val_succ, Fin.val_castSucc] at hle ha₁ ⊢
      omega
    · exact hab.1

theorem leftHornFold_apply {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2) × Fin 2) :
    leftHornFold i a = if a.2 = 0 ∧ a.1 = i.succ then i.castSucc else a.1 := rfl

/-- The section `Δⁿ⁺¹ ≅ Δⁿ⁺¹ × {1} ⊆ Δⁿ⁺¹ × Δ¹` at the terminal endpoint is a
section of the retraction for `Λⁿ⁺¹ᵢ`. -/
theorem section_retraction_leftHornFold {n : ℕ} (i : Fin (n + 1)) :
    section_.{u} (OrderHom.const (Fin (n + 2)) (1 : Fin 2)) ≫
      retraction (leftHornFold i) = 𝟙 _ :=
  section_retraction fun a => by simp [leftHornFold_apply]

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
