/-
`nonempty_invStruct_δ₁` follows the two-out-of-three argument of the private
`Edge.CompStruct.invStruct_twoOutOfThree`
(LeanFormalizations/Quasicategories/EquivalenceCoreInnerFibration.lean),
`functionSpaceIsoClass_eq_of_cylinder` and `curry_app_vertex` follow the curried-cylinder argument
of `functionSpaceIsoClass_eq_of_coherentCylinder`
(LeanFormalizations/Quasicategories/CategoricalEquivalenceCoproducts.lean), the evaluation and
inverse steps of `functionSpaceIsoClass_eq_of_cylinder` follow the private `restrict_uncurry`
(LeanFormalizations/Quasicategories/PointwiseIsomorphisms.lean) and
`edge_mem_equivalenceCore_iff_isIso_homMk`
(LeanFormalizations/Quasicategories/HomotopyPullbackConservativity.lean), and the inverse maps
on isomorphism classes in `categoricalEquivalences_of_retraction`, with its step
`isomorphismClasses_pre_eq_of_cylinder`, follow `categoricalEquivalences_iff_exists_inverse`
(LeanFormalizations/Quasicategories/CategoricalInverses.lean), all at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Minimal models of inner fibrations

HTT Proposition 2.3.3.8 (April 9, 2017, printed pp. 103–105,
[PDF pp. 121–123](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=121)).

## The relation `σ ∼ σ'`

For `p : X ⟶ S`, `IsHomotopicRelBoundary p σ σ'` says that `σ, σ' : Δⁿ ⟶ X` are homotopic
relative to `∂Δⁿ` over `S`, in the cylinder form `IsHomotopicRelOver` of Definition 2.3.3.1. For
an inner fibration it is an equivalence relation (`isHomotopicRelBoundary_equivalence`). The
source reads this off the ∞-category given by a fiber of `X^{Δⁿ} ⟶ X^{∂Δⁿ} ×_{S^{∂Δⁿ}} S^{Δⁿ}`;
here the pair is pulled back along its base simplex `Δⁿ ⟶ S`, where the total space is an
∞-category (Remark 2.3.3.3), and is reversed and composed there by first outer horn fillings
relative to `∂Δⁿ` (`InvertibleCylinder.exists_relHomotopy_of_common_source`).

## Representatives and `X′`

Two degenerate simplices with the same faces coincide (`eq_of_mem_degenerate_of_δ_eq`), so each
class contains at most one degenerate simplex. `minimalModelRep p σ` is the chosen member of the
class of `σ`: the degenerate one if there is one, and otherwise a choice. `minimalModel p` is the
simplicial subset `X′` of simplices all of whose images under simplicial operators are chosen
members. It satisfies the recursive description of the source (`range_le_minimalModel_iff`): a
simplex lies in `X′` exactly when it is chosen and its boundary lies in `X′`.

## The retraction

The homotopy `h : X × Δ¹ ⟶ X` from the identity to the retraction `r` (`minimalModelHomotopy`,
`minimalModelRetraction`) is extended over each simplex as in the source: a cylinder already built
over `∂Δⁿ` is extended over `Δⁿ`, its end is moved to the chosen representative relative to `∂Δⁿ`,
and the two are composed by filling `Λ²₁ × Δⁿ ∪ Δ² × ∂Δⁿ`, using the inner anodyne
pushout-products of Mathlib. This step is the right lifting property against `∂Δⁿ ⊆ Δⁿ` of the
evaluation at `0` on the simplicial subset of `Δ¹ ⟹ X` formed by the admissible cylinders. The
induction is not a transfinite sequence of subcomplexes but Mathlib's `rlp_monomorphisms`, which
proceeds cell by cell along the skeleta and extends the step to every monomorphism, in particular
to `X′ ⊆ X`.

## Main results

* (1) `isMinimalInnerFibration_minimalModel`: `p|X′` is a minimal inner fibration. The source
  lifts a horn into `X′` in `X` and moves the filler into `X′`; here `p|X′` is a retract of `p`
  through `r` (`innerFibration_minimalModel`), and minimality holds because simplices of `X′` are
  chosen representatives.
* (2) `minimalModelRetraction_comp`: `p ∘ r = p`.
* (3) `isHomotopicRelOver_minimalModelRetraction`: `r` is homotopic over `S` to the identity,
  relative to `X′`.
* (4) `categoricalEquivalences_minimalModel_pullback`: for every `T ⟶ S`, the inclusion
  `X′ ×_S T ⟶ X ×_S T` passes the shared test `SSet.categoricalEquivalences`. The base changes of
  `r` and `h` make `r` an inverse up to isomorphism in each function ∞-category, by the pointwise
  criterion for isomorphisms (`functionSpaceIsoClass_eq_of_cylinder`), so the reduction to
  `T = Δⁿ` by Proposition 3.2.2.8 is not needed. Maps in the shared test are categorical
  equivalences in the sense of Definition 1.1.5.14, which gives the printed form
  (`isCategoricalEquivalence_minimalModel_pullback` in
  `HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`).

`exists_minimalModel` packages parts (1) to (4) with a single witness `X′` and `r`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X S : SSet.{u}}

/-! ### Homotopies and maps of bases -/

section

variable {A B : SSet.{u}} {p : X ⟶ S} {i : A ⟶ B} {u : A ⟶ X} {v : B ⟶ S} {f f' : B ⟶ X}

/-- The initial end of a homotopy over `S` lies over `v`. -/
theorem IsHomotopicRelOver.over_src (h : IsHomotopicRelOver p i u v f f') : f ≫ p = v := by
  obtain ⟨F, h₀, -, hp, -, -⟩ := h
  rw [← h₀, Category.assoc, hp, ι₀_fst_assoc]

/-- The final end of a homotopy over `S` lies over `v`. -/
theorem IsHomotopicRelOver.over_tgt (h : IsHomotopicRelOver p i u v f f') : f' ≫ p = v := by
  obtain ⟨F, -, h₁, hp, -, -⟩ := h
  rw [← h₁, Category.assoc, hp, ι₁_fst_assoc]

/-- The initial end of a homotopy relative to `A` restricts to `u` along `i`. -/
theorem IsHomotopicRelOver.restrict_src (h : IsHomotopicRelOver p i u v f f') : i ≫ f = u := by
  obtain ⟨F, h₀, -, -, hi, -⟩ := h
  rw [← h₀, ← ι₀_comp_assoc, hi, ι₀_fst_assoc]

/-- The final end of a homotopy relative to `A` restricts to `u` along `i`. -/
theorem IsHomotopicRelOver.restrict_tgt (h : IsHomotopicRelOver p i u v f f') : i ≫ f' = u := by
  obtain ⟨F, -, h₁, -, hi, -⟩ := h
  rw [← h₁, ← ι₁_comp_assoc, hi, ι₁_fst_assoc]

/-- A commutative square from `p'` to `p` carries homotopies over the base of `p'` to homotopies
over the base of `p`. -/
theorem IsHomotopicRelOver.map {X' T : SSet.{u}} {p' : X' ⟶ T} {g' : X' ⟶ X} {g : T ⟶ S}
    (w : g' ≫ p = p' ≫ g) {u : A ⟶ X'} {v : B ⟶ T} {f f' : B ⟶ X'}
    (h : IsHomotopicRelOver p' i u v f f') :
    IsHomotopicRelOver p i (u ≫ g') (v ≫ g) (f ≫ g') (f' ≫ g') := by
  obtain ⟨F, h₀, h₁, hp, hi, hF⟩ := h
  exact ⟨F ≫ g', by rw [reassoc_of% h₀], by rw [reassoc_of% h₁],
    by rw [Category.assoc, w, reassoc_of% hp], by rw [reassoc_of% hi],
    fun b ↦ by rw [cylinderEdge_comp]; exact (hF b).map w⟩

end

/-! ### The relation `σ ∼ σ'` -/

/-- Two simplices `σ, σ' : Δⁿ ⟶ X` are homotopic relative to `∂Δⁿ` over `S`. This is the relation
`σ ∼ σ'` on `n`-simplices in the proof of HTT Proposition 2.3.3.8, and the relation that minimality
(Definition 2.3.3.1) asks to be discrete. -/
def IsHomotopicRelBoundary (p : X ⟶ S) {n : ℕ} (σ σ' : Δ[n] ⟶ X) : Prop :=
  IsHomotopicRelOver p (boundary n).ι ((boundary n).ι ≫ σ) (σ ≫ p) σ σ'

/-- Minimality says that the relation `σ ∼ σ'` is equality. -/
theorem isMinimalInnerFibration_iff (p : X ⟶ S) :
    IsMinimalInnerFibration p ↔ InnerFibration p ∧
      ∀ (n : ℕ) (σ σ' : Δ[n] ⟶ X), IsHomotopicRelBoundary p σ σ' → σ = σ' :=
  Iff.rfl

/-- The relation `σ ∼ σ'` is reflexive. -/
theorem IsHomotopicRelBoundary.refl (p : X ⟶ S) {n : ℕ} (σ : Δ[n] ⟶ X) :
    IsHomotopicRelBoundary p σ σ :=
  IsHomotopicRelOver.refl p _ σ

/-- Simplices related by `σ ∼ σ'` lie over the same simplex of the base. -/
theorem IsHomotopicRelBoundary.comp_eq {p : X ⟶ S} {n : ℕ} {σ σ' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') : σ' ≫ p = σ ≫ p :=
  IsHomotopicRelOver.over_tgt h

/-- Simplices related by `σ ∼ σ'` have the same boundary. -/
theorem IsHomotopicRelBoundary.boundary_comp_eq {p : X ⟶ S} {n : ℕ} {σ σ' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') : (boundary n).ι ≫ σ' = (boundary n).ι ≫ σ :=
  IsHomotopicRelOver.restrict_tgt h

private theorem isHomotopicRelBoundary_terminal_iff {C : SSet.{u}} {n : ℕ} (σ σ' : Δ[n] ⟶ C) :
    IsHomotopicRelBoundary (terminal.from C) σ σ' ↔ ∃ F : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ F = σ ∧
      ι₁ ≫ F = σ' ∧ ((boundary n).ι ▷ Δ[1]) ≫ F = fst _ _ ≫ (boundary n).ι ≫ σ ∧
        ∀ b, Nonempty (Edge.mk' (cylinderEdge F b)).InvStruct :=
  isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _

section Quasicategory

variable {C : SSet.{u}} [C.Quasicategory] {n : ℕ}

private theorem IsHomotopicRelBoundary.symm_of_quasicategory {σ σ' : Δ[n] ⟶ C}
    (h : IsHomotopicRelBoundary (terminal.from C) σ σ') :
    IsHomotopicRelBoundary (terminal.from C) σ' σ := by
  rw [isHomotopicRelBoundary_terminal_iff] at h ⊢
  obtain ⟨F, h₀, h₁, hi, hF⟩ := h
  obtain ⟨G, hG₀, hG₁, hG, hGinv⟩ := InvertibleCylinder.exists_relHomotopy_of_common_source n F
    (fst _ _ ≫ σ) (by rw [h₀, ι₀_fst_assoc])
    (by rw [hi, CartesianMonoidalCategory.whiskerRight_fst_assoc])
    hF (nonempty_invStruct_cylinderEdge_fst σ)
  exact ⟨G, by rw [hG₀, h₁], by rw [hG₁, ι₁_fst_assoc], by rw [hG, h₁], hGinv⟩

private theorem IsHomotopicRelBoundary.trans_of_quasicategory {σ σ' σ'' : Δ[n] ⟶ C}
    (h : IsHomotopicRelBoundary (terminal.from C) σ σ')
    (h' : IsHomotopicRelBoundary (terminal.from C) σ' σ'') :
    IsHomotopicRelBoundary (terminal.from C) σ σ'' := by
  have h := h.symm_of_quasicategory
  rw [isHomotopicRelBoundary_terminal_iff] at h h' ⊢
  obtain ⟨F, h₀, h₁, hi, hF⟩ := h
  obtain ⟨F', h₀', h₁', hi', hF'⟩ := h'
  obtain ⟨G, hG₀, hG₁, hG, hGinv⟩ := InvertibleCylinder.exists_relHomotopy_of_common_source n F F'
    (by rw [h₀, h₀']) (by rw [hi, hi']) hF hF'
  exact ⟨G, by rw [hG₀, h₁], by rw [hG₁, h₁'], by rw [hG, h₁], hGinv⟩

end Quasicategory

section Pullback

variable {p : X ⟶ S} {n : ℕ}

/-- A related pair over `S` lifts to the pullback of `p` along their common base simplex. -/
private theorem IsHomotopicRelBoundary.toPullback (v : Δ[n] ⟶ S) {σ σ' : Δ[n] ⟶ X}
    (hσ : σ ≫ p = v) (h : IsHomotopicRelBoundary p σ σ') :
    IsHomotopicRelBoundary (terminal.from (pullback p v))
      (pullback.lift σ (𝟙 _) (by rw [hσ, Category.id_comp]))
      (pullback.lift σ' (𝟙 _) (by rw [h.comp_eq, hσ, Category.id_comp])) := by
  subst hσ
  rw [isHomotopicRelBoundary_terminal_iff]
  obtain ⟨F, h₀, h₁, hp, hi, hF⟩ := h
  refine ⟨pullback.lift F (fst _ _) hp, ?_, ?_, ?_, fun b ↦ ?_⟩
  · apply pullback.hom_ext <;> simp [h₀]
  · apply pullback.hom_ext <;> simp [h₁]
  · apply pullback.hom_ext
    · simp [hi]
    · simp
  · refine (IsFiberEquivalence.of_isPullback (IsPullback.of_hasPullback p _) (t := b) ?_
      ?_).nonempty_invStruct
    · rw [SSet.yonedaEquiv_symm_comp, ← cylinderEdge_comp, pullback.lift_snd, cylinderEdge,
        CartesianMonoidalCategory.lift_fst, Equiv.symm_apply_apply]
    · rw [← cylinderEdge_comp, pullback.lift_fst]
      exact hF b

/-- A related pair in the pullback of `p` along a simplex of the base maps to a related pair
over `S`. -/
private theorem IsHomotopicRelBoundary.ofPullback (v : Δ[n] ⟶ S) {τ τ' : Δ[n] ⟶ pullback p v}
    (h : IsHomotopicRelBoundary (terminal.from (pullback p v)) τ τ') :
    IsHomotopicRelBoundary p (τ ≫ pullback.fst p v) (τ' ≫ pullback.fst p v) := by
  have h' := ((isHomotopicRelOver_stdSimplex_iff (pullback.snd p v) _ _ _ _).2 h).map
    pullback.condition
  rw [IsHomotopicRelBoundary, Category.assoc, pullback.condition, ← Category.assoc]
  simpa only [Category.assoc] using h'

end Pullback

section Equivalence

variable {p : X ⟶ S} [InnerFibration p] {n : ℕ}

private theorem quasicategory_pullback (p : X ⟶ S) [InnerFibration p] (v : Δ[n] ⟶ S) :
    (pullback p v).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd p v)

/-- The relation `σ ∼ σ'` is symmetric for an inner fibration: over the base simplex `Δⁿ` it
becomes a relation in an ∞-category, where it reverses by filling a first outer horn relative to
`∂Δⁿ`. -/
theorem IsHomotopicRelBoundary.symm {σ σ' : Δ[n] ⟶ X} (h : IsHomotopicRelBoundary p σ σ') :
    IsHomotopicRelBoundary p σ' σ := by
  have := quasicategory_pullback p (σ ≫ p)
  simpa using IsHomotopicRelBoundary.ofPullback _
    (h.toPullback _ rfl).symm_of_quasicategory

/-- The relation `σ ∼ σ'` is transitive for an inner fibration. -/
theorem IsHomotopicRelBoundary.trans {σ σ' σ'' : Δ[n] ⟶ X} (h : IsHomotopicRelBoundary p σ σ')
    (h' : IsHomotopicRelBoundary p σ' σ'') : IsHomotopicRelBoundary p σ σ'' := by
  have := quasicategory_pullback p (σ ≫ p)
  have h'' := h'.toPullback (σ ≫ p) h.comp_eq
  simpa using IsHomotopicRelBoundary.ofPullback _
    ((h.toPullback _ rfl).trans_of_quasicategory h'')

variable (p n) in
/-- For an inner fibration, `σ ∼ σ'` is an equivalence relation on the `n`-simplices of `X`
(HTT Proposition 2.3.3.8, first step of the proof). -/
theorem isHomotopicRelBoundary_equivalence :
    Equivalence (fun σ σ' : Δ[n] ⟶ X ↦ IsHomotopicRelBoundary p σ σ') :=
  ⟨IsHomotopicRelBoundary.refl p, IsHomotopicRelBoundary.symm, IsHomotopicRelBoundary.trans⟩

end Equivalence

/-! ### Degenerate simplices -/

private theorem σ_mem_range_σ_of_lt {k : ℕ} {i j : Fin (k + 1)} (hij : i < j) (a b : X _⦋k⦌)
    (h : ∀ l, X.δ l (X.σ i a) = X.δ l (X.σ j b)) : X.σ j b ∈ Set.range (X.σ i) := by
  cases k with
  | zero => exact absurd hij (by rw [Fin.lt_def]; omega)
  | succ k =>
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
    have hle : i ≤ j := Fin.castSucc_lt_succ_iff.1 hij
    have hb : b = X.δ (Fin.castSucc j.succ) (X.σ (Fin.castSucc i) a) := by
      rw [h, δ_comp_σ_self_apply]
    rcases hle.lt_or_eq with hlt | rfl
    · have hb' : b = X.σ i (X.δ (Fin.castSucc j) a) := by
        rw [hb, ← Fin.succ_castSucc, δ_comp_σ_of_gt_apply (Fin.castSucc_lt_castSucc_iff.2 hlt)]
      exact ⟨X.σ j (X.δ j.castSucc a), by rw [σ_comp_σ_apply hle, hb']⟩
    · have hba : b = a := by rw [hb, ← Fin.succ_castSucc, δ_comp_σ_succ_apply]
      have ha : a = X.σ i (X.δ (Fin.castSucc i) a) := by
        conv_lhs => rw [← δ_comp_σ_self_apply (Fin.castSucc i) a]
        rw [h, δ_comp_σ_of_le_apply le_rfl, hba]
      exact ⟨X.σ i (X.δ i.castSucc a), by rw [σ_comp_σ_apply le_rfl, ← ha, hba]⟩

/-- Two degenerate simplices with the same faces are equal. -/
theorem eq_of_mem_degenerate_of_δ_eq {k : ℕ} {x y : X _⦋k + 1⦌}
    (hx : x ∈ X.degenerate (k + 1)) (hy : y ∈ X.degenerate (k + 1))
    (h : ∀ i, X.δ i x = X.δ i y) : x = y := by
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx hy
  obtain ⟨i, a, rfl⟩ := hx
  obtain ⟨j, b, rfl⟩ := hy
  have key {i j : Fin (k + 1)} {a b : X _⦋k⦌} (h : ∀ l, X.δ l (X.σ i a) = X.δ l (X.σ j b))
      (hr : X.σ j b ∈ Set.range (X.σ i)) : X.σ i a = X.σ j b := by
    obtain ⟨c, hc⟩ := hr
    have hac : a = c := by
      have := h i.castSucc
      rwa [← hc, δ_comp_σ_self_apply, δ_comp_σ_self_apply] at this
    rw [← hc, hac]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key h (σ_mem_range_σ_of_lt hij a b h)
  · exact key h ⟨b, rfl⟩
  · exact (key (fun l ↦ (h l).symm) (σ_mem_range_σ_of_lt hij b a fun l ↦ (h l).symm)).symm

/-- Two degenerate `n`-simplices related by `σ ∼ σ'` are equal, since they have the same
boundary. -/
theorem IsHomotopicRelBoundary.eq_of_mem_degenerate {p : X ⟶ S} {n : ℕ} {σ σ' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') (hσ : yonedaEquiv σ ∈ X.degenerate n)
    (hσ' : yonedaEquiv σ' ∈ X.degenerate n) : σ = σ' := by
  cases n with
  | zero => simp at hσ
  | succ k =>
    refine yonedaEquiv.injective (eq_of_mem_degenerate_of_δ_eq hσ hσ' fun i ↦ ?_)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι,
      Category.assoc, Category.assoc, h.boundary_comp_eq]

/-! ### Representatives and the simplicial subset `X′` -/

section Representatives

variable (p : X ⟶ S) [InnerFibration p]

/-- The setoid of `n`-simplices `Δⁿ ⟶ X` under the relation `σ ∼ σ'`. -/
def isHomotopicRelBoundarySetoid (n : ℕ) : Setoid (Δ[n] ⟶ X) :=
  ⟨fun σ σ' ↦ IsHomotopicRelBoundary p σ σ', isHomotopicRelBoundary_equivalence p n⟩

open Classical in
/-- The chosen member of a class of `σ ∼ σ'`: its degenerate member if it has one (there is at
most one, `IsHomotopicRelBoundary.eq_of_mem_degenerate`), and an arbitrary member otherwise. -/
def minimalModelRepOfClass {n : ℕ} (c : Quotient (isHomotopicRelBoundarySetoid p n)) :
    Δ[n] ⟶ X :=
  if h : ∃ τ, Quotient.mk _ τ = c ∧ yonedaEquiv τ ∈ X.degenerate n then h.choose else c.out

/-- The chosen representative of the class of `σ`. The sets `Y(n)` of the proof of HTT
Proposition 2.3.3.8 are the fixed points of this map. -/
def minimalModelRep {n : ℕ} (σ : Δ[n] ⟶ X) : Δ[n] ⟶ X :=
  minimalModelRepOfClass p (Quotient.mk _ σ)

variable {p}

private theorem mk_minimalModelRep {n : ℕ} (σ : Δ[n] ⟶ X) :
    Quotient.mk (isHomotopicRelBoundarySetoid p n) (minimalModelRep p σ) = Quotient.mk _ σ := by
  rw [minimalModelRep, minimalModelRepOfClass]
  split_ifs with h
  · exact h.choose_spec.1
  · exact Quotient.out_eq _

/-- Every simplex is related to its representative. -/
theorem isHomotopicRelBoundary_minimalModelRep {n : ℕ} (σ : Δ[n] ⟶ X) :
    IsHomotopicRelBoundary p σ (minimalModelRep p σ) :=
  Quotient.exact (mk_minimalModelRep σ).symm

/-- Related simplices have the same representative. -/
theorem minimalModelRep_eq_of_isHomotopicRelBoundary {n : ℕ} {σ σ' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') : minimalModelRep p σ = minimalModelRep p σ' := by
  rw [minimalModelRep, minimalModelRep, Quotient.sound h]

/-- A degenerate simplex is its own representative. -/
theorem minimalModelRep_eq_self_of_mem_degenerate {n : ℕ} {σ : Δ[n] ⟶ X}
    (hσ : yonedaEquiv σ ∈ X.degenerate n) : minimalModelRep p σ = σ := by
  have h : ∃ τ, Quotient.mk (isHomotopicRelBoundarySetoid p n) τ = Quotient.mk _ σ ∧
      yonedaEquiv τ ∈ X.degenerate n := ⟨σ, rfl, hσ⟩
  rw [minimalModelRep, minimalModelRepOfClass]
  split_ifs
  exact (Quotient.exact h.choose_spec.1).eq_of_mem_degenerate h.choose_spec.2 hσ

/-- Representatives are their own representatives. -/
theorem minimalModelRep_minimalModelRep {n : ℕ} (σ : Δ[n] ⟶ X) :
    minimalModelRep p (minimalModelRep p σ) = minimalModelRep p σ :=
  (minimalModelRep_eq_of_isHomotopicRelBoundary (isHomotopicRelBoundary_minimalModelRep σ)).symm

variable (p)

/-- A simplex `x` of `X` is a chosen representative, `x ∈ Y(n)`. -/
def IsMinimalModelRep {k : ℕ} (x : X _⦋k⦌) : Prop :=
  minimalModelRep p (yonedaEquiv.symm x) = yonedaEquiv.symm x

/-- The simplicial subset `X′ ⊆ X` of HTT Proposition 2.3.3.8: the simplices all of whose
images under simplicial operators are chosen representatives. It agrees with the recursive
description of the source (`range_le_minimalModel_iff`). -/
def minimalModel : X.Subcomplex where
  obj U := {x | ∀ (k : ℕ) (f : ⦋k⦌ ⟶ U.unop), IsMinimalModelRep p (X.map f.op x)}
  map {U V} g x hx k f := by
    have := hx k (f ≫ g.unop)
    simpa [Functor.map_comp_apply] using this

variable {p}

private theorem isMinimalModelRep_of_mem {k : ℕ} {x : X _⦋k⦌}
    (hx : x ∈ (minimalModel p).obj (op ⦋k⦌)) : IsMinimalModelRep p x := by
  simpa using hx k (𝟙 _)

private theorem isMinimalModelRep_of_mem_degenerate {k : ℕ} {x : X _⦋k⦌}
    (hx : x ∈ X.degenerate k) : IsMinimalModelRep p x :=
  minimalModelRep_eq_self_of_mem_degenerate (by simpa using hx)

private theorem mem_minimalModel_of_not_surjective {n : ℕ} (x : X _⦋n⦌)
    (hx : IsMinimalModelRep p x)
    (hfaces : ∀ (k : ℕ) (f : ⦋k⦌ ⟶ ⦋n⦌), ¬ Function.Surjective f.toOrderHom →
      X.map f.op x ∈ (minimalModel p).obj _) :
    x ∈ (minimalModel p).obj (op ⦋n⦌) := by
  intro k f
  by_cases hs : Function.Surjective f.toOrderHom
  · by_cases hi : Function.Injective f.toOrderHom
    · have : Mono f := SimplexCategory.mono_iff_injective.2 hi
      have : Epi f := SimplexCategory.epi_iff_surjective.2 hs
      have hkn : k = n := le_antisymm (SimplexCategory.len_le_of_mono f)
        (SimplexCategory.len_le_of_epi f)
      subst hkn
      rw [SimplexCategory.eq_id_of_mono f]
      simpa using hx
    · cases k with
      | zero =>
        have : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        exact absurd (fun a b _ ↦ Subsingleton.elim a b) hi
      | succ k =>
        obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f hi
        apply isMinimalModelRep_of_mem_degenerate
        rw [op_comp, Functor.map_comp_apply]
        exact σ_mem_degenerate _ _ _
  · exact isMinimalModelRep_of_mem (hfaces k f hs)

private theorem range_le_iff_mem {n : ℕ} (σ : Δ[n] ⟶ X) (A : X.Subcomplex) :
    Subcomplex.range σ ≤ A ↔ yonedaEquiv σ ∈ A.obj (op ⦋n⦌) := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]

/-- The recursive description of `X′` in the proof of HTT Proposition 2.3.3.8: an `n`-simplex
lies in `X′` if and only if it is a chosen representative and its boundary lies in `X′`. -/
theorem range_le_minimalModel_iff {n : ℕ} (σ : Δ[n] ⟶ X) :
    Subcomplex.range σ ≤ minimalModel p ↔
      minimalModelRep p σ = σ ∧ Subcomplex.range ((boundary n).ι ≫ σ) ≤ minimalModel p := by
  constructor
  · intro h
    refine ⟨?_, (Subfunctor.range_comp_le _ _).trans h⟩
    have := isMinimalModelRep_of_mem ((range_le_iff_mem σ _).1 h)
    simpa [IsMinimalModelRep] using this
  · rintro ⟨hrep, hbd⟩
    rw [range_le_iff_mem]
    refine mem_minimalModel_of_not_surjective _ (by simpa [IsMinimalModelRep] using hrep)
      fun k f hf ↦ ?_
    cases n with
    | zero =>
      have : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact absurd (fun a ↦ ⟨0, Subsingleton.elim _ _⟩) hf
    | succ n =>
      obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hf
      have hi : X.δ i (yonedaEquiv σ) ∈ (minimalModel p).obj (op ⦋n⦌) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ← range_le_iff_mem]
        exact (Subfunctor.range_comp_le _ _).trans hbd
      rw [op_comp, Functor.map_comp_apply]
      exact (minimalModel p).map g.op hi

/-- A simplex of `X′` is its own representative. -/
theorem minimalModelRep_eq_self_of_range_le {n : ℕ} {σ : Δ[n] ⟶ X}
    (h : Subcomplex.range σ ≤ minimalModel p) : minimalModelRep p σ = σ :=
  ((range_le_minimalModel_iff σ).1 h).1

/-- The representative of a simplex whose boundary lies in `X′` lies in `X′`. -/
theorem range_minimalModelRep_le {n : ℕ} {σ : Δ[n] ⟶ X}
    (h : Subcomplex.range ((boundary n).ι ≫ σ) ≤ minimalModel p) :
    Subcomplex.range (minimalModelRep p σ) ≤ minimalModel p := by
  rw [range_le_minimalModel_iff, minimalModelRep_minimalModelRep,
    (isHomotopicRelBoundary_minimalModelRep σ).boundary_comp_eq]
  exact ⟨rfl, h⟩

/-- Two simplices of `X′` related by `σ ∼ σ'` in `X` are equal. -/
theorem IsHomotopicRelBoundary.eq_of_range_le_minimalModel {n : ℕ} {σ σ' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') (hσ : Subcomplex.range σ ≤ minimalModel p)
    (hσ' : Subcomplex.range σ' ≤ minimalModel p) : σ = σ' := by
  rw [← minimalModelRep_eq_self_of_range_le hσ, ← minimalModelRep_eq_self_of_range_le hσ',
    minimalModelRep_eq_of_isHomotopicRelBoundary h]

end Representatives

/-! ### Composing cylinders relative to the boundary -/

section Composition

private theorem ι₀_whiskerLeft_δ₁ (B : SSet.{u}) :
    ι₀ ≫ (B ◁ stdSimplex.δ (1 : Fin 3)) = ι₀ ≫ (B ◁ stdSimplex.δ (2 : Fin 3)) := by
  ext : 1
  · simp
  · simp only [ι₀, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    rfl

private theorem whiskerLeft_δ_zero_eq (B : SSet.{u}) :
    B ◁ stdSimplex.δ (0 : Fin 2) = fst B Δ[0] ≫ ι₁ := by
  ext : 1
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]

open Truncated.HomotopyCategory₂ in
/-- Two out of three for invertible edges of a triangle: the composite of invertible edges is
invertible. -/
private theorem nonempty_invStruct_δ₁ {C : SSet.{u}} [C.Quasicategory] (s : C _⦋2⦌)
    (h₂ : Nonempty (Edge.mk' (C.δ 2 s)).InvStruct)
    (h₀ : Nonempty (Edge.mk' (C.δ 0 s)).InvStruct) :
    Nonempty (Edge.mk' (C.δ 1 s)).InvStruct := by
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  have a : Nonempty e₀₁.InvStruct := h₂.map (·.ofEq h.d₂)
  have b : Nonempty e₁₂.InvStruct := h₀.map (·.ofEq h.d₀)
  rw [edge_invStruct_iff_isIso₂] at a b
  have : IsIso (homMk e₀₂.toTruncated) := by
    rw [← h.toTruncated.homotopyCategory₂_fac]
    infer_instance
  obtain ⟨I⟩ := (edge_invStruct_iff_isIso₂ e₀₂).2 this
  exact ⟨I.ofEq h.d₁.symm⟩

private theorem nonempty_invStruct_cylinderEdge_δ₁ {B C : SSet.{u}} [C.Quasicategory]
    (T : B ⊗ Δ[2] ⟶ C) (b : B _⦋0⦌)
    (h₂ : Nonempty (Edge.mk' (cylinderEdge ((B ◁ stdSimplex.δ 2) ≫ T) b)).InvStruct)
    (h₀ : Nonempty (Edge.mk' (cylinderEdge ((B ◁ stdSimplex.δ 0) ≫ T) b)).InvStruct) :
    Nonempty (Edge.mk' (cylinderEdge ((B ◁ stdSimplex.δ 1) ≫ T) b)).InvStruct := by
  rw [← δ_cylinderTriangle] at h₂ h₀ ⊢
  exact nonempty_invStruct_δ₁ _ h₂ h₀

/-- Two cylinders where the first ends at the start of the second glue to a map out of
`B ⊗ Λ²₁`. -/
private def innerHornGlue {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C) (h : ι₁ ≫ H₁ = ι₀ ≫ H₂) :
    B ⊗ (Λ[2, 1] : SSet.{u}) ⟶ C :=
  (horn₂₁.isPushout.map (tensorLeft B)).desc H₁ H₂ (by
    change (B ◁ stdSimplex.δ (0 : Fin 2)) ≫ H₁ = (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ H₂
    rw [whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, h])

private theorem whiskerLeft_ι₀₁_innerHornGlue {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C)
    (h : ι₁ ≫ H₁ = ι₀ ≫ H₂) : (B ◁ horn₂₁.ι₀₁) ≫ innerHornGlue H₁ H₂ h = H₁ :=
  (horn₂₁.isPushout.map (tensorLeft B)).inl_desc _ _ _

private theorem whiskerLeft_ι₁₂_innerHornGlue {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C)
    (h : ι₁ ≫ H₁ = ι₀ ≫ H₂) : (B ◁ horn₂₁.ι₁₂) ≫ innerHornGlue H₁ H₂ h = H₂ :=
  (horn₂₁.isPushout.map (tensorLeft B)).inr_desc _ _ _

/-- The inner horn `Λ²₁ × Δⁿ ∪ Δ² × ∂Δⁿ` fills in an ∞-category, by the inner anodyne
pushout-product of Mathlib: two composable cylinders over `Δⁿ` compose relative to a family of
triangles already given over `∂Δⁿ`. -/
private theorem exists_innerHorn_triangle {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C) (h : ι₁ ≫ H₁ = ι₀ ≫ H₂)
    (K : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ C)
    (hK₂ : (_ ◁ stdSimplex.δ 2) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₁)
    (hK₀ : (_ ◁ stdSimplex.δ 0) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₂) :
    ∃ T : Δ[n] ⊗ Δ[2] ⟶ C, (Δ[n] ◁ stdSimplex.δ 2) ≫ T = H₁ ∧
      (Δ[n] ◁ stdSimplex.δ 0) ≫ T = H₂ ∧ ((boundary n).ι ▷ Δ[2]) ≫ T = K := by
  let U := (boundary.{u} n).unionProd (horn.{u} 2 1)
  have hδ₂ : stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι := by simp
  have hδ₀ : stdSimplex.δ (0 : Fin 3) = horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι := by simp
  have w : ((boundary n).ι ▷ (Λ[2, 1] : SSet.{u})) ≫ innerHornGlue H₁ H₂ h =
      ((∂Δ[n] : SSet.{u}) ◁ (horn 2 1).ι) ≫ K := by
    apply (horn₂₁.isPushout.map (tensorLeft (∂Δ[n] : SSet.{u}))).hom_ext
    · change (_ ◁ horn₂₁.ι₀₁) ≫ _ = (_ ◁ horn₂₁.ι₀₁) ≫ _
      rw [whisker_exchange_assoc, whiskerLeft_ι₀₁_innerHornGlue,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hδ₂, hK₂]
    · change (_ ◁ horn₂₁.ι₁₂) ≫ _ = (_ ◁ horn₂₁.ι₁₂) ≫ _
      rw [whisker_exchange_assoc, whiskerLeft_ι₁₂_innerHornGlue,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hδ₀, hK₀]
  let φ : (U : SSet.{u}) ⟶ C :=
    (Subcomplex.unionProd.isPushout _ _).desc (innerHornGlue H₁ H₂ h) K w
  have hφ₁ : Subcomplex.unionProd.ι₁ _ _ ≫ φ = innerHornGlue H₁ H₂ h :=
    (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
  have hφ₂ : Subcomplex.unionProd.ι₂ _ _ ≫ φ = K :=
    (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
  have hU : innerAnodyneExtensions U.ι := innerAnodyneExtensions_unionProd_ι _ _
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide))
  have := hU _ (mem_innerFibrations (terminal.from C))
  have sq : CommSq φ U.ι (terminal.from C) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have key (j : Δ[1] ⟶ (Λ[2, 1] : SSet.{u})) :
      (Δ[n] ◁ (j ≫ (horn 2 1).ι)) ≫ sq.lift = (Δ[n] ◁ j) ≫ innerHornGlue H₁ H₂ h := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Subcomplex.unionProd.ι₁_ι,
      Category.assoc, sq.fac_left, hφ₁]
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · rw [hδ₂, key, whiskerLeft_ι₀₁_innerHornGlue]
  · rw [hδ₀, key, whiskerLeft_ι₁₂_innerHornGlue]
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, hφ₂]

/-- Over a standard simplex, a cylinder whose vertex edges are invertible lies over the image of
its initial end. -/
private theorem comp_eq_of_stdSimplex {B C : SSet.{u}} {n : ℕ} (q : C ⟶ Δ[n])
    (F : B ⊗ Δ[1] ⟶ C) (hF : ∀ b, Nonempty (Edge.mk' (cylinderEdge F b)).InvStruct) :
    F ≫ q = fst _ _ ≫ ι₀ ≫ F ≫ q := by
  refine stdSimplex_hom_ext fun ⟨b, t⟩ ↦ ?_
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have hvert (j : Fin 2) : ((b, stdSimplex.obj₀Equiv.symm j) : (B ⊗ Δ[1]) _⦋0⦌) =
      (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j))).app _ b :=
    Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)
  rw [hvert]
  change q.app _ ((lift (𝟙 B) (SSet.const _) ≫ F).app _ b) = q.app _ ((ι₀ ≫ F).app _ b)
  fin_cases j
  · rfl
  · have := ((isFiberEquivalence_iff_of_stdSimplex q _).2 (hF b)).app_δ_one_eq
    rw [cylinderEdge_src, cylinderEdge_tgt] at this
    exact this.symm

end Composition

/-! ### Admissible cylinders -/

section Admissible

variable (p : X ⟶ S) [InnerFibration p]

/-- A cylinder `F : B ⊗ Δ¹ ⟶ X` is admissible for the construction of the retraction: it lies
over `S` along its initial end, its vertex edges are equivalences in the fibers of `p`, and its
final end lands in `X′`. -/
private structure IsAdmissible {B : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) : Prop where
  over : F ≫ p = fst _ _ ≫ ι₀ ≫ F ≫ p
  edge (b : B _⦋0⦌) : IsFiberEquivalence p (cylinderEdge F b)
  tgt : Subcomplex.range (ι₁ ≫ F) ≤ minimalModel p

variable {p}

private theorem IsAdmissible.restrict {B B' : SSet.{u}} {F : B ⊗ Δ[1] ⟶ X}
    (hF : IsAdmissible p F) (g : B' ⟶ B) : IsAdmissible p ((g ▷ Δ[1]) ≫ F) where
  over := by
    simp only [Category.assoc]
    conv_lhs => rw [hF.over]
    simp
  edge b := by rw [cylinderEdge_whiskerRight]; exact hF.edge _
  tgt := by rw [ι₁_comp_assoc]; exact (Subfunctor.range_comp_le _ _).trans hF.tgt

private theorem isAdmissible_fst (A : X.Subcomplex) (hA : A ≤ minimalModel p) :
    IsAdmissible p (fst (A : SSet.{u}) Δ[1] ≫ A.ι) where
  over := by simp
  edge b := by rw [cylinderEdge_fst]; exact isFiberEquivalence_σ p _
  tgt := by
    rw [ι₁_fst_assoc]
    rintro _ _ ⟨x, rfl⟩
    exact hA _ x.2

/-- The inductive step of the construction of the homotopy `h` in the proof of HTT
Proposition 2.3.3.8: an admissible cylinder over `∂Δⁿ` starting at the boundary of `b` extends to
an admissible cylinder over `Δⁿ` starting at `b`. Over the base simplex `b ≫ p` the total space is
an ∞-category. The source extends the cylinder (Proposition 2.4.1.8), moves its final end to the
chosen representative by a homotopy relative to `∂Δⁿ`, and composes the two by filling
`Λ²₁ × Δⁿ ∪ Δ² × ∂Δⁿ`. -/
private theorem exists_admissible_extension {n : ℕ} (b : Δ[n] ⟶ X)
    (L : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hL : IsAdmissible p L)
    (hL₀ : ι₀ ≫ L = (boundary n).ι ≫ b) :
    ∃ G : Δ[n] ⊗ Δ[1] ⟶ X, IsAdmissible p G ∧ ι₀ ≫ G = b ∧
      ((boundary n).ι ▷ Δ[1]) ≫ G = L := by
  let v := b ≫ p
  have : (pullback p v).Quasicategory := quasicategory_pullback p v
  let q := pullback.snd p v
  let π := pullback.fst p v
  let b' : Δ[n] ⟶ pullback p v := pullback.lift b (𝟙 _) (by simp [v])
  have hb'q : b' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hb'π : b' ≫ π = b := pullback.lift_fst _ _ _
  have hLp : L ≫ p = fst _ _ ≫ (boundary n).ι ≫ v := by
    rw [hL.over, reassoc_of% hL₀]
  let L' : _ ⟶ pullback p v := pullback.lift L (fst _ _ ≫ (boundary n).ι) hLp
  have hL'π : L' ≫ π = L := pullback.lift_fst _ _ _
  have hL'₀ : ι₀ ≫ L' = (boundary n).ι ≫ b' := by
    apply pullback.hom_ext <;> simp [L', b', hL₀]
  have hL'inv (x) : Nonempty (Edge.mk' (cylinderEdge L' x)).InvStruct := by
    refine (IsFiberEquivalence.of_isPullback (IsPullback.of_hasPullback p v)
      (t := (boundary n).ι.app _ x) ?_ ?_).nonempty_invStruct
    · rw [SSet.yonedaEquiv_symm_comp, ← cylinderEdge_comp, pullback.lift_snd, cylinderEdge,
        CartesianMonoidalCategory.lift_fst_assoc, Equiv.symm_apply_apply, SSet.const_comp]
    · rw [← cylinderEdge_comp, hL'π]
      exact hL.edge x
  -- Extend the boundary cylinder from `b`.
  obtain ⟨G₁, hG₁₀, hG₁, hG₁inv⟩ := InvertibleCylinder.exists_extension n b' L' hL'₀ hL'inv
  have hG₁q : G₁ ≫ q = fst _ _ := by
    rw [comp_eq_of_stdSimplex q G₁ hG₁inv, reassoc_of% hG₁₀, hb'q, Category.comp_id]
  -- Move the final end to its representative.
  let τ' := ι₁ ≫ G₁ ≫ π
  have hτ'p : τ' ≫ p = v := by
    simp only [τ', Category.assoc, π, pullback.condition]
    rw [reassoc_of% hG₁q, ι₁_fst_assoc]
  have hτ'bd : (boundary n).ι ≫ τ' = ι₁ ≫ L := by
    simp only [τ']
    rw [← ι₁_comp_assoc, reassoc_of% hG₁, hL'π]
  have hτ'' : Subcomplex.range (minimalModelRep p τ') ≤ minimalModel p :=
    range_minimalModelRep_le (by rw [hτ'bd]; exact hL.tgt)
  have h' := (isHomotopicRelBoundary_minimalModelRep (p := p) τ').toPullback v hτ'p
  rw [isHomotopicRelBoundary_terminal_iff] at h'
  obtain ⟨H, hH₀, hH₁, hHbd, hHinv⟩ := h'
  have hτ'lift : pullback.lift τ' (𝟙 _) (by rw [hτ'p, Category.id_comp]) = ι₁ ≫ G₁ := by
    apply pullback.hom_ext
    · simp [τ', π]
    · rw [pullback.lift_snd, Category.assoc, hG₁q, ι₁_fst]
  rw [hτ'lift] at hH₀ hHbd
  -- Compose the two cylinders relative to the boundary.
  obtain ⟨T, hT₂, hT₀, hTbd⟩ := exists_innerHorn_triangle n G₁ H hH₀.symm
    ((_ ◁ stdSimplex.σ 1) ≫ L')
    (by rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, δ₂_σ₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hG₁])
    (by rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_δ₀_σ₁,
      Category.assoc, hHbd, ← hG₁, ι₁_comp_assoc])
  let G' := (Δ[n] ◁ stdSimplex.δ 1) ≫ T
  have hG'₀ : ι₀ ≫ G' = b' := by
    simp only [G']
    rw [← Category.assoc, ι₀_whiskerLeft_δ₁, Category.assoc, hT₂, hG₁₀]
  have hG'₁ : ι₁ ≫ G' = pullback.lift (minimalModelRep p τ') (𝟙 _)
      (by rw [(isHomotopicRelBoundary_minimalModelRep τ').comp_eq, hτ'p, Category.id_comp]) := by
    simp only [G']
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ₀, Category.assoc, hT₀, hH₁]
  have hG'bd : ((boundary n).ι ▷ Δ[1]) ≫ G' = L' := by
    simp only [G']
    rw [← whisker_exchange_assoc, hTbd, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      δ₁_σ₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hG'inv (x) : Nonempty (Edge.mk' (cylinderEdge G' x)).InvStruct :=
    nonempty_invStruct_cylinderEdge_δ₁ T x (hT₂ ▸ hG₁inv x) (hT₀ ▸ hHinv x)
  have hG'q : G' ≫ q = fst _ _ := by
    rw [comp_eq_of_stdSimplex q G' hG'inv, reassoc_of% hG'₀, hb'q, Category.comp_id]
  refine ⟨G' ≫ π, ⟨?_, fun x ↦ ?_, ?_⟩, by rw [reassoc_of% hG'₀, hb'π],
    by rw [reassoc_of% hG'bd, hL'π]⟩
  · simp only [Category.assoc, π, pullback.condition]
    rw [reassoc_of% hG'q, ι₀_fst_assoc]
  · rw [cylinderEdge_comp]
    exact ((isFiberEquivalence_iff_of_stdSimplex q _).2 (hG'inv x)).map pullback.condition
  · rw [reassoc_of% hG'₁, pullback.lift_fst]
    exact hτ''

end Admissible

/-! ### The simplicial set of admissible cylinders -/

section PathObject

/-- The cylinder `B ⊗ Δ¹ ⟶ X` of a map `B ⟶ (Δ¹ ⟹ X)` into the internal hom. -/
private def cyl {B : SSet.{u}} (g : B ⟶ (ihom Δ[1]).obj X) : B ⊗ Δ[1] ⟶ X :=
  (β_ B Δ[1]).hom ≫ MonoidalClosed.uncurry g

/-- The map into the internal hom with a given cylinder. -/
private def cylInv {B : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) : B ⟶ (ihom Δ[1]).obj X :=
  MonoidalClosed.curry ((β_ Δ[1] B).hom ≫ F)

private theorem cyl_cylInv {B : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) : cyl (cylInv F) = F := by
  rw [cyl, cylInv, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

private theorem cyl_injective {B : SSet.{u}} : Function.Injective (cyl (X := X) (B := B)) := by
  intro g g' h
  rw [← MonoidalClosed.curry_uncurry g, ← MonoidalClosed.curry_uncurry g']
  congr 1
  have := congrArg ((β_ Δ[1] B).hom ≫ ·) h
  simpa only [cyl, SymmetricCategory.symmetry_assoc] using this

private theorem cyl_comp {B B' : SSet.{u}} (f : B' ⟶ B) (g : B ⟶ (ihom Δ[1]).obj X) :
    cyl (f ≫ g) = (f ▷ Δ[1]) ≫ cyl g := by
  rw [cyl, cyl, MonoidalClosed.uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

/-- Evaluation of the internal hom `Δ¹ ⟹ X` at the initial vertex. -/
private def ev₀ : (ihom Δ[1]).obj X ⟶ X := ι₀ ≫ cyl (𝟙 _)

private theorem comp_ev₀ {B : SSet.{u}} (g : B ⟶ (ihom Δ[1]).obj X) : g ≫ ev₀ = ι₀ ≫ cyl g := by
  rw [ev₀, ← ι₀_comp_assoc, ← cyl_comp, Category.comp_id]

/-- Maps out of `B ⊗ Δ¹` are determined by their restrictions along the simplices of `B`. -/
private theorem tensor_hom_ext {B Z : SSet.{u}} {φ ψ : B ⊗ Δ[1] ⟶ Z}
    (h : ∀ (m : ℕ) (y : Δ[m] ⟶ B), (y ▷ Δ[1]) ≫ φ = (y ▷ Δ[1]) ≫ ψ) : φ = ψ := by
  ext ⟨k⟩ ⟨b, t⟩
  induction k using SimplexCategory.rec with | _ k => ?_
  have := congr_arg (fun χ ↦ χ.app (op ⦋k⦌) (SSet.yonedaEquiv (𝟙 Δ[k]), t))
    (h k (SSet.yonedaEquiv.symm b))
  change φ.app _ ((SSet.yonedaEquiv.symm b ▷ Δ[1]).app _ (SSet.yonedaEquiv (𝟙 Δ[k]), t)) =
    ψ.app _ ((SSet.yonedaEquiv.symm b ▷ Δ[1]).app _ (SSet.yonedaEquiv (𝟙 Δ[k]), t)) at this
  have key : (SSet.yonedaEquiv.symm b ▷ Δ[1]).app (op ⦋k⦌) (SSet.yonedaEquiv (𝟙 Δ[k]), t) =
      ((b, t) : (B ⊗ Δ[1]) _⦋k⦌) :=
    Prod.ext (yonedaEquiv_symm_app_id b) rfl
  rw [key] at this
  exact this

variable (p : X ⟶ S) [InnerFibration p]

/-- The simplicial subset of `Δ¹ ⟹ X` whose simplices are the admissible cylinders. -/
private def admissibleCylinders : ((ihom Δ[1]).obj X).Subcomplex where
  obj U := {x | IsAdmissible p (cyl ((SSet.yonedaEquiv (n := U.unop)).symm x))}
  map {U V} g x hx := by
    have e : (SSet.yonedaEquiv (n := V.unop)).symm (((ihom Δ[1]).obj X).map g x) =
        stdSimplex.map g.unop ≫ (SSet.yonedaEquiv (n := U.unop)).symm x :=
      (yonedaEquiv_symm_naturality_left g.unop x).symm
    change IsAdmissible p (cyl _)
    rw [e, cyl_comp]
    exact hx.restrict _

variable {p}

private theorem range_le_admissibleCylinders {B : SSet.{u}} {g : B ⟶ (ihom Δ[1]).obj X}
    (h : IsAdmissible p (cyl g)) : Subcomplex.range g ≤ admissibleCylinders p := by
  rintro ⟨U⟩ _ ⟨y, rfl⟩
  change IsAdmissible p (cyl (yonedaEquiv.symm (g.app _ y)))
  rw [← SSet.yonedaEquiv_symm_comp, cyl_comp]
  exact h.restrict _

private theorem isAdmissible_of_range_le {B : SSet.{u}} {g : B ⟶ (ihom Δ[1]).obj X}
    (h : Subcomplex.range g ≤ admissibleCylinders p) : IsAdmissible p (cyl g) := by
  have hy {m : ℕ} (y : Δ[m] ⟶ B) : IsAdmissible p ((y ▷ Δ[1]) ≫ cyl g) := by
    rw [← cyl_comp]
    have := h _ ⟨yonedaEquiv y, rfl⟩
    change IsAdmissible p (cyl (yonedaEquiv.symm (g.app _ (yonedaEquiv y)))) at this
    rwa [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at this
  refine ⟨tensor_hom_ext fun m y ↦ ?_, fun b ↦ ?_, ?_⟩
  · have := (hy y).over
    simp only [Category.assoc] at this ⊢
    rw [this, ι₀_comp_assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · have := (hy (yonedaEquiv.symm b)).edge (yonedaEquiv (𝟙 _))
    rwa [cylinderEdge_whiskerRight, yonedaEquiv_symm_app_id] at this
  · rintro ⟨U⟩ _ ⟨y, rfl⟩
    induction U using SimplexCategory.rec with | _ m => ?_
    refine (hy (yonedaEquiv.symm y)).tgt _ ⟨yonedaEquiv (𝟙 _), ?_⟩
    rw [ι₁_comp_assoc]
    change (ι₁ ≫ cyl g).app _ ((yonedaEquiv.symm y).app _ (yonedaEquiv (𝟙 _))) = _
    rw [yonedaEquiv_symm_app_id]

private theorem hasLiftingProperty_admissibleCylinders (n : ℕ) :
    HasLiftingProperty (boundary.{u} n).ι ((admissibleCylinders p).ι ≫ ev₀) := by
  constructor
  intro f g sq
  have hL : IsAdmissible p (cyl (f ≫ (admissibleCylinders p).ι)) :=
    isAdmissible_of_range_le (by rintro _ _ ⟨x, rfl⟩; exact (f.app _ x).2)
  have hL₀ : ι₀ ≫ cyl (f ≫ (admissibleCylinders p).ι) = (boundary n).ι ≫ g := by
    rw [← comp_ev₀, Category.assoc, sq.w]
  obtain ⟨G, hG, hG₀, hGbd⟩ := exists_admissible_extension g _ hL hL₀
  let l : Δ[n] ⟶ admissibleCylinders p :=
    Subcomplex.lift (cylInv G) (range_le_admissibleCylinders (by rw [cyl_cylInv]; exact hG))
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono (admissibleCylinders p).ι, Category.assoc, Subcomplex.lift_ι]
    apply cyl_injective
    rw [cyl_comp, cyl_cylInv, hGbd]
  · rw [Subcomplex.lift_ι_assoc, comp_ev₀, cyl_cylInv, hG₀]

private theorem rlp_admissibleCylinders :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((admissibleCylinders p).ι ≫ ev₀) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_admissibleCylinders n

variable (p) in
/-- The homotopy `h : X × Δ¹ ⟶ X` of the proof of HTT Proposition 2.3.3.8: it starts at the
identity, is constant on `X′`, lies over `S`, has equivalences of the fibers of `p` as vertex
edges, and ends in `X′`. The source builds it one nondegenerate simplex at a time; here the
inductive step is the right lifting property of the evaluation map out of the admissible
cylinders against boundary inclusions, and Mathlib extends it to all monomorphisms. -/
theorem exists_minimalModel_homotopy : ∃ h : X ⊗ Δ[1] ⟶ X, ι₀ ≫ h = 𝟙 X ∧
    ((minimalModel p).ι ▷ Δ[1]) ≫ h = fst _ _ ≫ (minimalModel p).ι ∧ h ≫ p = fst _ _ ≫ p ∧
    (∀ x, IsFiberEquivalence p (cylinderEdge h x)) ∧
    Subcomplex.range (ι₁ ≫ h) ≤ minimalModel p := by
  let P := admissibleCylinders p
  let A := minimalModel p
  let s₀ : (A : SSet.{u}) ⟶ P := Subcomplex.lift (cylInv (fst _ _ ≫ A.ι))
    (range_le_admissibleCylinders (by rw [cyl_cylInv]; exact isAdmissible_fst A le_rfl))
  have sq : CommSq s₀ A.ι (P.ι ≫ ev₀) (𝟙 X) :=
    ⟨by rw [Subcomplex.lift_ι_assoc, comp_ev₀, cyl_cylInv, ι₀_fst_assoc, Category.comp_id]⟩
  have := rlp_admissibleCylinders (p := p) A.ι (MorphismProperty.monomorphisms.infer_property _)
  let h := cyl (sq.lift ≫ P.ι)
  have hh : IsAdmissible p h :=
    isAdmissible_of_range_le (by rintro _ _ ⟨x, rfl⟩; exact (sq.lift.app _ x).2)
  have h₀ : ι₀ ≫ h = 𝟙 X := by rw [← comp_ev₀, Category.assoc, sq.fac_right]
  refine ⟨h, h₀, ?_, ?_, hh.edge, hh.tgt⟩
  · rw [← cyl_comp, ← Category.assoc, sq.fac_left, Subcomplex.lift_ι, cyl_cylInv]
  · rw [hh.over, reassoc_of% h₀]

end PathObject

/-! ### HTT Proposition 2.3.3.8, parts (1) to (3) -/

section Main

variable (p : X ⟶ S) [InnerFibration p]

/-- The homotopy `h : X × Δ¹ ⟶ X` from the identity to the retraction onto `X′` in the proof of
HTT Proposition 2.3.3.8. -/
def minimalModelHomotopy : X ⊗ Δ[1] ⟶ X :=
  (exists_minimalModel_homotopy p).choose

private theorem minimalModelHomotopy_spec : ι₀ ≫ minimalModelHomotopy p = 𝟙 X ∧
    ((minimalModel p).ι ▷ Δ[1]) ≫ minimalModelHomotopy p = fst _ _ ≫ (minimalModel p).ι ∧
    minimalModelHomotopy p ≫ p = fst _ _ ≫ p ∧
    (∀ x, IsFiberEquivalence p (cylinderEdge (minimalModelHomotopy p) x)) ∧
    Subcomplex.range (ι₁ ≫ minimalModelHomotopy p) ≤ minimalModel p :=
  (exists_minimalModel_homotopy p).choose_spec

/-- The final end of the homotopy `h` lands in `X′`. -/
theorem range_ι₁_minimalModelHomotopy_le :
    Subcomplex.range (ι₁ ≫ minimalModelHomotopy p) ≤ minimalModel p :=
  (minimalModelHomotopy_spec p).2.2.2.2

/-- The vertex edges of the homotopy `h` are equivalences in the fibers of `p`. -/
theorem isFiberEquivalence_cylinderEdge_minimalModelHomotopy (x : X _⦋0⦌) :
    IsFiberEquivalence p (cylinderEdge (minimalModelHomotopy p) x) :=
  (minimalModelHomotopy_spec p).2.2.2.1 x

/-- The retraction `r : X ⟶ X′` of HTT Proposition 2.3.3.8, the final end of the homotopy `h`. -/
def minimalModelRetraction : X ⟶ minimalModel p :=
  Subcomplex.lift (ι₁ ≫ minimalModelHomotopy p) (range_ι₁_minimalModelHomotopy_le p)

@[reassoc (attr := simp)]
theorem ι₀_minimalModelHomotopy : ι₀ ≫ minimalModelHomotopy p = 𝟙 X :=
  (minimalModelHomotopy_spec p).1

@[reassoc (attr := simp)]
theorem ι₁_minimalModelHomotopy :
    ι₁ ≫ minimalModelHomotopy p = minimalModelRetraction p ≫ (minimalModel p).ι :=
  rfl

/-- The homotopy `h` is constant on `X′`. -/
theorem whiskerRight_minimalModelHomotopy :
    ((minimalModel p).ι ▷ Δ[1]) ≫ minimalModelHomotopy p = fst _ _ ≫ (minimalModel p).ι :=
  (minimalModelHomotopy_spec p).2.1

/-- The homotopy `h` lies over `S`. -/
theorem minimalModelHomotopy_comp : minimalModelHomotopy p ≫ p = fst _ _ ≫ p :=
  (minimalModelHomotopy_spec p).2.2.1

/-- The retraction `r` restricts to the identity of `X′`. -/
@[reassoc (attr := simp)]
theorem ι_minimalModelRetraction :
    (minimalModel p).ι ≫ minimalModelRetraction p = 𝟙 _ := by
  rw [← cancel_mono (minimalModel p).ι, Category.assoc, ← ι₁_minimalModelHomotopy,
    ← ι₁_comp_assoc, whiskerRight_minimalModelHomotopy, ι₁_fst_assoc, Category.id_comp]

/-- HTT Proposition 2.3.3.8 (2): the retraction is compatible with the projection, `p ∘ r = p`. -/
@[reassoc (attr := simp)]
theorem minimalModelRetraction_comp :
    minimalModelRetraction p ≫ (minimalModel p).ι ≫ p = p := by
  rw [← ι₁_minimalModelHomotopy_assoc, minimalModelHomotopy_comp, ι₁_fst_assoc]

/-- HTT Proposition 2.3.3.8 (3): the retraction is homotopic over `S` to the identity of `X`,
relative to `X′`, through the homotopy `h` from the identity to `r`. -/
theorem isHomotopicRelOver_minimalModelRetraction :
    IsHomotopicRelOver p (minimalModel p).ι (minimalModel p).ι p (𝟙 X)
      (minimalModelRetraction p ≫ (minimalModel p).ι) :=
  ⟨minimalModelHomotopy p, ι₀_minimalModelHomotopy p, ι₁_minimalModelHomotopy p,
    minimalModelHomotopy_comp p, whiskerRight_minimalModelHomotopy p,
    isFiberEquivalence_cylinderEdge_minimalModelHomotopy p⟩

/-- The restriction of `p` to `X′` is a retract of `p` over `S`, through `r`. -/
def minimalModelRetract : RetractArrow ((minimalModel p).ι ≫ p) p where
  i := Arrow.homMk (minimalModel p).ι (𝟙 S) (by simp)
  r := Arrow.homMk (minimalModelRetraction p) (𝟙 S) (by simp)
  retract := by ext <;> simp

/-- HTT Proposition 2.3.3.8 (1), first half: the restriction of `p` to `X′` is an inner
fibration, as a retract of `p`. The source lifts a horn into `X′` in `X` and moves the filler into
`X′` by a homotopy relative to the horn; applying the retraction `r` to the filler in `X` gives
the same conclusion. -/
instance innerFibration_minimalModel : InnerFibration ((minimalModel p).ι ≫ p) :=
  (innerFibration_iff _).2
    (innerFibrations.of_retract (minimalModelRetract p) (mem_innerFibrations p))

/-- HTT Proposition 2.3.3.8 (1): the restriction of `p` to `X′` is a minimal inner fibration. Two
simplices of `X′` related by `σ ∼ σ'` are related in `X`, and both are chosen representatives. -/
theorem isMinimalInnerFibration_minimalModel :
    IsMinimalInnerFibration ((minimalModel p).ι ≫ p) := by
  refine ⟨inferInstance, fun n σ σ' h ↦ ?_⟩
  have h' : IsHomotopicRelBoundary p (σ ≫ (minimalModel p).ι) (σ' ≫ (minimalModel p).ι) := by
    have := h.map (g' := (minimalModel p).ι) (g := 𝟙 S) (by rw [Category.comp_id])
    simpa only [IsHomotopicRelBoundary, Category.assoc, Category.comp_id] using this
  have hr (τ : Δ[n] ⟶ minimalModel p) :
      Subcomplex.range (τ ≫ (minimalModel p).ι) ≤ minimalModel p := by
    rintro _ _ ⟨x, rfl⟩
    exact (τ.app _ x).2
  rw [← cancel_mono (minimalModel p).ι]
  exact h'.eq_of_range_le_minimalModel (hr σ) (hr σ')

end Main

/-! ### HTT Proposition 2.3.3.8, part (4), for the shared test -/

section CategoricalEquivalence

open LeanFormalizations.Quasicategories

/-- The curried cylinder `Δ¹ ⟶ (A ⟹ Q)` sends a vertex `i` of `Δ¹` to the function-space vertex
of the end of the cylinder at `i`. -/
private theorem curry_app_vertex {A Q : SSet.{u}} (H : A ⊗ Δ[1] ⟶ Q)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (MonoidalClosed.curry H).app (op ⦋0⦌) i =
      functionSpaceVertexEquiv A Q (lift (𝟙 A) (SSet.const i) ≫ H) := by
  let vi : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const i
  have chart : vi ≫ MonoidalClosed.curry H =
      functionSpaceDiagramPoint (lift (𝟙 A) (SSet.const i) ≫ H) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have hpoint := uncurry_functionSpaceDiagramPoint (lift (𝟙 A) (SSet.const i) ≫ H)
      (Δ[0] : SSet.{u})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpoint
    rw [hpoint]
    have hs : A ◁ vi = fst A Δ[0] ≫ lift (𝟙 A) (SSet.const i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [vi, SSet.comp_const]
    rw [hs, Category.assoc]
  simpa only [vi, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, functionSpaceDiagramPoint,
    Equiv.apply_symm_apply] using
    congrArg (SSet.yonedaEquiv (n := ⦋0⦌) (X := (ihom A).obj Q)) chart

open SSet.HomotopyCategory in
/-- A cylinder `A ⊗ Δ¹ ⟶ Q` into an ∞-category whose vertex edges are invertible identifies its
two ends in the isomorphism classes of the function ∞-category: the curried edge of `A ⟹ Q` is
invertible because its evaluations at the vertices of `A` are. -/
theorem functionSpaceIsoClass_eq_of_cylinder {A Q : SSet.{u}} [Q.Quasicategory]
    (H : A ⊗ Δ[1] ⟶ Q) (hH : ∀ a, Nonempty (Edge.mk' (cylinderEdge H a)).InvStruct) :
    functionSpaceIsoClass (ι₀ ≫ H) = functionSpaceIsoClass (ι₁ ≫ H) := by
  let k := MonoidalClosed.curry H
  have src : ((ihom A).obj Q).δ 1 (SSet.yonedaEquiv k) =
      k.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  have tgt : ((ihom A).obj Q).δ 0 (SSet.yonedaEquiv k) =
      k.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  let e := Edge.mk (SSet.yonedaEquiv k) src tgt
  have hiso : IsIso (homMk e) := by
    refine (PointwiseIsomorphisms.isIso_homMk_iff e).2 fun a ↦ ?_
    obtain ⟨I⟩ := hH a
    have hk : k ≫ PointwiseIsomorphisms.evaluation A Q a = lift (SSet.const a) (𝟙 _) ≫ H := by
      have hH' : H = (A ◁ k) ≫ (ihom.ev A).app Q := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [hH', PointwiseIsomorphisms.evaluation, ← Category.assoc, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerLeft,
        SSet.comp_const, Category.comp_id, Category.id_comp]
    have he : (Edge.mk' (cylinderEdge H a)).edge =
        (e.map (PointwiseIsomorphisms.evaluation A Q a)).edge := by
      change cylinderEdge H a = (PointwiseIsomorphisms.evaluation A Q a).app _ (SSet.yonedaEquiv k)
      rw [← SSet.yonedaEquiv_comp, hk, cylinderEdge]
    let J := I.ofEq he
    exact ⟨⟨homMk J.inv, (homMk_comp_homMk J.homInvId).trans (homMk_id _),
      (homMk_comp_homMk J.invHomId).trans (homMk_id _)⟩⟩
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv A Q (ι₀ ≫ H)) ≅
    HomotopyCategory.mk (functionSpaceVertexEquiv A Q (ι₁ ≫ H)))
  rw [show ι₀ ≫ H = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H from rfl,
    show ι₁ ≫ H = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H from rfl,
    ← curry_app_vertex, ← curry_app_vertex]
  exact ⟨asIso (homMk e)⟩

/-- Restriction to function ∞-categories along the two ends of a cylinder `H : A ⊗ Δ¹ ⟶ B` is the
same on isomorphism classes, when the edge of `H` at every vertex of `A` is invertible. Each
vertex of `B ⟹ Q` is a map `k : B ⟶ Q`, and `H ≫ k` satisfies
`functionSpaceIsoClass_eq_of_cylinder`. -/
theorem isomorphismClasses_pre_eq_of_cylinder {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B)
    (hH : ∀ a, Nonempty (Edge.mk' (cylinderEdge H a)).InvStruct) (Q : SSet.{u})
    [Q.Quasicategory] :
    (hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre (ι₀ ≫ H)).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre (ι₁ ≫ H)).app Q) := by
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective B Q z
  rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, Category.assoc, Category.assoc]
  refine functionSpaceIsoClass_eq_of_cylinder (H ≫ k) fun a ↦ ?_
  obtain ⟨I⟩ := hH a
  exact ⟨(I.map k).ofEq (by rw [cylinderEdge_comp]; rfl)⟩

variable (p : X ⟶ S) [InnerFibration p]

/-- A map with a retraction `r`, and a homotopy from the identity of its target to `r` followed
by the map whose vertex edges are invertible, passes the shared categorical-equivalence test. -/
private theorem categoricalEquivalences_of_retraction {A Y : SSet.{u}} (i : A ⟶ Y) (r : Y ⟶ A)
    (hri : i ≫ r = 𝟙 A) (h : Y ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = 𝟙 Y) (h₁ : ι₁ ≫ h = r ≫ i)
    (hinv : ∀ y, Nonempty (Edge.mk' (cylinderEdge h y)).InvStruct) :
    SSet.categoricalEquivalences i := by
  intro Q _
  let F := hoFunctor ⋙ isomorphismClasses
  have hleft : Function.LeftInverse (F.map ((MonoidalClosed.pre r).app Q))
      (F.map ((MonoidalClosed.pre i).app Q)) := by
    have e := isomorphismClasses_pre_eq_of_cylinder h hinv Q
    rw [h₀, h₁, MonoidalClosed.pre_id, MonoidalClosed.pre_map, NatTrans.id_app,
      NatTrans.comp_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at e
    intro z
    have hz := ConcreteCategory.congr_hom e z
    rw [ConcreteCategory.id_apply, ConcreteCategory.comp_apply] at hz
    exact hz.symm
  have hright : Function.RightInverse (F.map ((MonoidalClosed.pre r).app Q))
      (F.map ((MonoidalClosed.pre i).app Q)) := by
    intro z
    obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective A Q z
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, reassoc_of% hri]
  exact ⟨hleft.injective, hright.surjective⟩

/-- HTT Proposition 2.3.3.8 (4), for the shared categorical-equivalence test: for every map
`g : T ⟶ S`, the inclusion `X′ ×_S T ⟶ X ×_S T` induced by `X′ ⊆ X` lies in
`SSet.categoricalEquivalences`. The retraction `r` and the homotopy `h` base change along `g`; the
base change of `h` has invertible vertex edges, so the base change of `r` is an inverse up to
isomorphism in every function ∞-category. The source reduces to `T = Δⁿ` by Proposition 3.2.2.8
and uses that `X ×_S Δⁿ` is an ∞-category; this argument needs neither. The printed conclusion, a
categorical equivalence in the sense of Definition 1.1.5.14, follows in
`isCategoricalEquivalence_minimalModel_pullback`. -/
theorem categoricalEquivalences_minimalModel_pullback {T : SSet.{u}} (g : T ⟶ S) :
    SSet.categoricalEquivalences (pullback.map ((minimalModel p).ι ≫ p) g p g
      (minimalModel p).ι (𝟙 T) (𝟙 S) (by simp) (by simp)) := by
  let hT : pullback p g ⊗ Δ[1] ⟶ pullback p g :=
    pullback.lift ((pullback.fst p g ▷ Δ[1]) ≫ minimalModelHomotopy p) (fst _ _ ≫ pullback.snd p g)
      (by rw [Category.assoc, minimalModelHomotopy_comp,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, pullback.condition, Category.assoc])
  refine categoricalEquivalences_of_retraction _ (pullback.map p g ((minimalModel p).ι ≫ p) g
    (minimalModelRetraction p) (𝟙 T) (𝟙 S) (by simp) (by simp)) ?_ hT ?_ ?_ ?_
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, ι₀_minimalModelHomotopy,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, ι₁_minimalModelHomotopy]
      simp
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
      simp
  · intro y
    refine (IsFiberEquivalence.of_isPullback (IsPullback.of_hasPullback p g)
      (t := (pullback.snd p g).app _ y) ?_ ?_).nonempty_invStruct
    · rw [SSet.yonedaEquiv_symm_comp, ← cylinderEdge_comp, pullback.lift_snd, cylinderEdge,
        CartesianMonoidalCategory.lift_fst_assoc, Equiv.symm_apply_apply, SSet.const_comp]
    · rw [← cylinderEdge_comp, pullback.lift_fst, cylinderEdge_whiskerRight]
      exact isFiberEquivalence_cylinderEdge_minimalModelHomotopy p _

/-- HTT Proposition 2.3.3.8, parts (1) to (4) for one witness: an inner fibration `p : X ⟶ S`
admits a retraction `r : X ⟶ X′` onto a simplicial subset such that `p|X′` is a minimal inner
fibration, `p ∘ r = p`, `r` is homotopic over `S` to the identity of `X` relative to `X′`, and for
every `g : T ⟶ S` the inclusion `X′ ×_S T ⟶ X ×_S T` lies in `SSet.categoricalEquivalences`.
Part (4) is stated for the shared test, as in `categoricalEquivalences_minimalModel_pullback`;
`exists_minimalModel_isCategoricalEquivalence` states it for Definition 1.1.5.14. -/
theorem exists_minimalModel : ∃ (X' : X.Subcomplex) (r : X ⟶ X'), X'.ι ≫ r = 𝟙 _ ∧
    IsMinimalInnerFibration (X'.ι ≫ p) ∧ r ≫ X'.ι ≫ p = p ∧
    IsHomotopicRelOver p X'.ι X'.ι p (𝟙 X) (r ≫ X'.ι) ∧
    ∀ {T} (g : T ⟶ S), SSet.categoricalEquivalences
      (pullback.map (X'.ι ≫ p) g p g X'.ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  ⟨minimalModel p, minimalModelRetraction p, ι_minimalModelRetraction p,
    isMinimalInnerFibration_minimalModel p, minimalModelRetraction_comp p,
    isHomotopicRelOver_minimalModelRetraction p,
    fun g ↦ categoricalEquivalences_minimalModel_pullback p g⟩

end CategoricalEquivalence

end

end HigherToposTheory
