module

public import LeanFormalizations.Quasicategories.EnrichedEquivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Filteredness conditions in an enriched category

[HTT Remark 5.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)
uses the homotopy category as a base of enrichment. Its filteredness test
asks for common targets of finite families and for maps from localized
spheres to become constant after postcomposition. Here the source of each
test map can be any specified object of the enriching category. A constant
map is one factoring through the terminal monoidal unit.

The two private whiskering identities follow the corresponding identities in
the pinned [Shared enriched equivalence construction](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/EnrichedEquivalence.lean).
-/

public section

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.Quasicategories

universe u v w₁ w₂

namespace HigherToposTheory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
variable {C : Type w₁} [EnrichedCategory V C] {D : Type w₂} [EnrichedCategory V D]

/-- Relative to the shapes `S`, finite families admit a common target, and any
map from a test shape to a hom object becomes constant after postcomposition
with some underlying arrow. -/
@[expose]
def IsEnrichedFilteredFor (S : ℕ → V) (hV : IsTerminal (𝟙_ V))
    (C : Type w₁) [EnrichedCategory V C] : Prop :=
  (∀ (n : ℕ) (objects : Fin n → ForgetEnrichment V C),
    ∃ z : ForgetEnrichment V C, ∀ i, Nonempty (objects i ⟶ z)) ∧
  ∀ (x y : ForgetEnrichment V C) (n : ℕ) (f : S n ⟶ (x ⟶[V] y)),
    ∃ (z : ForgetEnrichment V C) (q : y ⟶ z) (a : x ⟶ z),
      f ≫ eHomWhiskerLeft V x q = hV.from (S n) ≫ eHomEquiv V a

private theorem map_postcomposition (F : EnrichedFunctor V C D)
    (x : ForgetEnrichment V C) {y z : ForgetEnrichment V C} (q : y ⟶ z) :
    eHomWhiskerLeft V x q ≫ F.map x z =
      F.map x y ≫ eHomWhiskerLeft V (F.forget.obj x) (F.forget.map q) := by
  unfold eHomWhiskerLeft
  erw [Category.assoc, Category.assoc, F.map_comp, whiskerLeft_comp_tensorHom_assoc,
    rightUnitor_inv_comp_tensorHom_assoc]
  rfl

private theorem precompose_point {x y z : ForgetEnrichment V C} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv V g ≫ eHomWhiskerRight V f z = eHomEquiv V (f ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]

private theorem isEnrichedFilteredFor_of_fullyFaithful_essSurj
    {S : ℕ → V} {hV : IsTerminal (𝟙_ V)} (F : EnrichedFunctor V C D)
    (hF : EnrichedEquivalence.FullyFaithful F) (hs : F.forget.EssSurj)
    (h : IsEnrichedFilteredFor S hV C) : IsEnrichedFilteredFor S hV D := by
  constructor
  · intro n objects
    choose preimage iso using fun i ↦ hs.mem_essImage (objects i)
    obtain ⟨z, arrows⟩ := h.1 n preimage
    refine ⟨F.forget.obj z, fun i ↦ ?_⟩
    obtain ⟨e⟩ := iso i
    obtain ⟨q⟩ := arrows i
    exact ⟨e.inv ≫ F.forget.map q⟩
  · intro x y n f
    obtain ⟨x', ⟨i⟩⟩ := hs.mem_essImage x
    obtain ⟨y', ⟨j⟩⟩ := hs.mem_essImage y
    let e := EnrichedEquivalence.homIso F hF x' y'
    let g := (f ≫ eHomWhiskerLeft V x j.inv ≫
      eHomWhiskerRight V i.hom (F.forget.obj y')) ≫ e.inv
    have hg : g ≫ F.map x' y' =
        f ≫ eHomWhiskerLeft V x j.inv ≫ eHomWhiskerRight V i.hom (F.forget.obj y') := by
      change (_ ≫ e.inv) ≫ e.hom = _
      erw [Category.assoc, e.inv_hom_id, Category.comp_id]
    obtain ⟨z, q, a, ha⟩ := h.2 x' y' n g
    let q' := F.forget.map q
    let a' := F.forget.map a
    refine ⟨F.forget.obj z, j.inv ≫ q', i.inv ≫ a', ?_⟩
    have h₁ : (g ≫ F.map x' y') ≫ eHomWhiskerLeft V (F.forget.obj x') q' =
        hV.from (S n) ≫ eHomEquiv V a' := by
      erw [Category.assoc, ← map_postcomposition F x' q, ← Category.assoc, ha, Category.assoc]
      rfl
    erw [hg, Category.assoc, Category.assoc, ← eHom_whisker_exchange,
      ← eHomWhiskerLeft_comp_assoc] at h₁
    have h₂ := congrArg (· ≫ eHomWhiskerRight V i.inv (F.forget.obj z)) h₁
    simpa only [Category.assoc, ← eHomWhiskerRight_comp, i.inv_hom_id,
      eHomWhiskerRight_id, Category.comp_id, precompose_point] using h₂

/-- An enriched equivalence preserves and reflects the common-target and
constancy conditions for the same family of test objects. -/
theorem isEnrichedFilteredFor_iff_of_equivalence
    {S : ℕ → V} {hV : IsTerminal (𝟙_ V)} (F : EnrichedFunctor V C D)
    (hF : EnrichedEquivalence.IsEquivalence F) :
    IsEnrichedFilteredFor S hV C ↔ IsEnrichedFilteredFor S hV D := by
  obtain ⟨fullF, surjF⟩ := (EnrichedEquivalence.isEquivalence_iff F).1 hF
  obtain ⟨G, a, b⟩ := hF
  obtain ⟨fullG, surjG⟩ := (EnrichedEquivalence.isEquivalence_iff G).1 ⟨F, b, a⟩
  exact ⟨isEnrichedFilteredFor_of_fullyFaithful_essSurj F fullF surjF,
    isEnrichedFilteredFor_of_fullyFaithful_essSurj G fullG surjG⟩

end HigherToposTheory
