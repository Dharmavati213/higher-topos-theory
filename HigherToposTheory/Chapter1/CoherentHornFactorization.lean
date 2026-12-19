module

public import HigherToposTheory.Chapter1.CoherentRealization
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Factoring coherent horn maps through a monomorphism

A map from the coherent realization of a horn factors through a simplicial
subcategory as soon as each allowed coface does. This is the factorization
step for the restricted path category in the proof of HTT Proposition 5.3.1.15
(April 2017 edition, printed p. 385).
-/

public section

open CategoryTheory EnrichedCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem horn_range_le_of_cofaces {n : ℕ} (i : Fin (n + 2)) {X : SSet.{u}}
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ X) (A : X.Subcomplex)
    (h : ∀ (j : Fin (n + 2)) (hj : j ≠ i), Subcomplex.range (horn.ι i j hj ≫ f) ≤ A) :
    Subcomplex.range f ≤ A := by
  intro q x hx
  obtain ⟨s, rfl⟩ := hx
  have hs : s.val ∈ (⨆ (j : ({i}ᶜ : Set (Fin (n + 2)))), stdSimplex.face {j.val}ᶜ).obj q :=
    (congrArg (fun A : (Δ[n + 1] : SSet.{u}).Subcomplex ↦ s.val ∈ A.obj q)
      (horn_eq_iSup (n + 1) i)).mp s.property
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hs
  obtain ⟨j, hj⟩ := hs
  have hj' : j.val ≠ i := j.property
  rw [← stdSimplex.range_δ.{u} j.val] at hj
  obtain ⟨t, ht⟩ := hj
  have e : (horn.ι i j.val hj').app q t = s := by
    apply Subtype.ext
    change ((horn.ι i j.val hj' ≫ Λ[n + 1, i].ι).app q) t = s.val
    rw [horn.ι_ι]
    exact ht
  apply h j.val hj' q
  exact ⟨t, congrArg (f.app q) e⟩

private theorem horn_factors_of_cofaces {n : ℕ} (i : Fin (n + 2)) {X Y : SSet.{u}}
    (m : X ⟶ Y) [Mono m] (f : (Λ[n + 1, i] : SSet.{u}) ⟶ Y)
    (h : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      ∃ g : (Δ[n] : SSet.{u}) ⟶ X, g ≫ m = horn.ι i j hj ≫ f) :
    ∃ g : (Λ[n + 1, i] : SSet.{u}) ⟶ X, g ≫ m = f := by
  have le : Subcomplex.range f ≤ Subcomplex.range m := by
    apply horn_range_le_of_cofaces i
    intro j hj
    obtain ⟨g, hg⟩ := h j hj
    rw [← hg, Subcomplex.range_comp]
    exact Subcomplex.image_le_range _ _
  refine ⟨Subcomplex.lift f le ≫ inv (Subcomplex.toRange m), ?_⟩
  have hm : inv (Subcomplex.toRange m) ≫ m = (Subcomplex.range m).ι := by
    apply (cancel_epi (Subcomplex.toRange m)).1
    simp
  rw [Category.assoc, hm, Subcomplex.lift_ι]

/-- If every allowed coface of an actual coherent horn map admits a factorization
through a monomorphism, there is a unique factorization of the horn map. Its
restrictions recover each of the supplied coface maps. -/
theorem coherentHorn_factorization {n : ℕ} (i : Fin (n + 2))
    {C D : SmallSimplicialCategory.{u}} (m : C ⟶ D) [Mono m]
    (f : coherentRealization.obj (Λ[n + 1, i] : SSet.{u}) ⟶ D)
    (g : ∀ (j : Fin (n + 2)), j ≠ i → (coherentRealization.obj (Δ[n] : SSet.{u}) ⟶ C))
    (hg : ∀ j hj, g j hj ≫ m = coherentRealization.map (horn.ι i j hj) ≫ f) :
    ∃! l : coherentRealization.obj (Λ[n + 1, i] : SSet.{u}) ⟶ C,
      l ≫ m = f ∧ ∀ j hj, coherentRealization.map (horn.ι i j hj) ≫ l = g j hj := by
  let adj := coherentRealizationAdjunction.{u}
  let N := simplicialNerveFunctor.{u}
  let : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} N :=
    coherentRealizationAdjunction.rightAdjoint_preservesLimits
  let φ := adj.homEquiv _ _ f
  obtain ⟨l', hl'⟩ := horn_factors_of_cofaces i (N.map m) φ (by
    intro j hj
    refine ⟨adj.homEquiv _ _ (g j hj), ?_⟩
    rw [← adj.homEquiv_naturality_right, hg, adj.homEquiv_naturality_left])
  let l := (adj.homEquiv _ _).symm l'
  have hl : l ≫ m = f := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hl'
  refine ⟨l, ⟨hl, ?_⟩, fun l₁ hl₁ ↦ (cancel_mono m).1 (hl₁.1.trans hl.symm)⟩
  intro j hj
  apply (cancel_mono m).1
  rw [Category.assoc, hl, hg]

/-- Factoring a map from a coherent horn through a monomorphism is equivalent
to factoring its restrictions to the allowed cofaces. -/
theorem coherentHorn_existsUnique_factorization_iff {n : ℕ} (i : Fin (n + 2))
    {C D : SmallSimplicialCategory.{u}} (m : C ⟶ D) [Mono m]
    (f : coherentRealization.obj (Λ[n + 1, i] : SSet.{u}) ⟶ D) :
    (∃! l, l ≫ m = f) ↔ ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      ∃ g, g ≫ m = coherentRealization.map (horn.ι i j hj) ≫ f := by
  constructor
  · rintro ⟨l, hl, _⟩ j hj
    exact ⟨coherentRealization.map (horn.ι i j hj) ≫ l, by rw [Category.assoc, hl]⟩
  · intro h
    choose g hg using h
    obtain ⟨l, hl, _⟩ := coherentHorn_factorization i m f g hg
    exact ⟨l, hl.1, fun l₁ hl₁ ↦ (cancel_mono m).1 (hl₁.trans hl.1.symm)⟩

/-- In ordinal coordinates, the allowed cofaces of the coherent last horn
inclusion are the cosimplicial thickening maps of the ordinal cofaces. -/
theorem coherentLastHornToThickening_coface {n : ℕ} (j : Fin (n + 2))
    (hj : j ≠ Fin.last (n + 1)) :
    coherentRealization.map (horn.ι (Fin.last (n + 1)) j hj) ≫
      coherentRealization.map Λ[n + 1, Fin.last (n + 1)].ι ≫
        coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 1⦌ =
      coherentRealizationStdSimplexIso.hom.app ⦋n⦌ ≫
        cosimplicialThickening.map (SimplexCategory.δ j) := by
  rw [← Category.assoc, ← Functor.map_comp, horn.ι_ι]
  exact coherentRealizationStdSimplexIso.hom.naturality (SimplexCategory.δ j)

/-- The last-horn factorization criterion in ordinal coordinates. The
factorization restricts to each supplied ordinal coface lift after the
standard-simplex comparison. -/
theorem coherentLastHornToThickening_factorization {n : ℕ}
    {C : SmallSimplicialCategory.{u}} (m : C ⟶ cosimplicialThickening.obj ⦋n + 1⦌) [Mono m]
    (g : ∀ (j : Fin (n + 2)), j ≠ Fin.last (n + 1) → (cosimplicialThickening.obj ⦋n⦌ ⟶ C))
    (hg : ∀ j hj, g j hj ≫ m = cosimplicialThickening.map (SimplexCategory.δ j)) :
    ∃! l, l ≫ m = coherentRealization.map Λ[n + 1, Fin.last (n + 1)].ι ≫
      coherentRealizationStdSimplexIso.hom.app ⦋n + 1⦌ ∧
      ∀ j hj, coherentRealization.map (horn.ι (Fin.last (n + 1)) j hj) ≫ l =
        coherentRealizationStdSimplexIso.hom.app ⦋n⦌ ≫ g j hj := by
  apply coherentHorn_factorization
  intro j hj
  rw [Category.assoc, hg, coherentLastHornToThickening_coface]

end HigherToposTheory
