module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Effective epimorphisms in ordinary categories

[HTT Remark 6.1.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=552), April 2017,
printed p. 534. Fix a map `f : X ⟶ Y` in an ordinary category together with a kernel pair
`p₁, p₂ : R ⟶ X`, so that `R` is the fiber product `X ×_Y X`. HTT calls `f` an effective
epimorphism when it is the quotient map `X ⟶ X/R` of an effective equivalence relation `R`
on `X`: the object `X/R` is a coequalizer of the two projections `R ⇉ X`, and `R` is recovered
as `X ×_{X/R} X`. The remark recasts this through the maps `Y ⟶ Z`. Composition with `f` sends
them injectively into the maps `X ⟶ Z` (this is what it means for `f` to be an epimorphism),
and `f` is an effective epimorphism exactly when the image consists of the maps `g` with
`p₁ ≫ g = p₂ ≫ g`. That every map in the image has this property is clear, since `f` itself
coequalizes `p₁` and `p₂`.

* `range_precomp_subset` is the inclusion of the image in the maps that coequalize the pair.
* `nonempty_isColimit_cofork_iff_precomp` is the criterion for any coequalizing pair: `f`
  exhibits `Y` as a coequalizer of `p₁` and `p₂` exactly when, for each `Z`, composition with
  `f` is injective and its image is the set of maps that coequalize `p₁` and `p₂`.
* `exists_effectiveEquivalenceRelation_iff_precomp` states the remark for the definition just
  above it in HTT. The left side asks for an equivalence relation `q₁, q₂ : S ⇉ X` (Mathlib's
  `IsEquivalenceRelation`) that is a kernel pair of `f` and whose square with `f` is a pushout;
  these are exactly the fields of Mathlib's `EffectiveEquivalenceRelation q₁ q₂` with quotient
  `Y` and quotient map `f`. As the pair has a common section, the pushout square says that `f`
  is a coequalizer of `q₁` and `q₂`. Mathlib's equivalence relations record a pullback
  `R ×_X R` for transitivity, while HTT defines an equivalence relation through the maps into it
  and needs no such pullback. The forward implication does not use the equivalence relation, and
  the reverse implication assumes only this one pullback.
* `effectiveEpi_iff_precomp` states the remark for Mathlib's `EffectiveEpi`, the notion that
  the Book already uses for HTT Fact 6.1.1.6. Relative to a kernel pair, `EffectiveEpi f` holds
  exactly when `f` is a coequalizer of the kernel pair
  (`effectiveEpi_iff_nonempty_isColimit_cofork`), so no further hypotheses are needed.
  `effectiveEpi_iff_epi_and_range_precomp` phrases the injectivity through Mathlib's `Epi`.

The objects and morphisms of the category may lie in arbitrary universes.
-/

public section

open CategoryTheory Limits

universe v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] {R X Y : C} {f : X ⟶ Y} {p₁ p₂ : R ⟶ X}

/-- If `f` coequalizes `p₁` and `p₂`, then every map `X ⟶ Z` that factors through `f`
coequalizes them as well. -/
theorem range_precomp_subset (w : p₁ ≫ f = p₂ ≫ f) (Z : C) :
    Set.range (fun g : Y ⟶ Z ↦ f ≫ g) ⊆ {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rintro _ ⟨g, rfl⟩
  exact (reassoc_of% w) g

/-- A map `f` that coequalizes `p₁` and `p₂` is a coequalizer of them exactly when, for every
object `Z`, composition with `f` maps `Y ⟶ Z` injectively onto the maps `X ⟶ Z` that coequalize
`p₁` and `p₂`. -/
theorem nonempty_isColimit_cofork_iff_precomp (w : p₁ ≫ f = p₂ ≫ f) :
    Nonempty (IsColimit (Cofork.ofπ f w)) ↔
      ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
        Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  constructor
  · rintro ⟨hc⟩ Z
    refine ⟨fun g g' hg ↦ Cofork.IsColimit.hom_ext hc hg,
      subset_antisymm (range_precomp_subset w Z) fun g hg ↦ ?_⟩
    exact ⟨Cofork.IsColimit.desc hc g hg, Cofork.IsColimit.π_desc' hc g hg⟩
  · intro H
    have hex (s : Cofork p₁ p₂) : ∃ l : Y ⟶ s.pt, f ≫ l = s.π := by
      have hs : s.π ∈ Set.range (fun g : Y ⟶ s.pt ↦ f ≫ g) := by
        rw [(H s.pt).2]
        exact s.condition
      exact hs
    choose l hl using hex
    exact ⟨Cofork.IsColimit.mk' _ fun s ↦
      ⟨l s, hl s, fun {m} hm ↦ (H s.pt).1 (hm.trans (hl s).symm)⟩⟩

/-- Every pushout cocone on a pair with a common section has equal legs. -/
private theorem pushoutCocone_inl_eq_inr {r : X ⟶ R} (r₁ : r ≫ p₁ = 𝟙 X)
    (r₂ : r ≫ p₂ = 𝟙 X) (c : PushoutCocone p₁ p₂) : c.inl = c.inr := by
  calc
    c.inl = r ≫ p₁ ≫ c.inl := by rw [reassoc_of% r₁]
    _ = r ≫ p₂ ≫ c.inr := by rw [c.condition]
    _ = c.inr := by rw [reassoc_of% r₂]

/-- A coequalizer of a pair with a common section is also a pushout of the pair along itself. -/
private theorem isPushout_of_isColimit_cofork {r : X ⟶ R} (r₁ : r ≫ p₁ = 𝟙 X)
    (r₂ : r ≫ p₂ = 𝟙 X) (w : p₁ ≫ f = p₂ ≫ f) (hc : IsColimit (Cofork.ofπ f w)) :
    IsPushout p₁ p₂ f f := by
  have hcond (c : PushoutCocone p₁ p₂) : p₁ ≫ c.inl = p₂ ≫ c.inl := by
    rw [c.condition, pushoutCocone_inl_eq_inr r₁ r₂]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun c ↦ Cofork.IsColimit.desc hc c.inl (hcond c))
    (fun c ↦ Cofork.IsColimit.π_desc' hc c.inl (hcond c))
    (fun c ↦ (Cofork.IsColimit.π_desc' hc c.inl (hcond c)).trans
      (pushoutCocone_inl_eq_inr r₁ r₂ c))
    fun c m hm _ ↦ Cofork.IsColimit.hom_ext hc
      (hm.trans (Cofork.IsColimit.π_desc' hc c.inl (hcond c)).symm))

/-- HTT Remark 6.1.1.5 for HTT's definition of an effective epimorphism. Let `p₁, p₂` be a kernel
pair of `f`. Then `f` is the quotient map of an effective equivalence relation on `X` exactly
when, for every `Z`, composition with `f` maps `Y ⟶ Z` injectively onto the maps `X ⟶ Z` that
coequalize `p₁` and `p₂`. The first condition asks for an equivalence relation `q₁, q₂` on `X`
that is a kernel pair of `f` such that the square of `q₁`, `q₂` and two copies of `f` is a
pushout. The reverse implication uses a pullback of `p₂` and `p₁`, which Mathlib's equivalence
relations record for transitivity. -/
theorem exists_effectiveEquivalenceRelation_iff_precomp (h : IsKernelPair f p₁ p₂)
    [HasPullback p₂ p₁] :
    (∃ (S : C) (q₁ q₂ : S ⟶ X), IsEquivalenceRelation q₁ q₂ ∧ IsKernelPair f q₁ q₂ ∧
        IsPushout q₁ q₂ f f) ↔
      ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
        Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rw [← nonempty_isColimit_cofork_iff_precomp h.w]
  constructor
  · rintro ⟨S, q₁, q₂, -, hq, hp⟩
    have hs (s : Cofork p₁ p₂) : q₁ ≫ s.π = q₂ ≫ s.π :=
      calc
        q₁ ≫ s.π = h.lift q₁ q₂ hq.w ≫ p₁ ≫ s.π := by rw [h.lift_fst_assoc]
        _ = h.lift q₁ q₂ hq.w ≫ p₂ ≫ s.π := by rw [s.condition]
        _ = q₂ ≫ s.π := by rw [h.lift_snd_assoc]
    exact ⟨Cofork.IsColimit.mk' _ fun s ↦ ⟨Cofork.IsColimit.desc hp.isLimitFork s.π (hs s),
      Cofork.IsColimit.π_desc' hp.isLimitFork s.π (hs s), fun hm ↦
        Cofork.IsColimit.hom_ext hp.isLimitFork
          (hm.trans (Cofork.IsColimit.π_desc' hp.isLimitFork s.π (hs s)).symm)⟩⟩
  · rintro ⟨hc⟩
    let eq := IsKernelPair.equivalenceRelation f p₁ p₂ (pullbackIsPullback p₂ p₁) h
    exact ⟨R, p₁, p₂, eq.isEquivalenceRelation, h,
      isPushout_of_isColimit_cofork eq.reflexivity₁ eq.reflexivity₂ h.w hc⟩

/-- Relative to a kernel pair `p₁, p₂` of `f`, Mathlib's `EffectiveEpi f` holds exactly when `f`
is a coequalizer of `p₁` and `p₂`. -/
theorem effectiveEpi_iff_nonempty_isColimit_cofork (h : IsKernelPair f p₁ p₂) :
    EffectiveEpi f ↔ Nonempty (IsColimit (Cofork.ofπ f h.w)) := by
  constructor
  · intro
    exact ⟨isColimitCoforkOfEffectiveEpi f _ h.isLimit⟩
  · rintro ⟨hc⟩
    exact RegularEpi.effectiveEpi
      { W := R
        left := p₁
        right := p₂
        w := h.w
        isColimit := hc }

/-- HTT Remark 6.1.1.5 for Mathlib's `EffectiveEpi`. Let `p₁, p₂` be a kernel pair of `f`. Then
`f` is an effective epimorphism exactly when, for every `Z`, composition with `f` maps `Y ⟶ Z`
injectively onto the maps `X ⟶ Z` that coequalize `p₁` and `p₂`. -/
theorem effectiveEpi_iff_precomp (h : IsKernelPair f p₁ p₂) :
    EffectiveEpi f ↔ ∀ Z : C, Function.Injective (fun g : Y ⟶ Z ↦ f ≫ g) ∧
      Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} :=
  (effectiveEpi_iff_nonempty_isColimit_cofork h).trans (nonempty_isColimit_cofork_iff_precomp h.w)

/-- HTT Remark 6.1.1.5 with the injectivity stated as Mathlib's `Epi`. Let `p₁, p₂` be a kernel
pair of `f`. Then `f` is an effective epimorphism exactly when it is an epimorphism and, for
every `Z`, the maps `X ⟶ Z` that factor through `f` are those that coequalize `p₁` and `p₂`. -/
theorem effectiveEpi_iff_epi_and_range_precomp (h : IsKernelPair f p₁ p₂) :
    EffectiveEpi f ↔ Epi f ∧ ∀ Z : C,
      Set.range (fun g : Y ⟶ Z ↦ f ≫ g) = {g : X ⟶ Z | p₁ ≫ g = p₂ ≫ g} := by
  rw [effectiveEpi_iff_precomp h, epi_iff_forall_injective, ← forall_and]

end HigherToposTheory
