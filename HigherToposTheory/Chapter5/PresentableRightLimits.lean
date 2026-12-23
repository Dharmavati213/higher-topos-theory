module

public import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
public import HigherToposTheory.Chapter4.SubcategoryLimits
public import HigherToposTheory.Chapter5.PresentableSectionLocalization
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp

/-!
# Limits in `Pr^R` (HTT Theorem 5.5.3.18)

Formalization of [HTT Theorem 5.5.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=490)
(April 9, 2017, printed p. 472):

> The ∞-category `Pr^R` admits small limits, and the inclusion functor `Pr^R ⊆ Ĉat∞` preserves
> small limits.

Here `Pr^R = prR.{u} ⊆ largeCatInfinity.{u}` is the subcategory of HTT Definition 5.5.3.1, and
"small" means `u`-small (`FunctorToTypes.Small.{u}`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### `Pr^R` is determined by its edges -/

/-- A simplex of `catInfinity` lies in `prRAt` as soon as each of its edges does: membership is
defined by conditions on vertices and edges, and every vertex is the source of a degenerate
edge. -/
theorem isEdgeDeterminedSubcomplex_prRAt.{v} :
    IsEdgeDeterminedSubcomplex (prRAt.{u, v} : (catInfinity.{max u v}).Subcomplex) := by
  intro n σ hσ
  have hMap (k : SimplexCategory) (θ : ⦋1⦌ ⟶ n.unop) (β : k ⟶ ⦋1⦌) :
      stdSimplex.map β ≫ SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ.op σ) =
        stdSimplex.map (β ≫ θ) ≫ SSet.yonedaEquiv.symm σ := by
    have hα : SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ.op σ) =
        stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.σ 0 ≫ i
    have h := (hσ θ).1 (SimplexCategory.δ 1)
    rw [hMap] at h
    have hθ : SimplexCategory.δ 1 ≫ θ = i := by
      dsimp only [θ]
      rw [← Category.assoc, show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) =
        𝟙 _ from SimplexCategory.δ_comp_σ_succ (i := 0), Category.id_comp]
    rwa [hθ] at h
  · have h := (hσ θ).2 (𝟙 ⦋1⦌)
    rwa [hMap, Category.id_comp] at h

/-- `Pr^R ⊆ Ĉat∞` is determined by its edges. -/
theorem isEdgeDeterminedSubcomplex_prR :
    IsEdgeDeterminedSubcomplex (prR.{u} : (largeCatInfinity.{u}).Subcomplex) :=
  isEdgeDeterminedSubcomplex_prRAt.{u, u + 1}

/-! ### The reduction of the printed proof -/

/-- **HTT Corollary 4.2.4.8, as used in HTT §3.3.3** (printed p. 214: "It follows from
Corollary 4.2.4.8 that `Cat∞` admits (small) limits"), for the ∞-category
`Ĉat∞ = largeCatInfinity.{u} = catInfinity.{u + 1}` and its own smallness universe `u + 1`. -/
@[expose] def LargeCatInfinityAdmitsSmallLimits : Prop :=
  PresentableSectionLocalization.AdmitsSmallLimits.{u + 1, u + 2} (largeCatInfinity.{u} : SSet.{u + 2})

private theorem small_succ_of_small {K : SSet.{u + 2}} (hK : FunctorToTypes.Small.{u} K) :
    FunctorToTypes.Small.{u + 1} K :=
  fun j ↦ by
    have := hK j
    exact small_lift.{u + 2, u + 1, u} (K.obj j)

/-- The reduction made at the start and at the end of the printed proof of HTT Theorem 5.5.3.18.
Suppose that every small limit cone in `Ĉat∞` over a diagram in `Pr^R` factors through `Pr^R`,
and that for every cone in `Pr^R` over the same diagram the cone point component of each
comparison map lies in `Pr^R`. Since `Ĉat∞` admits small limits, `Pr^R` admits small limits and
the inclusion `Pr^R ⊆ Ĉat∞` preserves them. -/
theorem prR_admitsSmallLimits_and_preservesSmallLimits_of_cones
    (hLim : LargeCatInfinityAdmitsSmallLimits.{u})
    (hcone : ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2})),
      simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι → IsLimitDiagram q →
        (∃ q₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}), q₀ ≫ prR.{u}.ι = q) ∧
        ∀ (r : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
          (r₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2})),
          simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ r = q →
          simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r = r₀ ≫ prR.{u}.ι →
          SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r) ∈
            prR.{u}.obj (op ⦋1⦌)) :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      PreservesSmallLimits.{u, u + 2} prR.{u}.ι := by
  -- Every small diagram in `Pr^R` has a limit cone in `Pr^R` which is a limit cone in `Ĉat∞`.
  have hExists : ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ (prR.{u} : SSet.{u + 2})),
      ∃ q₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}),
        simplicialLeftConeDiagram.app K ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧
          IsLimitDiagram (q₀ ≫ prR.{u}.ι) := by
    intro K hK d
    have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small hK
    obtain ⟨q, hqd, hq⟩ := hLim (d ≫ prR.{u}.ι)
    obtain ⟨⟨q₀, rfl⟩, hedge⟩ := hcone q d hqd hq
    refine ⟨q₀, ?_, ?_, hq⟩
    · rw [← cancel_mono prR.{u}.ι, Category.assoc]
      exact hqd
    · exact isLimitDiagram_of_isLimitDiagram_comp_ι isEdgeDeterminedSubcomplex_prR q₀ hq
        (fun r r₀ h₀ h₁ ↦ hedge r r₀ h₀ h₁)
  let : (prR.{u} : SSet.{u + 2}).Quasicategory := quasicategory_prR
  refine ⟨fun {K} _ d ↦ ?_, fun {K} _ q' hq' ↦ ?_⟩
  · obtain ⟨q₀, hd, hq₀, -⟩ := hExists d
    exact ⟨q₀, hd, hq₀⟩
  · have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 2}).obj K) := ‹FunctorToTypes.Small.{u} K›
    obtain ⟨q₀, hd, hq₀, hq₀S⟩ := hExists (simplicialLeftConeDiagram.app K ≫ q')
    exact isLimitDiagram_comp_ι_of_isLimitDiagram q₀ q' hd.symm hq₀ hq₀S hq'

end

end HigherToposTheory
