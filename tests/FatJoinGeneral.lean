import HigherToposTheory

/-!
Root-import regressions for HTT Proposition 4.2.1.2 for arbitrary simplicial sets and for
HTT Corollary 4.2.1.3 (hub issue #2017). Run with
`lake env lean -DwarningAsError=true tests/FatJoinGeneral.lean` after building the Book.

* Neither factor need be a standard simplex: `∂Δ¹ ⋄ Λ²₁ ⟶ ∂Δ¹ ⋆ Δ²` is a categorical equivalence,
  by the comparison at `(∂Δ¹, Λ²₁)` and Corollary 4.2.1.3 at the inner horn inclusion.
* With an empty factor the comparison is an isomorphism.
* The fat join with `Δ¹` sends the pushout `Λ²₁ = Δ¹ ⨿_{Δ⁰} Δ¹` to a pushout, on either side.
* Fat joins of boundary and horn inclusions are monomorphisms, by instance search.
* The hypotheses of the induction principle hold for the comparison with `Δ¹` fixed on the right.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinGeneralTests

noncomputable section

/-- The inner horn inclusion `Λ²₁ ⊆ Δ²` is a categorical equivalence. -/
theorem categoricalEquivalences_horn_ι : categoricalEquivalences (horn.{u} 2 1).ι :=
  innerAnodyneExtensions.categoricalEquivalence
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))

-- `∂Δ¹ ⋄ Λ²₁ ⟶ ∂Δ¹ ⋆ Λ²₁ ⟶ ∂Δ¹ ⋆ Δ²`: neither factor is a standard simplex.
example : categoricalEquivalences (fatJoinComparison (∂Δ[1] : SSet.{u}) Λ[2, 1] ≫
    simplicialJoinBifunctor.map (𝟙 (∂Δ[1] : SSet.{u}) ×ₘ (horn.{u} 2 1).ι)) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatJoinComparison _ _)
    (categoricalEquivalences_simplicialJoin_map (categoricalEquivalences.id_mem _)
      categoricalEquivalences_horn_ι)

-- Corollary 4.2.1.3 in the sense of Definition 1.1.5.14, joining the horn with a point.
example : SimplicialMap.IsCategoricalEquivalence
    (simplicialJoinBifunctor.map ((horn.{u} 2 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
  isCategoricalEquivalence_simplicialJoin_map categoricalEquivalences_horn_ι
    (categoricalEquivalences.id_mem _)

-- With an empty factor the comparison is an isomorphism.
example : IsIso (fatJoinComparison (⊥_ SSet.{u}) Δ[1]) :=
  isIso_fatJoinComparison_of_isInitial_left (initialIsInitial (C := SSet.{u})) _

example : IsIso (fatJoinComparison (Δ[1] : SSet.{u}) (⊥_ SSet.{u})) :=
  isIso_fatJoinComparison_of_isInitial_right (initialIsInitial (C := SSet.{u})) _

-- `Λ²₁` is glued from two edges at the vertex `1`; the fat join with `Δ¹` keeps the pushout.
example : IsPushout (fatJoin.map (stdSimplex.{u}.δ (0 : Fin 2)) (𝟙 (Δ[1] : SSet.{u})))
    (fatJoin.map (stdSimplex.{u}.δ (1 : Fin 2)) (𝟙 (Δ[1] : SSet.{u})))
    (fatJoin.map horn₂₁.ι₀₁ (𝟙 _)) (fatJoin.map horn₂₁.ι₁₂ (𝟙 _)) :=
  horn₂₁.isPushout.map (fatJoinFixedRight Δ[1])

example : IsPushout (fatJoin.map (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.{u}.δ (0 : Fin 2)))
    (fatJoin.map (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.{u}.δ (1 : Fin 2)))
    (fatJoin.map (𝟙 _) horn₂₁.ι₀₁) (fatJoin.map (𝟙 _) horn₂₁.ι₁₂) :=
  horn₂₁.isPushout.map (fatJoinFixedLeft Δ[1])

-- Fat joins of monomorphisms are monomorphisms, found by instance search.
example : Mono (fatJoin.map (boundary.{u} 1).ι (boundary.{u} 2).ι) := inferInstance

example : Mono (fatJoin.map (horn.{u} 2 1).ι (𝟙 (Δ[0] : SSet.{u}))) := inferInstance

-- The hypotheses of the induction principle hold for the comparison with `Δ¹` fixed on the right.
example (X : SSet.{u}) : categoricalEquivalences (fatJoinComparison X Δ[1]) :=
  let := simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan (Δ[1] : SSet.{u})
  let := simplicialJoinFixedRight_preservesConnectedColimits ℕ (Δ[1] : SSet.{u})
  let (I : Type u) :=
    simplicialJoinFixedRight_preservesConnectedColimits (WidePushoutShape I) (Δ[1] : SSet.{u})
  categoricalEquivalences_app_of_stdSimplex (fatJoinComparisonFixedRight Δ[1])
    (fun k ↦ mono_fatJoin_map (boundary.{u} k).ι (𝟙 _))
    (fun k ↦ LeanFormalizations.Quasicategories.simplicialJoin_map_mono (boundary.{u} k).ι (𝟙 _))
    (fun _ hE ↦ have := isIso_fatJoinComparison_of_isInitial_left hE Δ[1]
      MorphismProperty.of_isIso _ (fatJoinComparison _ _))
    (fun m ↦ categoricalEquivalences_fatJoinComparison_stdSimplex m 1) X

end

end FatJoinGeneralTests
