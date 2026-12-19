import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter4.FatJoinFibres

/-!
Examples for the fat join over `Δ¹`: HTT Definition 4.2.1.1, the remark after it and the
paragraph on p. 240 (hub issue #2612).

* The fibre of `Δ⁰ ⋄ Δ⁰ ⟶ Δ¹` over either vertex is a point.
* The fibre of `X ⋄ ∅ ⟶ Δ¹` over `1` is empty, for every `X`.
* Uniqueness on the cylinder: a map `X × Y × Δ¹ ⟶ X ⋆ Y` over `Δ¹` that is `X ⟶ X ⋆ Y` at time
  `0` and `Y ⟶ X ⋆ Y` at time `1` is `fatJoinCylinderComparison X Y`. It extends over `X ⋄ Y`,
  and the extension is the comparison.
* Invariance with the printed hypotheses: for the nerve `J` of the walking isomorphism, the
  maps `J ⟶ Δ⁰` and `Δ⁰ ⟶ J` are categorical equivalences in the sense of Definition 1.1.5.14
  (HTT Remark 2.3.4.6), so `J ⋄ Δ⁰ ⟶ Δ⁰ ⋄ J` is one too.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinFibresTests

noncomputable section

-- The fibre of `Δ⁰ ⋄ Δ⁰` over `0` is a point.
example : IsTerminal
    (pullback (fatJoinProjection (Δ[0] : SSet.{u}) Δ[0]) (stdSimplex.δ (1 : Fin 2))) :=
  stdSimplex.isTerminalObj₀.ofIso
    (isPullback_fatJoinInl_projection (Δ[0] : SSet.{u}) Δ[0]).isoPullback

-- The fibre of `Δ⁰ ⋄ Δ⁰` over `1` is a point.
example : IsTerminal
    (pullback (fatJoinProjection (Δ[0] : SSet.{u}) Δ[0]) (stdSimplex.δ (0 : Fin 2))) :=
  stdSimplex.isTerminalObj₀.ofIso
    (isPullback_fatJoinInr_projection (Δ[0] : SSet.{u}) Δ[0]).isoPullback

-- With an empty second factor, nothing lies over `1`.
example (X : SSet.{u}) : IsInitial
    (pullback (fatJoinProjection X (⊥_ SSet.{u})) (stdSimplex.δ (0 : Fin 2))) :=
  initialIsInitial.ofIso (isPullback_fatJoinInr_projection X _).isoPullback

-- Uniqueness on the cylinder. A cylinder map over `Δ¹` with the two end conditions extends to
-- `X ⋄ Y` by the identity on `X` and on `Y`; the extension is the comparison, so the cylinder
-- map is the cylinder comparison.
example {X Y : SSet.{u}} (c : (X ⊗ Y) ⊗ Δ[1] ⟶ simplicialJoin X Y)
    (h₀ : SSet.ι₀ ≫ c = fst X Y ≫ simplicialJoinInl X Y)
    (h₁ : SSet.ι₁ ≫ c = snd X Y ≫ simplicialJoinInr X Y)
    (hc : c ≫ simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from X ×ₘ stdSimplex.isTerminalObj₀.from Y) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = snd _ _) :
    c = fatJoinCylinderComparison X Y := by
  have hp : fatJoin.desc (simplicialJoinInl X Y) c (simplicialJoinInr X Y) h₀ h₁ ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from X ×ₘ stdSimplex.isTerminalObj₀.from Y) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
        fatJoinProjection X Y := by
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc_assoc, ← fatJoinInl_comparison_assoc,
        fatJoinComparison_comp_projection]
    · rw [fatJoin.cylinder_desc_assoc, hc, fatJoinCylinder_projection]
    · rw [fatJoin.inr_desc_assoc, ← fatJoinInr_comparison_assoc,
        fatJoinComparison_comp_projection]
  have h := congrArg (fatJoinCylinder X Y ≫ ·)
    (eq_fatJoinComparison (fatJoin.inl_desc _ _ _ _ _) (fatJoin.inr_desc _ _ _ _ _) hp)
  simpa only [fatJoin.cylinder_desc, fatJoinCylinder_comparison] using h

-- Invariance with the printed hypotheses, for the two equivalences of HTT Remark 2.3.4.6
-- between the nerve of the walking isomorphism and a point.
example : SimplicialMap.IsCategoricalEquivalence
    (fatJoin.map (stdSimplex.isTerminalObj₀.from (nerve WalkingIso.{u}))
      (SSet.const (nerveEquiv.symm WalkingIso.zero) : Δ[0] ⟶ nerve WalkingIso.{u})) :=
  isCategoricalEquivalence_fatJoin_map_of_isCategoricalEquivalence
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).1
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).2

end

end FatJoinFibresTests
