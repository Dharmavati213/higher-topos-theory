import HigherToposTheory

/-!
Root-import regressions for HTT Proposition 4.2.1.2 for arbitrary simplicial sets and for
HTT Corollary 4.2.1.3 (hub issue #2017). Run with
`lake env lean -DwarningAsError=true tests/FatJoinGeneral.lean` after building the Book.

* Neither factor need be a standard simplex: `∂Δ¹ ⋄ Λ²₁ ⟶ ∂Δ¹ ⋆ Δ²` is a categorical equivalence,
  by the comparison at `(∂Δ¹, Λ²₁)` and Corollary 4.2.1.3 at the inner horn inclusion.
* The comparison lies over `Δ¹`: at `Δ⁰ ⋄ Δ⁰` this sends the cylinder edge to the nondegenerate
  edge of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`.
* The boundary `∂Δ⁰` is empty, so the comparison with it on either side is an isomorphism.
* The fat join with `Δ¹` sends the pushout `Λ²₁ = Δ¹ ⨿_{Δ⁰} Δ¹` to a pushout, on either side.
* Fat joins of boundary and horn inclusions are monomorphisms, by instance search.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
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

-- The comparison lies over `Δ¹`. At `Δ⁰ ⋄ Δ⁰` the projection to `Δ⁰ ⋆ Δ⁰` is the identity, so
-- the comparison sends the cylinder edge to the nondegenerate edge of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`.
example : lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _))
      (𝟙 (Δ[1] : SSet.{u})) ≫ fatJoinCylinder Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = 𝟙 Δ[1] := by
  have hid : simplicialJoinBifunctor.{u}.map (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ×ₘ
      stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) = 𝟙 _ := by
    rw [show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact simplicialJoinBifunctor.map_id _
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom
  have h : fatJoinComparison Δ[0] Δ[0] ≫ e = fatJoinProjection Δ[0] Δ[0] :=
    (congrArg (fatJoinComparison Δ[0] Δ[0] ≫ ·) (Category.id_comp e).symm).trans
      ((congrArg (fatJoinComparison Δ[0] Δ[0] ≫ · ≫ e) hid).symm.trans
        (fatJoinComparison_comp_projection Δ[0] Δ[0]))
  rw [h, fatJoinCylinder_projection, CartesianMonoidalCategory.lift_snd]

/-- The boundary `∂Δ⁰` has no simplices. -/
def boundaryZeroIsInitial : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

-- With the empty `∂Δ⁰` as either factor the comparison is an isomorphism.
example : IsIso (fatJoinComparison (∂Δ[0] : SSet.{u}) Λ[2, 1]) :=
  isIso_fatJoinComparison_of_isInitial_left boundaryZeroIsInitial _

example : IsIso (fatJoinComparison (Λ[2, 1] : SSet.{u}) ∂Δ[0]) :=
  isIso_fatJoinComparison_of_isInitial_right boundaryZeroIsInitial _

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

end

end FatJoinGeneralTests
