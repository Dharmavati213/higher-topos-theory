module

import HigherToposTheory.Chapter6.CartesianSectionRelativeColimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-! The identity of a right cone `K ⋆ Δ⁰` over a quasicategory `K` is a section of the identity
fibration, and every diagram is a relative colimit over a trivial Kan fibration. The unwinding
step of HTT Lemma 6.3.3.6 (`isPRelativeColimitDiagram_coneSection_iff`) therefore shows that
`Map_{K▷}(∞, ∞) ⟶ Map_{Fun(K, K▷)}(ι, δ ∞)` is a homotopy equivalence, where `ι : K ⟶ K▷` is the
cone inclusion. The identity cone is not a colimit diagram in general (for `K = Δ⁰` the colimit
of the vertex `0` of `Δ¹` is `0`, not the cone point `1`), so this uses the computation of the
base fibers of `(K▷)_{id/}`: trivial over the cone point and empty over the vertices of `K`. -/

open CategoryTheory Limits MorphismProperty
open HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

example {K : SSet.{u}} [K.Quasicategory] :
    letI : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    letI := quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (colimitMappingSpaceComposition (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})))
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})))) := by
  let : SSet.InnerFibration (𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))) :=
    ⟨SSet.innerFibrations.id_mem _⟩
  have h : IsPRelativeColimitDiagram (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})))
      (𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))) := by
    apply isRelativeColimitDiagram_of_trivialKanFibrations
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isIso _ _
  exact (@isPRelativeColimitDiagram_coneSection_iff K _ _
    (@quasicategory_simplicialJoin K _ _ (quasicategory_stdSimplex 0)) (𝟙 _) _ (𝟙 _)
    (Category.id_comp _)).1 h _ rfl
