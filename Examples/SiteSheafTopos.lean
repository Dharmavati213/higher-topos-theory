module

import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence

/-!
# Sheaves for the trivial topology

An instance of the conditional form of HTT Proposition 6.2.2.7 in
`HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos`.

For the trivial topology on a small ∞-category `C` (HTT Example 6.2.2.2), only the maximal sieves
cover, every presheaf is a sheaf, and the inclusion `Shv(C) ⊆ P(C)` is an isomorphism of simplicial
sets. Its inverse is a left exact left adjoint, so the hypothesis of
`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact` holds, and
`Shv(C)` is a topological localization of `P(C)` and an ∞-topos.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SiteSheafTopos

variable {C : SSet.{u}} [C.Quasicategory]

/-- For the trivial topology, the inclusion of the sheaves into the presheaves is an isomorphism. -/
theorem isIso_siteSheaves_trivial_ι :
    IsIso (siteSheaves (trivialInfinityGrothendieckTopology C)).ι := by
  rw [siteSheaves_eq_sheavesOnSite]
  exact GrothendieckSiteSheaves.isIso_sheavesOnSite_trivial_ι

/-- Sheafification for the trivial topology is left exact. -/
theorem isLeftExactSheafification_trivial :
    IsLeftExactSheafification (trivialInfinityGrothendieckTopology C) := by
  let J := trivialInfinityGrothendieckTopology C
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have := isIso_siteSheaves_trivial_ι (C := C)
  refine ⟨inv (siteSheaves J).ι, isQuasicategoryLeftAdjoint_trivial_section
    (trivialKanFibrations.of_isIso _) _ (IsIso.hom_inv_id _), ?_⟩
  exact isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- For the trivial topology, `Shv(C)` is a topological localization of `P(C)` and an ∞-topos. -/
theorem trivial_isTopologicalReflectiveSubcategory_and_isInfinityTopos :
    IsTopologicalReflectiveSubcategory.{u + 1, u}
        (siteSheafProperty (trivialInfinityGrothendieckTopology C)) ∧
      IsInfinityTopos.{u, u + 1}
        (siteSheaves (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact
    isLeftExactSheafification_trivial

end HigherToposTheory.Examples.SiteSheafTopos
