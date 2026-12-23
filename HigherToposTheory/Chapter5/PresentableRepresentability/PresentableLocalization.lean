module

public import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.AdjunctionComposition
import all HigherToposTheory.Chapter5.PresentableRepresentability.PresheafRepresentability
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

/-- Simpson's accessible reflector, with the outer lift at the same
universe removed by the canonical simplicial isomorphism. -/
theorem hasPrintedPresheafLocalization_of_isPresentable
    {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C) :
    ∃ (A : SSet.{u}) (L : printedPresheaves A ⟶ C)
      (G : C ⟶ printedPresheaves A),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G := by
  obtain ⟨A, hA, L, G, hAdj, hG, κ, hκ, hCont⟩ :=
    IsPresentableQuasicategory.hasAccessiblePresheafLocalization.{u, u+1} hC
  let : A.Quasicategory := hA
  let e : PresheafAmbient.presheaves.{u,u+1} A ≅ printedPresheaves A :=
    uliftFunctorSelfIso _
  have he : categoricalEquivalences e.inv :=
    categoricalEquivalences.of_isIso e.inv
  obtain ⟨g, hge, hEg, _⟩ := categoricalEquivalences.exists_inverse_adjunctions he
  exact ⟨A, e.inv ≫ L, G ≫ g, isQuasicategoryLeftAdjoint_comp e.inv L g G hEg hAdj,
    fullyFaithful_comp G g hG (categoricalEquivalences.fullyFaithful hge)⟩

end
end HigherToposTheory.PresentableRepresentability
