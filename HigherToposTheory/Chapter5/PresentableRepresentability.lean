module

public import HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
public import HigherToposTheory.Chapter5.PresentableSmallLimits
import all HigherToposTheory.Chapter5.PresentableRepresentability.PresentableLocalization
import all HigherToposTheory.Chapter5.PresentableRepresentability.PresheafRepresentability
import all HigherToposTheory.Chapter5.PresentableRepresentability.OppositeYonedaModel
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveValueLift

/-!
# Representability on a presentable quasicategory

[HTT Proposition 5.5.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=481)
(April 9, 2017, printed p. 463).
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private theorem printedOppositeYonedaCoherence : PrintedOppositeYonedaCoherence.{u} :=
  printedOppositeYonedaCoherence_of_strictModel
    (strictModelRepresentableValueLift_of_nerve strictNerveValueLiftCoherence)

/-- HTT Proposition 5.5.2.2. A presheaf on a presentable
quasicategory is representable exactly when it preserves small limits. -/
theorem representable_iff_preservesSmallLimits {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C) (F : C.op ⟶ spaces.{u}) :
    IsRepresented F ↔ PreservesSmallLimits F := by
  obtain ⟨A, L, G, hAdj, hG⟩ := hasPrintedPresheafLocalization_of_isPresentable hC
  exact representable_iff_preservesSmallLimits_of_presheafLocalization_direct A hAdj hG
    printedOppositeYonedaCoherence F

end
end HigherToposTheory.PresentableRepresentability
