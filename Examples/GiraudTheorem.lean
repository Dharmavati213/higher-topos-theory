module

import HigherToposTheory.Chapter6.GiraudTheorem
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.PresheafGiraudUniversality

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

/-! HTT Proposition 6.1.5.3 and Theorem 6.1.0.6 (3) ⇒ (1) for presheaves on the walking arrow
`Δ[1]`, with presheaf values and smallness at universe `0` and the ambient simplicial universe `2`,
larger than `1`. The four Giraud axioms are supplied by the Book's results on presheaves, and
presentability is HTT Definition 5.5.0.1. The same presheaf category is also checked in the
Ind-presentation form, and spaces are compared in both forms at universe `1`. -/

namespace HigherToposTheory.Examples.GiraudTheorem

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev X : SSet.{2} := PresheafAmbient.presheaves.{0, 2} A

private instance : X.Quasicategory :=
  (quasicategory_ulift_iff (printedPresheaves A)).2 (functorSimplicialSet_quasicategory _ _)

private theorem presentable : IsPresentableQuasicategory.{0, 2} X :=
  isPresentableQuasicategory_printedPresheaves_ulift A

/-- The Giraud axioms of `P(Δ[1])` in the ambient universe `2` give an ∞-topos. -/
example : IsInfinityTopos.{0, 2} X :=
  isInfinityTopos_of_giraudAxioms presentable (PresheafAmbient.hasSmallUniversalColimits A)
    (PresheafAmbient.hasDisjointCoproducts A) (PresheafAmbient.isEffectiveGroupoid A)

/-- The presentation of HTT Proposition 6.1.5.3 for `P(Δ[1])`: a small site with finite limits and
an accessible left exact localization onto `X` with a fully faithful right adjoint. -/
example : ∃ (C : SSet.{0}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
    ∃ (L : PresheafAmbient.presheaves.{0, 2} C ⟶ X) (G : X ⟶ PresheafAmbient.presheaves.{0, 2} C),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
        ∃ τ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ G) τ :=
  exists_finiteLimitPresheafLocalization_of_giraudAxioms presentable
    (PresheafAmbient.hasSmallUniversalColimits A) (PresheafAmbient.hasDisjointCoproducts A)
    (PresheafAmbient.isEffectiveGroupoid A)

/-- In the ambient universe `2`, presentability of `P(Δ[1])` gives an equivalence with a literal
`Ind_κ` of a small quasicategory. -/
example : IsIndPresentableQuasicategory.{0, 2} X :=
  presentable.isIndPresentableQuasicategory

/-- At the native universe, the space ∞-category is presentable in both forms. -/
example : IsIndPresentableQuasicategory.{0, 0} spaces.{0} :=
  isIndPresentableQuasicategory_iff_isPresentableQuasicategory.2 isPresentableQuasicategory_spaces

end

end HigherToposTheory.Examples.GiraudTheorem
