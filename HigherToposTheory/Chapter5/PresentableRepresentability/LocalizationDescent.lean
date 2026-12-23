module

import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalObjectUnit
import all HigherToposTheory.Chapter5.PresentableRepresentability.EquivalentRepresentatives
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalizationLimits
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev V₁ := SSet.uliftFunctor.{u+2,u+1}

/-- A representation of the composite with the actual localization
descends to a representation by the image of the same original vertex. -/
theorem represented_of_localizationComposite_direct {P C : SSet.{u+1}}
    [P.Quasicategory] [C.Quasicategory] {L : P ⟶ C} {G : C ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {F : C.op ⟶ spaces.{u}} (hF : IsRepresented (SSet.opFunctor.map L ≫ F)) :
    IsRepresented F := by
  obtain ⟨x, hx⟩ := hF
  let f := SSet.opFunctor.map L
  let g := SSet.opFunctor.map G
  let r := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : P.op _⦋0⦌)
  have hInv : InvertsLocalizationEdges (V₁.map f) r :=
    invertsLocalizationEdges_of_homotopic
      (inverts_precomposition (V₁.map f) (V₁.map F ≫ spacesValueUniverseLift)) (by
        simpa only [Functor.map_comp, Category.assoc] using hx)
  have hLocal := local_of_printedRepresentedInverts L x hInv
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  have hUnit := isIso_unit_of_local η hη hG x hLocal
  have hVertex := printedCovariantYonedaRestriction_homotopic_of_edge (η.component x) hUnit
  let : C.op.Quasicategory := quasicategory_op
  let : P.op.Quasicategory := quasicategory_op
  have hff : SimplicialMap.IsFullyFaithful g :=
    (SimplicialMap.isFullyFaithful_iff_geometric _).2 (isIso_op_enrichedMap hG)
  have hRead := fullyFaithful_covariantYonedaRestriction g hff
    (SSet.opObjEquiv.symm (L.app (op ⦋0⦌) x) : C.op _⦋0⦌)
  have hRes := localization_restrict_representedClassifier hAdj hG F hx
  exact ⟨L.app (op ⦋0⦌) x, hRes.trans ((hVertex.comp_left (V₁.map g)).trans hRead.symm)⟩

end
end HigherToposTheory.PresentableRepresentability
