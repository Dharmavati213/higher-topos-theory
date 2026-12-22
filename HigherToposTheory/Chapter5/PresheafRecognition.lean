module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.YonedaColimitGeneration

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty

/-!
# Recognition of presheaf ∞-categories
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Two colimit cones on the same diagram have equivalent apexes. -/
theorem nonempty_iso_colimitConeApex {I C : SSet.{v}} [C.Quasicategory]
    {q r : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (hb : simplicialRightConeDiagram.app I ≫ q = simplicialRightConeDiagram.app I ≫ r) :
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
      SSet.HomotopyCategory.mk (colimitConeApex r)) :=
  isomorphic_colimitConeApex_of_same_base hq hr hb

/-- A fully faithful and essentially surjective functor is a categorical equivalence. -/
theorem categoricalEquivalences_of_isFullyFaithful {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful f)
    (h : (SSet.mapHomotopyCategory f).EssSurj) : categoricalEquivalences f :=
  SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hf, h⟩)

/-- The corestriction of a fully faithful functor to its essential image is an equivalence. -/
theorem categoricalEquivalences_toEssentialImage {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful f) :
    SSet.categoricalEquivalences (toEssentialImage f) :=
  (toEssentialImage_isCategoricalEquivalence f hf).categoricalEquivalences

/-- The essential image of a fully faithful functor which preserves small colimits is closed under
small colimits, if the source has small colimits. -/
theorem isStableUnderSmallColimits_essentialImageProperty {B C : SSet.{v}} [B.Quasicategory]
    [C.Quasicategory] {F : B ⟶ C} (hB : AdmitsSmallColimits.{u} B)
    (hF : PreservesSmallColimits.{u} F) (hff : SimplicialMap.IsFullyFaithful F) :
    IsStableUnderSmallColimits.{u} (essentialImageProperty F) := by
  intro K _ p c hp hc
  have hE := categoricalEquivalences_toEssentialImage hff
  obtain ⟨q, hq, hcolim⟩ := AdmitsColimitsIndexedBy.of_categoricalEquivalences
    (𝒦 := smallShapes.{u, v}) hE (fun {K} hK d ↦ @hB K hK d) ‹_› p
  have hι : PreservesColimitsIndexedBy (smallShapes.{u, v}) (essentialImageSubcategory F).ι :=
    (preservesColimitsIndexedBy_comp_iff hE _).1 fun {K} hK q hq ↦ by
      rw [toEssentialImage_ι]
      exact @hF K hK q hq
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex (hι ‹_› q hcolim) hc
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq).trans hp.symm))
  have hmem : ∀ x, essentialImageProperty F (HomotopyCategory.mk (c.app (op ⦋0⦌) x)) := by
    intro x
    rcases simplicialJoin_vertex_mem_range K Δ[0] x with ⟨k, rfl⟩ | ⟨y, rfl⟩
    · have h := ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) k
      exact (congrArg (fun z ↦ essentialImageProperty F (HomotopyCategory.mk z)) h).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).2)
    · have hy : c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) y) = colimitConeApex c :=
        congrArg (fun z ↦ (simplicialJoinInr K Δ[0] ≫ c).app (op ⦋0⦌) z) (stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)))
      rw [hy]
      exact (essentialImageProperty F).prop_of_iso e ((mem_fullSubcategory_obj_zero _ _).1
        (colimitConeApex q).2)
  exact ⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices _ _ hmem), by
    rw [← cancel_mono (essentialImageSubcategory F).ι, Category.assoc, Subcomplex.lift_ι, hp],
    Subcomplex.lift_ι _ _⟩

/-- **HTT Corollary 5.1.6.11**, the sufficient condition. -/
theorem categoricalEquivalences_presheafFunctor (A : SSet.{u}) {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] {F : PresheafAmbient.presheaves.{u, w} A ⟶ C}
    (hF : PreservesSmallColimits.{u} F)
    (hf : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ F))
    (hcompact : ∀ a, IsCompletelyCompact.{u}
      ((PresheafAmbient.yoneda.{u, w} A ≫ F).app (op ⦋0⦌) a))
    (hgen : MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u, w} A ≫ F)) :
    categoricalEquivalences F := by
  have hff := isFullyFaithful_presheafFunctor A F hF hf fun a ↦ hcompact _
  refine categoricalEquivalences_of_isFullyFaithful hff ⟨fun y ↦ ?_⟩
  have h := hgen (essentialImageProperty F) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨HomotopyCategory.mk ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) a), ⟨Iso.refl _⟩⟩)
    (isStableUnderSmallColimits_essentialImageProperty
      (fun {K} hK d ↦ admitsColimitsIndexedBy_presheaves A hK d) hF hff)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  refine (mem_fullSubcategory_obj_zero (essentialImageProperty F) y).1 ?_
  rw [h]
  trivial

end

end HigherToposTheory
