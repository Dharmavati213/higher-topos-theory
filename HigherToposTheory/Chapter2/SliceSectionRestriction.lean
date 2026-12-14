/-
The function-space point calculation follows LeanFormalizations/Quasicategories/SectionSpaceRestriction.lean
at ef41125e018cd5ba13a5779955f73d09c939f747.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Restriction of simplicial section spaces

[HTT Lemma 2.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=98)
uses the restriction whose target is the actual section space of the two
base changes. The comparison with restriction of the source shape retains the
original pullback projections and identifies the same parametrized families.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {S S' X Y : SSet.{u}} (i : S' ⟶ S) (p : X ⟶ S) (q : Y ⟶ S)

private theorem sectionDiagramPoint_post {A B C : SSet.{u}} (a : A ⟶ B) (f : B ⟶ C) :
    functionSpaceDiagramPoint a ≫ (ihom A).map f = functionSpaceDiagramPoint (a ≫ f) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_post a f)

private theorem isPullback_sectionSpaceSliceBaseChange :
    IsPullback
      (pullback.fst ((ihom (pullback p i)).map (pullback.snd q i))
        (functionSpaceDiagramPoint (pullback.snd p i)) ≫ (ihom (pullback p i)).map (pullback.fst q i))
      (pullback.snd ((ihom (pullback p i)).map (pullback.snd q i))
        (functionSpaceDiagramPoint (pullback.snd p i)))
      ((ihom (pullback p i)).map q)
      (functionSpaceDiagramPoint (pullback.fst p i ≫ p)) := by
  let F := ihom (pullback p i)
  have hBase := F.map_isPullback (IsPullback.of_hasPullback q i)
  have hSection := IsPullback.of_hasPullback (F.map (pullback.snd q i))
    (functionSpaceDiagramPoint (pullback.snd p i))
  have h := hSection.paste_horiz hBase
  rw [sectionDiagramPoint_post, ← pullback.condition (f := p) (g := i)] at h
  exact h

/-- Maps over `S'` between the two pullbacks identify with maps over `S` from
    the pulled-back source. -/
def sectionSpaceSliceBaseChangeIso :
    sectionSpace (pullback.snd q i) (pullback.snd p i) ≅
      sectionSpace q (pullback.fst p i ≫ p) :=
  (isPullback_sectionSpaceSliceBaseChange i p q).isoPullback

/-- Forgetting the base change postcomposes the function-space coordinate by
    the original projection to `Y`. -/
@[reassoc]
theorem sectionSpaceSliceBaseChangeIso_hom_fst :
    (sectionSpaceSliceBaseChangeIso i p q).hom ≫
        pullback.fst ((ihom (pullback p i)).map q)
          (functionSpaceDiagramPoint (pullback.fst p i ≫ p)) =
      pullback.fst ((ihom (pullback p i)).map (pullback.snd q i))
        (functionSpaceDiagramPoint (pullback.snd p i)) ≫ (ihom (pullback p i)).map (pullback.fst q i) :=
  (isPullback_sectionSpaceSliceBaseChange i p q).isoPullback_hom_fst

/-- Forgetting the base change retains the diagram point coordinate. -/
@[reassoc]
theorem sectionSpaceSliceBaseChangeIso_hom_snd :
    (sectionSpaceSliceBaseChangeIso i p q).hom ≫
        pullback.snd ((ihom (pullback p i)).map q)
          (functionSpaceDiagramPoint (pullback.fst p i ≫ p)) =
      pullback.snd ((ihom (pullback p i)).map (pullback.snd q i))
        (functionSpaceDiagramPoint (pullback.snd p i)) :=
  (isPullback_sectionSpaceSliceBaseChange i p q).isoPullback_hom_snd

/-- The original restriction of simplicial mapping spaces to the pulled-back slice. -/
def sectionSpaceSliceRestriction :
    sectionSpace q p ⟶ sectionSpace (pullback.snd q i) (pullback.snd p i) :=
  sectionSpaceRestriction (pullback.fst p i) q p ≫ (sectionSpaceSliceBaseChangeIso i p q).inv

/-- Under the simplicial family description, restriction precomposes by the
    pulled-back source and lifts to the actual pulled-back target. -/
theorem sectionSpaceSliceRestriction_family_fst {K : SSet.{u}} (h : K ⟶ sectionSpace q p) :
    (sectionSpaceHomEquiv (pullback.snd q i) (pullback.snd p i) K
        (h ≫ sectionSpaceSliceRestriction i p q)).val ≫ pullback.fst q i =
      pullback.fst p i ▷ K ≫ (sectionSpaceHomEquiv q p K h).val := by
  let e := sectionSpaceSliceBaseChangeIso i p q
  let k := h ≫ sectionSpaceSliceRestriction i p q
  have hk : k ≫ e.hom = h ≫ sectionSpaceRestriction (pullback.fst p i) q p := by
    simp only [k, e, sectionSpaceSliceRestriction, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hl : (sectionSpaceHomEquiv (pullback.snd q i) (pullback.snd p i) K k).val ≫ pullback.fst q i =
      (sectionSpaceHomEquiv q (pullback.fst p i ≫ p) K (k ≫ e.hom)).val := by
    change uncurry (k ≫ pullback.fst _ _) ≫ pullback.fst q i =
      uncurry ((k ≫ e.hom) ≫ pullback.fst _ _)
    rw [Category.assoc k e.hom, show e.hom ≫ _ = _ from
      sectionSpaceSliceBaseChangeIso_hom_fst i p q, ← Category.assoc, uncurry_natural_right]
  change (sectionSpaceHomEquiv _ _ K k).val ≫ _ = _
  rw [hl, hk, sectionSpaceHomEquiv_comp_restriction]

/-- The second projection of the restricted family gives its original base map. -/
theorem sectionSpaceSliceRestriction_family_snd {K : SSet.{u}} (h : K ⟶ sectionSpace q p) :
    (sectionSpaceHomEquiv (pullback.snd q i) (pullback.snd p i) K
        (h ≫ sectionSpaceSliceRestriction i p q)).val ≫ pullback.snd q i =
      CartesianMonoidalCategory.fst (pullback p i) K ≫ pullback.snd p i :=
  (sectionSpaceHomEquiv (pullback.snd q i) (pullback.snd p i) K
    (h ≫ sectionSpaceSliceRestriction i p q)).property

/-- Restriction along an inclusion of bases is a right fibration on the actual
    mapping spaces when the target is a right fibration. -/
theorem sectionSpaceSliceRestriction_rightFibrations [Mono i] (hq : rightFibrations q) :
    rightFibrations (sectionSpaceSliceRestriction i p q) := by
  let j := pullback.fst p i
  let comparison := Functor.PullbackObjObj.ofHasPullback internalHom j q
  obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction j q p comparison
  exact rightFibrations.comp_mem _ _
    (rightFibrations.of_isPullback h (rightFibrations_internalHomComparison hq comparison))
    (rlp_of_isIso _ _)

/-- HTT Lemma 2.2.3.4. The original restriction of simplicial mapping spaces
    along a monomorphism of bases is a Kan fibration. -/
theorem sectionSpaceSliceRestriction_fibration [Mono i] (hq : rightFibrations q) :
    Fibration (sectionSpaceSliceRestriction i p q) := by
  have hq' : rightFibrations (pullback.snd q i) := rightFibrations.pullback_snd q i hq
  let : (sectionSpace (pullback.snd q i) (pullback.snd p i)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration (pullback.snd q i) hq' (pullback.snd p i)
  exact fibration_of_rightFibrations_of_kanComplex _
    (sectionSpaceSliceRestriction_rightFibrations i p q hq)

end

end HigherToposTheory
