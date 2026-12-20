module

public import HigherToposTheory.Chapter4.ProductSections
public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter5.Presheaves

import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CartesianSectionColimits

/-!
# Sequential colimits in presheaves

The constant-family case of
[HTT Proposition 5.1.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=336)
(April 9, 2017, printed pp. 318–319) gives colimits and their pointwise
criterion in functor quasicategories, as in Corollary 5.1.2.3. The literal product projection,
its strict fibers and their evaluation square transport both parts of the
general Cartesian section theorem to the original functor diagrams.

For small-space values, the indexing simplicial set need only be
degreewise small in the value universe. In particular, sequential
colimits supply the presheaf input to the fully faithful enlargement in
the proof of Proposition 4.4.5.20.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (sectionSpace functionSpaceDiagramPoint)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open ParametrizedFatUndercategory

noncomputable section

variable {K S D : SSet.{u}}

private theorem productFiberColimits [D.Quasicategory]
    (q : K ⟶ (ihom S).obj D)
    (h : ∀ s : S _⦋0⦌, ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = q ≫ evalAtVertex s D ∧ IsColimitDiagram c)
    (s : S _⦋0⦌) :
    ∃ v : (simplicialUndercategory
      ((q ≫ (functorProductSectionIso S D).hom) ≫ strictFiberSectionEvaluation (snd D S) s)) _⦋0⦌,
      IsInfinityColimit _ v := by
  let p := snd D S
  let e : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅ D :=
    constantShapeVertexIso D (SSet.const s)
  let : InnerFibration p := (isCartesianFibration_productSnd D S).innerFibration
  let : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
  obtain ⟨c, hc, hcolim⟩ := h s
  have hr : simplicialRightConeDiagram.app K ≫ (c ≫ e.inv) =
      (q ≫ (functorProductSectionIso S D).hom) ≫ strictFiberSectionEvaluation p s := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, p, e,
      functorProductSectionIso_evaluation]
    exact hc
  refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c ≫ e.inv, hr⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hcolim

/-- Constant-family form of HTT Proposition 5.1.2.2(2). When all evaluated
diagrams admit colimits, a cone in the functor quasicategory is a colimit
diagram exactly when all of its evaluations are colimit diagrams. -/
theorem isColimitDiagram_functorSimplicialSet_iff [D.Quasicategory]
    (c : simplicialRightCone K ⟶ functorSimplicialSet S D)
    (h : ∀ s : S _⦋0⦌, ∃ c' : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c' =
        (simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex s D ∧ IsColimitDiagram c') :
    IsColimitDiagram c ↔ ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s D) := by
  change simplicialRightCone K ⟶ (ihom S).obj D at c
  let p := snd D S
  let e := functorProductSectionIso S D
  let hp := isCartesianFibration_productSnd D S
  let : InnerFibration p := hp.innerFibration
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  let : (sectionSpace p (𝟙 S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)))
  have hSection := hp.isColimitDiagram_sectionSpace_iff p (c ≫ e.hom) (by
    rw [← Category.assoc]
    exact productFiberColimits (simplicialRightConeDiagram.app K ≫ c) h)
  calc
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ e.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) c).symm
    _ ↔ ∀ s : S _⦋0⦌, IsColimitDiagram ((c ≫ e.hom) ≫ strictFiberSectionEvaluation p s) := hSection
    _ ↔ _ := forall_congr' fun s ↦ by
      let f : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅ D :=
        constantShapeVertexIso D (SSet.const s)
      let : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
      have he := isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso f.hom)
        ((c ≫ e.hom) ≫ strictFiberSectionEvaluation p s)
      have hEval : (((c ≫ e.hom) ≫ strictFiberSectionEvaluation p s) ≫ f.hom) =
          c ≫ evalAtVertex s D := by
        rw [Category.assoc c, Category.assoc c]
        exact congrArg (c ≫ ·) (functorProductSectionIso_evaluation (D := D) s)
      exact he.symm.trans (Iff.of_eq (congrArg (fun d : simplicialRightCone K ⟶ D ↦
        IsColimitDiagram d) hEval))

/-- If all evaluations of a diagram admit colimits, the original diagram in
the functor quasicategory admits a colimit. The cone restricts strictly to
the given diagram. -/
theorem exists_colimitDiagram_functorSimplicialSet [D.Quasicategory]
    (q : K ⟶ functorSimplicialSet S D)
    (h : ∀ s : S _⦋0⦌, ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = q ≫ evalAtVertex s D ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ functorSimplicialSet S D,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c := by
  change K ⟶ (ihom S).obj D at q
  change ∃ c : simplicialRightCone K ⟶ (ihom S).obj D,
    simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c
  let p := snd D S
  let e := functorProductSectionIso S D
  let hp := isCartesianFibration_productSnd D S
  let : InnerFibration p := hp.innerFibration
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  let : (sectionSpace p (𝟙 S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)))
  obtain ⟨c, hc, hcolim, _⟩ :=
    hp.exists_colimitDiagram_sectionSpace p (q ≫ e.hom) (productFiberColimits q h)
  exact ⟨c ≫ e.inv, by rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id],
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hcolim⟩

/-- Functors into small spaces admit all colimits of degreewise-small shape,
even if their domain is large. -/
theorem exists_colimitDiagram_functorSpaces {K S : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : K ⟶ functorSimplicialSet S spaces.{u}) :
    ∃ c : simplicialRightCone K ⟶ functorSimplicialSet S spaces.{u},
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c :=
  exists_colimitDiagram_functorSimplicialSet q
    (fun s ↦ exists_colimitDiagram_spaces (q ≫ evalAtVertex s spaces.{u}))

/-- Evaluation detects and preserves colimit cones of degreewise-small shape
in functor quasicategories with small-space values. -/
theorem isColimitDiagram_functorSpaces_iff {K S : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ functorSimplicialSet S spaces.{u}) :
    IsColimitDiagram c ↔ ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s spaces.{u}) :=
  isColimitDiagram_functorSimplicialSet_iff c
    (fun s ↦ exists_colimitDiagram_spaces (K := K) ((simplicialRightConeDiagram.app K ≫ c) ≫
      evalAtVertex s spaces.{u}))

/-- Each degree of the nerve of the lifted natural number order is small
in any universe, since a simplex is determined by its finite vertex list. -/
theorem small_nerve_uliftNat : FunctorToTypes.Small.{u} (nerve (ULift.{v} ℕ)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (ULift.{v} ℕ) n)
    apply small_of_injective.{u} (f := fun (x : ComposableArrows (ULift.{v} ℕ) n) (i : Fin (n + 1)) ↦
      (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

/-- Small-space-valued presheaves admit sequential colimits on any base in
the universe of the quasicategory of small spaces. -/
theorem exists_sequentialColimit_presheavesWith {C : SSet.{u + 1}}
    (q : nerve (ULift.{u + 1} ℕ) ⟶ presheavesWith.{u + 1, u + 1} spaces.{u} C) :
    ∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        presheavesWith.{u + 1, u + 1} spaces.{u} C,
      simplicialRightConeDiagram.app _ ≫ c = q ∧ IsColimitDiagram c := by
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := small_nerve_uliftNat
  exact exists_colimitDiagram_functorSpaces q

/-- Every original sequential diagram of Book presheaves on C extends to a
colimit diagram. The presheaves take values in spaces of the universe of C. -/
theorem exists_sequentialColimit_presheaves {C : SSet.{u}}
    (q : nerve (ULift.{u + 1} ℕ) ⟶ presheaves C) :
    ∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶ presheaves C,
      simplicialRightConeDiagram.app _ ≫ c = q ∧ IsColimitDiagram c := by
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := small_nerve_uliftNat
  exact exists_colimitDiagram_functorSpaces q

end

end HigherToposTheory
