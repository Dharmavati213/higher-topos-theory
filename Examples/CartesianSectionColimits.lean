module

import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.CartesianSectionColimits
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# A section diagram over the walking arrow

The projection sends the three-object chain to the walking arrow by collapsing
its first edge. Its lower strict fiber has two objects and its upper strict
fiber has one. The diagram is the arrow between the two sections that choose
different lower objects. Evaluation at the two ends gives the walking arrow
in the lower fiber and the constant arrow in the upper fiber.
-/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

namespace CartesianSectionColimitsExamples

noncomputable section

private abbrev B := ULift.{0} (Fin 2)
private abbrev S := (Δ[1] : SSet.{0})
private abbrev X := nerve (Fin 3)

private def collapse : Fin 3 →o B where
  toFun x := ⟨if x = 2 then 1 else 0⟩
  monotone' := by decide

private def label : ULift.{0} (Fin 2 × Fin 2) →o Fin 3 where
  toFun x := if x.down.2 = 0 then x.down.1.castSucc else 2
  monotone' := by
    rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩
    change a ≤ c ∧ b ≤ d → (if b = 0 then a.castSucc else 2) ≤ (if d = 0 then c.castSucc else 2)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private def q : X ⟶ S :=
  nerveMap collapse.monotone.functor ≫ (stdSimplex.isoNerve 1).inv

private theorem cartesian : IsCartesianFibration q := by
  have h : collapse.monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    decide
  unfold q
  exact isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 h)
    (isCartesianFibration_of_isIso _)

private def familyMap : S ⊗ S ⟶ X := (prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap label.monotone.functor

private theorem familyMap_over : familyMap ≫ q = snd S S := by
  apply (cancel_mono (stdSimplex.isoNerve 1).hom).1
  change (familyMap ≫ (nerveMap collapse.monotone.functor ≫ (stdSimplex.isoNerve 1).inv)) ≫
    (stdSimplex.isoNerve 1).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change collapse (label ⟨(prodStdSimplex.objEquiv x j)⟩) = ⟨(prodStdSimplex.objEquiv x j).2⟩
  rcases hg : prodStdSimplex.objEquiv x j with ⟨k, s⟩
  fin_cases k <;> fin_cases s <;> rfl

private def diagramFamily : {f : S ⊗ S ⟶ X // f ≫ q = fst S S ≫ 𝟙 S} :=
  ⟨(β_ S S).hom ≫ familyMap, by
    rw [Category.assoc, familyMap_over, braiding_hom_snd, Category.comp_id]⟩

private def diagram : S ⟶ sectionSpace q (𝟙 S) :=
  (sectionSpaceHomEquiv q (𝟙 S) S).symm diagramFamily

private def vertex (j : Fin 2) : (Δ[0] : SSet.{0}) ⟶ S :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)

private abbrev ev (j : Fin 2) := strictFiberSectionEvaluation q (SSet.yonedaEquiv (vertex j))

private theorem evaluation_labels (i j : Fin 2) :
    (SSet.yonedaEquiv (vertex i ≫ diagram ≫ ev j ≫ pullback.fst q
      (SSet.const (SSet.yonedaEquiv (vertex j))))).obj 0 = label ⟨(i, j)⟩ := by
  have ht : SSet.const (SSet.yonedaEquiv (vertex j)) = vertex j := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hu : (sectionSpaceHomEquiv q (𝟙 S) S diagram).val = (β_ S S).hom ≫ familyMap := by
    exact congrArg Subtype.val ((sectionSpaceHomEquiv q (𝟙 S) S).apply_symm_apply diagramFamily)
  have hf := (sectionSpaceHomEquiv_comp_parameter q (𝟙 S) diagram (vertex i)).trans
    (congrArg ((S ◁ vertex i) ≫ ·) hu)
  have h : lift (vertex j) (𝟙 (Δ[0] : SSet.{0})) ≫ (S ◁ vertex i) ≫ (β_ S S).hom =
      lift (vertex i) (vertex j) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have he : (vertex i ≫ diagram) ≫ ev j ≫ pullback.fst q (SSet.const (SSet.yonedaEquiv (vertex j))) =
      lift (vertex i) (vertex j) ≫ familyMap := by
    calc
      _ = lift (SSet.const (SSet.yonedaEquiv (vertex j))) (𝟙 _) ≫
          (sectionSpaceHomEquiv q (𝟙 S) _ (vertex i ≫ diagram)).val :=
        comp_strictFiberSectionEvaluation_fst q _ _
      _ = _ := by
        rw [hf, ht]
        simpa only [Category.assoc] using congrArg (· ≫ familyMap) h
  rw [← Category.assoc (vertex i), he]
  rfl

private theorem hasFiberColimit (s : S _⦋0⦌) :
    ∃ v : (simplicialUndercategory (diagram ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ v := by
  let : InnerFibration q := cartesian.innerFibration
  let : (pullback q (SSet.const s : (Δ[0] : SSet.{0}) ⟶ S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q (SSet.const s))
  let p := diagram ≫ strictFiberSectionEvaluation q s
  obtain ⟨c, hc, hcolim⟩ := exists_isColimitDiagram_stdSimplex 1 p
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  refine ⟨v, (isInfinityColimit_iff_isColimitDiagram p v).2 ?_⟩
  simpa only [v, Equiv.apply_symm_apply] using hcolim

/-- The chosen cone extends the original nonconstant diagram. Its two literal
evaluations are colimit cones, and the original diagram vertices in those
cones recover the three different labels of the family. -/
theorem colimit_with_original_evaluations :
    ∃ c : simplicialRightCone S ⟶ sectionSpace q (𝟙 S),
      simplicialRightConeDiagram.app S ≫ c = diagram ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ ev 0) ∧ IsColimitDiagram (c ≫ ev 1) ∧
      (∀ i j : Fin 2, (SSet.yonedaEquiv
        (vertex i ≫ simplicialRightConeDiagram.app S ≫ c ≫ ev j ≫ pullback.fst q
          (SSet.const (SSet.yonedaEquiv (vertex j))))).obj 0 = label ⟨(i, j)⟩) := by
  obtain ⟨c, hc, hcolim, he⟩ := IsCartesianFibration.exists_colimitDiagram_sectionSpace
    q cartesian diagram hasFiberColimit
  refine ⟨c, hc, hcolim, he _, he _, fun i j ↦ ?_⟩
  have heq : vertex i ≫ simplicialRightConeDiagram.app S ≫ c ≫ ev j ≫ pullback.fst q
      (SSet.const (SSet.yonedaEquiv (vertex j))) =
        vertex i ≫ diagram ≫ ev j ≫ pullback.fst q (SSet.const (SSet.yonedaEquiv (vertex j))) :=
    congrArg (vertex i ≫ ·) ((reassoc_of% hc) _)
  exact (congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ X ↦ (SSet.yonedaEquiv f).obj 0) heq).trans
    (evaluation_labels i j)


private theorem identityCone_apex (d : simplicialRightCone S ⟶ S)
    (hd : simplicialRightConeDiagram.app S ≫ d = 𝟙 S) :
    simplicialRightConePoint.app S ≫ d = vertex 1 := by
  let t := (simplicialJoinStdIso.{0} 1 0).inv ≫ d
  have hl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ t = 𝟙 S := by
    rw [← simplicialJoinStdIso_inl, Category.assoc]
    exact ((simplicialJoinStdIso 1 0).hom_inv_id_assoc d).symm ▸ hd
  have ht : stdSimplex.map (stdSimplex.objEquiv (SSet.yonedaEquiv t)) = t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
  have h1 := congrArg (fun f : S ⟶ S ↦ SSet.yonedaEquiv f 1) hl
  rw [← ht, ← Functor.map_comp, SSet.yonedaEquiv_map] at h1
  change SSet.yonedaEquiv t 1 = 1 at h1
  have hle := stdSimplex.monotone_apply (SSet.yonedaEquiv t) (show (1 : Fin 3) ≤ 2 by decide)
  change SSet.yonedaEquiv t 1 ≤ SSet.yonedaEquiv t 2 at hle
  rw [h1] at hle
  have h2 : SSet.yonedaEquiv t 2 = 1 := (Fin.le_last _).antisymm hle
  have ha : simplicialRightConePoint.app S ≫ d =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ t := by
    rw [← simplicialJoinStdIso_inr, Category.assoc]
    exact congrArg (simplicialJoinInr S Δ[0] ≫ ·) ((simplicialJoinStdIso 1 0).hom_inv_id_assoc d).symm
  rw [ha, ← ht, ← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i
  fin_cases i
  exact congrArg Fin.val h2

/-- An explicit cone on the same diagram, obtained from a colimit cone on
the identity arrow, satisfies the pointwise criterion and has the two
specified apex labels in the original total space. -/
theorem colimit_with_original_apices :
    ∃ c : simplicialRightCone S ⟶ sectionSpace q (𝟙 S),
      simplicialRightConeDiagram.app S ≫ c = diagram ∧ IsColimitDiagram c ∧
        ∀ j : Fin 2, (SSet.yonedaEquiv (simplicialRightConePoint.app S ≫ c ≫ ev j ≫
          pullback.fst q (SSet.const (SSet.yonedaEquiv (vertex j))))).obj 0 = label ⟨(1, j)⟩ := by
  obtain ⟨d, hd, hcolim⟩ := exists_isColimitDiagram_stdSimplex 1 (𝟙 S)
  let c : simplicialRightCone S ⟶ sectionSpace q (𝟙 S) := d ≫ diagram
  have hc : simplicialRightConeDiagram.app S ≫ c = diagram := by
    change simplicialJoinInl S Δ[0] ≫ d ≫ diagram = diagram
    rw [← Category.assoc, hd, Category.id_comp]
  refine ⟨c, hc, ?_, fun j ↦ ?_⟩
  · apply (IsCartesianFibration.isColimitDiagram_sectionSpace_iff (K := S) q cartesian c (by
      rw [hc]
      exact hasFiberColimit)).2
    intro s
    let : InnerFibration q := cartesian.innerFibration
    let : (pullback q (SSet.const s : (Δ[0] : SSet.{0}) ⟶ S)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd q (SSet.const s))
    change IsColimitDiagram ((d ≫ diagram) ≫ strictFiberSectionEvaluation q s)
    rw [Category.assoc]
    exact isColimitDiagram_postcomp_stdSimplex _ 1 d hcolim
  · have hapex : simplicialRightConePoint.app S ≫ c ≫ ev j ≫
        pullback.fst q (SSet.const (SSet.yonedaEquiv (vertex j))) =
        vertex 1 ≫ diagram ≫ ev j ≫ pullback.fst q (SSet.const (SSet.yonedaEquiv (vertex j))) := by
      change simplicialJoinInr S Δ[0] ≫ (d ≫ diagram) ≫ _ = _
      simpa only [Category.assoc] using congrArg
        (· ≫ diagram ≫ ev j ≫ pullback.fst q (SSet.const (SSet.yonedaEquiv (vertex j))))
        (show simplicialJoinInr S Δ[0] ≫ d = vertex 1 from identityCone_apex d hd)
    exact (congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ X ↦ (SSet.yonedaEquiv f).obj 0) hapex).trans
      (evaluation_labels 1 j)

end

end CartesianSectionColimitsExamples
