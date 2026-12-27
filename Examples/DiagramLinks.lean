module

import HigherToposTheory.Chapter5.DiagramLinks
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-! Universal arrows over the walking arrow. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

namespace Examples.DiagramLinks

/-- The family lies over the whole walking arrow, including its nonidentity edge. -/
theorem exists_universalArrowFamily_walkingArrow :
    let I : SSet.{0} := Δ[1]
    ∃ k : I ⟶ arrowsFrom (𝟙 I), k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I ∧
      (∀ a : I _⦋0⦌, IsFiberFinal (arrowsFromTarget (𝟙 I)) (k.app (op ⦋0⦌) a)) ∧
      ∀ a : I _⦋0⦌, Nonempty (HomotopyCategory.mk
        ((k ≫ pullback.snd (arrowEndpoint I 0) (𝟙 I)).app (op ⦋0⦌) a) ≅ HomotopyCategory.mk a) := by
  let I : SSet.{0} := Δ[1]
  let : I.Quasicategory := quasicategory_stdSimplex 1
  have hFinal (a : I _⦋0⦌) :
      ∃ z : (relativeLink (𝟙 I) (SSet.const a : Δ[0] ⟶ I)) _⦋0⦌,
        (linkProjection (𝟙 I) (SSet.const a)).app (op ⦋0⦌) z = a ∧
        LeanFormalizations.Quasicategories.IsFinal _ z := by
    let y : (Δ[0] : SSet.{0}) ⟶ I := SSet.const a
    let p := simplicialOvercategoryProjection y
    let e := asIso (pullback.fst p (𝟙 I))
    let z := overcategoryVertex (Edge.id a)
    refine ⟨e.inv.app (op ⦋0⦌) z, ?_, (isFinal_overcategoryVertex_id a).map_iso e.symm⟩
    have hproj : (e.inv ≫ pullback.snd p (𝟙 I)) = p := by
      rw [← Category.comp_id (pullback.snd p (𝟙 I)), ← pullback.condition, ← Category.assoc]
      change (e.inv ≫ e.hom) ≫ p = p
      rw [e.inv_hom_id, Category.id_comp]
    change (e.inv ≫ pullback.snd p (𝟙 I)).app (op ⦋0⦌) z = a
    rw [hproj]
    exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id a)
  obtain ⟨k, hk, hu⟩ := exists_arrowFamily_of_finalRelativeLinks (𝟙 I) (𝟙 I) (fun a ↦ by
    obtain ⟨z, _, h⟩ := hFinal a
    exact ⟨z, h⟩)
  refine ⟨k, hk, hu, fun a ↦ ?_⟩
  have ht : (arrowsFromTarget (𝟙 I)).app (op ⦋0⦌) (k.app (op ⦋0⦌) a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋0⦌)) a
  obtain ⟨z, hz, h⟩ := hFinal a
  obtain ⟨e⟩ := nonempty_iso_arrowSource_of_finalRelativeLink (𝟙 I) ht (hu a) h
  exact ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk hz)⟩

/-- Both stages of the universal family over the walking arrow have final thin
comma vertices mapping to the actual selected arrows. -/
theorem exists_thinFinalArrowFamily_walkingArrow :
    let I : SSet.{0} := Δ[1]
    ∃ k : I ⟶ arrowsFrom (𝟙 I),
      k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I ∧
      ∀ (a : I _⦋0⦌)
        (h : (arrowsFromTarget (𝟙 I)).app (op ⦋0⦌) (k.app (op ⦋0⦌) a) = a),
        ∃ z : (relativeLink (𝟙 I) (SSet.const a : Δ[0] ⟶ I)) _⦋0⦌, IsFinal _ z ∧
          (relativeLinkToArrowsFromFiber (𝟙 I) (SSet.const a)).app (op ⦋0⦌) z =
            strictFiberVertex (arrowsFromTarget (𝟙 I)) (k.app (op ⦋0⦌) a) h := by
  intro I
  let : I.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨k, hk, hf, _⟩ := exists_universalArrowFamily_walkingArrow
  refine ⟨k, hk, fun a h ↦ exists_finalRelativeLink_preimage (𝟙 I) a ?_ _ h (hf a)⟩
  let P (b : (Δ[0] : SSet.{0}) ⟶ I) :=
    Function.Surjective ((overcategoryToFixedTargetArrowFiber b).app (op ⦋0⦌))
  exact (congrArg P (SSet.yonedaEquiv_symm_zero a)).mp
    (surjective_overcategoryToFixedTargetArrowFiber_vertex a)

end Examples.DiagramLinks
