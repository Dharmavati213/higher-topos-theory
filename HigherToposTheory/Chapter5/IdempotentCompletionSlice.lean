module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter5.IdempotentCompleteSlices

import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.Cofinality
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Pulling back an idempotent completion to an overcategory

[HTT Lemma 5.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=340)
(April 2017, printed p. 322). The result uses the original diagram and the
actual pullback projection. The inclusion of the retract vertex in `Ret`
is right anodyne: it is the pushout of the inclusion of the long edge in
the triangle. Lifting the entire weak retraction diagram preserves its
coherence triangle and the chosen vertex of the overcategory.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- Base change along an inner fibration preserves full faithfulness on the
actual pullback projection. The induced square on right mapping spaces is
a pullback along a Kan fibration. -/
theorem isFullyFaithful_pullback_fst_of_innerFibration {E C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (q : E ⟶ D) [InnerFibration q]
    (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful (pullback.fst q f) := by
  let sq := IsPullback.of_hasPullback q f
  have : InnerFibration (pullback.snd q f) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq ((innerFibration_iff q).1 inferInstance))
  have : E.Quasicategory := quasicategory_of_innerFibration q
  have : (pullback q f).Quasicategory := quasicategory_of_innerFibration (pullback.snd q f)
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let e := pullback.fst q f
  let c := pullback.snd q f
  let x' := c.app (op ⦋0⦌) x
  let y' := c.app (op ⦋0⦌) y
  let hx : f.app _ x' = (e ≫ q).app (op ⦋0⦌) x :=
    congrArg (fun k : pullback q f ⟶ D ↦ k.app (op ⦋0⦌) x) sq.w.symm
  let hy : f.app _ y' = (e ≫ q).app (op ⦋0⦌) y :=
    congrArg (fun k : pullback q f ⟶ D ↦ k.app (op ⦋0⦌) y) sq.w.symm
  let b := rightMappingSpaceMapTo f x' y' hx hy
  let r := LeanFormalizations.Quasicategories.rightMappingSpaceMap q (e.app _ x) (e.app _ y)
  let l := LeanFormalizations.Quasicategories.rightMappingSpaceMap e x y
  have pb : IsPullback l _ r b := isPullback_rightMappingSpaceMap sq x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x' y'
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (f.app _ x') (f.app _ y')
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex ((e ≫ q).app _ x) ((e ≫ q).app _ y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (e.app _ x) (e.app _ y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have h := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hf x' y'
  have hb : HasSimplicialHomotopyInverse b := by
    refine hasSimplicialHomotopyInverse_of_iso_square _ b (𝟙 _) (eqToHom (congrArg₂
      LeanFormalizations.Quasicategories.rightMappingSpace hx hy)) ?_ h
    change _ = 𝟙 _ ≫ rightMappingSpaceMapTo f x' y' hx hy
    rw [Category.id_comp, rightMappingSpaceMapTo]
  have : Fibration r := fibration_rightMappingSpaceMap q _ _
  have : (pullback b r).KanComplex := by
    let : Fibration (pullback.fst b r) := kanFibration_pullback_fst b r
    exact isFibrant_of_fibration (pullback.fst b r)
  exact hasSimplicialHomotopyInverse_of_iso_square (pullback.snd b r) l
    pb.flip.isoPullback.inv (𝟙 _) (by
      rw [Category.comp_id, pb.flip.isoPullback_inv_snd])
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration b r hb)

private theorem isRightAnodyne_retVertexY : IsRightAnodyne retVertexY.{u} := by
  let d : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)
  let t : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))
  have ht : IsRightAnodyne t := isRightAnodyne_const_stdSimplex_last 1
  have htd : t ≫ d = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 2)) := by
    rw [SSet.const_comp]
    rfl
  have hd : IsRightAnodyne d := by
    apply (isCofinal_iff_isRightAnodyne_of_mono d).1
    apply (isCofinal_comp_iff_of_isRightAnodyne ht d).1
    rw [htd]
    exact isCofinal_of_isRightAnodyne (isRightAnodyne_const_stdSimplex_last 2)
  apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
  exact rightFibrations.llp.of_isPushout isPushout_ret
    ((isRightAnodyne_iff_rightAnodyneExtensions d).1 hd)

private theorem exists_weakRetractionDiagram_lift {E D : SSet.{u}} {q : E ⟶ D}
    (hq : IsRightFibration q) (R : WeakRetractionDiagram D) (y : E _⦋0⦌)
    (hy : R.objY = q.app (op ⦋0⦌) y) :
    ∃ S : WeakRetractionDiagram E, S ≫ q = R ∧ S.objY = y := by
  have sq : CommSq (SSet.const y) retVertexY q R := ⟨by
    rw [SSet.const_comp, retVertexY, SSet.const_comp]
    exact congrArg SSet.const hy.symm⟩
  have := isRightAnodyne_retVertexY q hq
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  have h := congrArg SSet.yonedaEquiv sq.fac_left
  simpa only [retVertexY, SSet.const_comp, SSet.yonedaEquiv_const, WeakRetractionDiagram.objY] using h

/-- A retract of an image vertex lifts to a weak retraction diagram in the
overcategory, with the given vertex as its retract and a vertex in the actual
pullback as its middle vertex. The entire base retraction diagram is preserved. -/
theorem exists_weakRetractionDiagram_overcategory_pullback {K C D : SSet.{u}}
    (f : C ⟶ D) (p : K ⟶ D) [D.Quasicategory]
    (y : (simplicialOvercategory p) _⦋0⦌) (x : C _⦋0⦌)
    (R : WeakRetractionDiagram D)
    (hy : R.objY = (simplicialOvercategoryProjection p).app (op ⦋0⦌) y)
    (hx : R.objX = f.app (op ⦋0⦌) x) :
    ∃ (z : (pullback (simplicialOvercategoryProjection p) f) _⦋0⦌)
      (S : WeakRetractionDiagram (simplicialOvercategory p)),
      S ≫ simplicialOvercategoryProjection p = R ∧ S.objY = y ∧
      S.objX = (pullback.fst (simplicialOvercategoryProjection p) f).app (op ⦋0⦌) z ∧
      (pullback.snd (simplicialOvercategoryProjection p) f).app (op ⦋0⦌) z = x := by
  let q := simplicialOvercategoryProjection p
  obtain ⟨S, hS, hY⟩ :=
    exists_weakRetractionDiagram_lift (isRightFibration_simplicialOvercategoryProjection p) R y hy
  have hX : q.app (op ⦋0⦌) S.objX = f.app (op ⦋0⦌) x := by
    rw [← hx, ← hS]
    rfl
  let s := pullback.lift (SSet.const S.objX : (Δ[0] : SSet.{u}) ⟶ _) (SSet.const x)
    (by rw [SSet.const_comp, SSet.const_comp, hX])
  exact ⟨yonedaEquiv s, S, hS, hY,
    by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const],
    by rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]⟩

/-- **HTT Lemma 5.1.4.4.** The original functor's pullback to the
overcategory of the original diagram exhibits that overcategory as the
idempotent completion of the pullback. Idempotent completeness means strict
extendibility of coherent idempotents to `Idem⁺`. Retracts are in the
homotopy category, with the slice retraction supplied by a weak retraction
diagram. -/
theorem idempotentCompletion_simplicialOvercategory {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (p : K ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful f)
    (hD : ∀ F : Idempotent D, ∃ G : StrongRetractionDiagram D, idemToIdemPlus ≫ G = F)
    (hdense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x)))) :
    (∀ F : Idempotent (simplicialOvercategory p),
      ∃ G : StrongRetractionDiagram (simplicialOvercategory p), idemToIdemPlus ≫ G = F) ∧
    SimplicialMap.IsFullyFaithful (pullback.fst (simplicialOvercategoryProjection p) f) ∧
    (∀ y : (simplicialOvercategory p) _⦋0⦌,
      ∃ z : (pullback (simplicialOvercategoryProjection p) f) _⦋0⦌, Nonempty
        (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk
          ((pullback.fst (simplicialOvercategoryProjection p) f).app (op ⦋0⦌) z)))) := by
  let q := simplicialOvercategoryProjection p
  have : InnerFibration q := (innerFibration_iff _).2
    (rightFibrations_le_innerFibrations q ((isRightFibration_iff_rightFibrations q).1
      (isRightFibration_simplicialOvercategoryProjection p)))
  refine ⟨(idempotentComplete_slices p hD).1, isFullyFaithful_pullback_fst_of_innerFibration q f hf, ?_⟩
  intro y
  obtain ⟨x, ⟨ρ⟩⟩ := hdense (q.app _ y)
  obtain ⟨R, hY, hX, _, _⟩ := exists_weakRetractionDiagram_of_retract ρ
  obtain ⟨z, S, _, hSY, hSX, _⟩ := exists_weakRetractionDiagram_overcategory_pullback f p y x R hY hX
  exact ⟨z, ⟨hSY ▸ hSX ▸ S.retractInHomotopyCategory⟩⟩

end HigherToposTheory
