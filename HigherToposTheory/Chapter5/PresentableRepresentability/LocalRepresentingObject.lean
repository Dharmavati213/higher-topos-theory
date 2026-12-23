module

import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalizationLimits
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_covariantRestriction_sections {A : SSet.{u}} [A.Quasicategory]
    (x : A _⦋0⦌) (g : (Δ[1] : SSet.{u+1}) ⟶ U.obj A) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
        (simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ U.obj A)) g) ↔
    IsEquivalenceEdge (g ≫ printedCovariantYonedaRestriction x) := by
  let B := realizationSingularCategory A.op
  let a := realizationSingularCovariantObject x
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex :=
    fun b ↦ realizationSingularCategory_kan A.op b a
  let j := realizationSingularCovariantPresentation A
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u+1}] c).KanComplex :=
    fun b c ↦ (kanComplex_ulift_iff _).2 (realizationSingularCategory_kan A.op b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} (coherentYonedaLift B))
      _ _ hD
  let : D.Quasicategory := quasicategory_op
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let d := stdSimplex.δ.{u+1} (0 : Fin 2)
  let b := coherentCovariantYonedaDiagram (g ≫ j) a h
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : Δ[0] ⟶ D)
  let P := Over.mk (pullback.snd p (g ≫ j))
  let Q := Over.mk (pullback.snd pointedSpacesProjection b)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (g ≫ j)) hp
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
      leftFibrations_pointedSpacesProjection
  have e : P ≅ Q := coherentCovariantYonedaDiagramIso (g ≫ j) a h
  have h₀ := geometric_underSections_iff_presentation j
    (realizationSingularCovariantPresentation_isCategoricalEquivalence A) (ULift.up x) g d
  rw [realizationSingularCovariantPresentation_vertex] at h₀
  have hb : g ≫ printedCovariantYonedaRestriction x = b := by
    rw [printedCovariantYonedaRestriction_eq]
    change g ≫ coherentCovariantYonedaDiagram j a h = _
    exact covariantYoneda_precomp g j a h
  rw [hb, isEquivalenceEdge_iff_pointedSections,
    geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
  apply h₀.trans
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction d p (g ≫ j)) ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction d pointedSpacesProjection b)
  exact (geometric_restrict_of_pullback p (g ≫ j) d).symm.trans
    ((geometric_restrict_of_leftZigzag hP hQ (LeftFibrationCovariantZigzag.of_iso e hQ) (𝟙 _) d).trans
      (geometric_restrict_of_pullback pointedSpacesProjection b d))

set_option backward.isDefEq.respectTransparency false in
/-- On each actual arrow, the printed covariant restriction on the opposite
detects exactly invertibility of the original native precomposition. -/
theorem isIso_nativePrecomposition_iff_printedCovariant {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition x f) ↔ IsEquivalenceEdge
      (liftEdge (edgeOp f) ≫ printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x)) := by
  let : C.op.Quasicategory := quasicategory_op
  exact (isIso_nativePrecomposition_iff_representedEdge x f).trans
    ((geometric_evaluation_sections (A := C.op) (SSet.opObjEquiv.symm x)
      (liftEdge (edgeOp f))).symm.trans
      (geometric_covariantRestriction_sections (SSet.opObjEquiv.symm x) (liftEdge (edgeOp f))))

set_option backward.isDefEq.respectTransparency false in
private theorem liftEdge_naturality {P C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ P)
    (L : P ⟶ C) : liftEdge f ≫ U.map L = liftEdge (f ≫ L) := by
  change (_ ≫ U.map f) ≫ U.map L = _ ≫ U.map (f ≫ L)
  rw [Functor.map_comp, Category.assoc]

private theorem edgeOp_naturality {P C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ P)
    (L : P ⟶ C) : edgeOp (f ≫ L) = edgeOp f ≫ SSet.opFunctor.map L := by
  unfold edgeOp
  rw [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_lift {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hf : IsEquivalenceEdge f) : IsEquivalenceEdge (liftEdge f) := by
  have h : SSet.yonedaEquiv (liftEdge f) = ULift.up (SSet.yonedaEquiv f) := by
    with_unfolding_all rfl
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  unfold IsEquivalenceEdge at hf ⊢
  rw [isIso_homMk_iff_nonempty_invStruct] at hf ⊢
  rw [h]
  exact (invStruct_ulift_iff (SSet.yonedaEquiv f)).2 hf

set_option backward.isDefEq.respectTransparency false in
/-- The actual representing vertex is local for the edges inverted by the
given localization, with the test on the original native mapping spaces. -/
theorem local_of_printedRepresentedInverts {P C : SSet.{u}} [P.Quasicategory]
    [C.Quasicategory] (L : P ⟶ C) (x : P _⦋0⦌)
    (hi : InvertsLocalizationEdges (U.map (SSet.opFunctor.map L))
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : P.op _⦋0⦌))) :
    IsLocal {f | IsEquivalenceEdge (f ≫ L)} x := by
  apply (isLocal_iff_nativePrecomposition _ _).2
  intro f hf
  apply (isIso_nativePrecomposition_iff_printedCovariant x f).2
  let a := liftEdge (edgeOp f)
  let e := SSet.Edge.mk' (SSet.yonedaEquiv a)
  let R := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : P.op _⦋0⦌)
  let ℓ := U.map (SSet.opFunctor.map L)
  let : P.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : (U.obj P.op).Quasicategory := (quasicategory_ulift_iff P.op).2 inferInstance
  let : (U.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  have hm : a ≫ ℓ = liftEdge (edgeOp (f ≫ L)) := by
    dsimp only [a, ℓ]
    rw [edgeOp_naturality, liftEdge_naturality]
  have he : IsEquivalenceEdge (a ≫ ℓ) := by
    rw [hm]
    exact isEquivalenceEdge_lift _ (isEquivalenceEdge_op_iff.2 hf)
  have hMap {D : SSet.{u+1}} (k : U.obj P.op ⟶ D) :
      (e.map k).edge = (SSet.Edge.mk' (SSet.yonedaEquiv (a ≫ k))).edge := by
    change k.app (op ⦋1⦌) (SSet.yonedaEquiv a) = SSet.yonedaEquiv (a ≫ k)
    exact (SSet.yonedaEquiv_comp a k).symm
  have hℓ := isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (a ≫ ℓ)))
    (e.map ℓ) (hMap ℓ).symm he
  exact isIso_homMk_of_edge_eq (e.map R)
    (SSet.Edge.mk' (SSet.yonedaEquiv (a ≫ R))) (hMap R) (hi e hℓ)

end
end HigherToposTheory.PresentableRepresentability
