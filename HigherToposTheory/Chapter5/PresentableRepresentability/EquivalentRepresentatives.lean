module

import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalRepresentingObject
import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalizationLimits
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter3.CatInfinity

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}

private theorem liftedPair {A X Y : SSet.{u}} (f : A ⟶ X) (g : A ⟶ Y) :
    lift (U.map f) (U.map g) ≫ (Functor.Monoidal.μIso U X Y).hom = U.map (lift f g) := by
  have h := Functor.OplaxMonoidal.lift_δ U f g
  change U.map (lift f g) ≫ (Functor.Monoidal.μIso U X Y).inv = _ at h
  exact (Iso.eq_comp_inv (Functor.Monoidal.μIso U X Y)).1 h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem lifted_edge_endpoint {A : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ A)
    (i : Fin 2) (z : A _⦋0⦌) (hz : stdSimplex.δ i ≫ f = SSet.const z) :
    stdSimplex.δ i ≫ liftEdge f = SSet.const (ULift.up z) := by
  change (stdSimplex.δ i ≫ (uliftStdIso.{u,u+1} ⦋1⦌).inv) ≫ U.map f = _
  have h := uliftStdIso_inv_natural.{u,u+1} (SimplexCategory.δ i)
  change stdSimplex.δ i ≫ (uliftStdIso.{u,u+1} ⦋1⦌).inv =
    (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ U.map (stdSimplex.δ i) at h
  rw [h, Category.assoc, ← Functor.map_comp, hz]
  exact lift_const_zero z

private theorem equivalence_after_postcomp {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (a : (Δ[1] : SSet.{u}) ⟶ A) (f : A ⟶ B) (ha : IsEquivalenceEdge a) :
    IsEquivalenceEdge (a ≫ f) := by
  let e := SSet.Edge.mk' (SSet.yonedaEquiv a)
  have hs : (e.map f).edge = (SSet.Edge.mk' (SSet.yonedaEquiv (a ≫ f))).edge := by
    change f.app (op ⦋1⦌) (SSet.yonedaEquiv a) = _
    exact (SSet.yonedaEquiv_comp a f).symm
  have h := (isIso_homMk_iff_nonempty_invStruct _).1 ha
  exact isIso_homMk_of_edge_eq (e.map f) _ hs
    ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨h.some.map f⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The original two-variable Yoneda map sends change along an equivalence
of its representing vertex to a coherent equivalence of its restrictions. -/
theorem printedCovariantYonedaRestriction_homotopic_of_edge {C : SSet.{u}}
    [C.Quasicategory] {x y : C _⦋0⦌} (e : C.Edge x y)
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    AreHomotopic (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : C.op _⦋0⦌))
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm y : C.op _⦋0⦌)) := by
  let A := U.obj C.op
  let t : Δ[1] ⟶ C := SSet.yonedaEquiv.symm e.edge
  let J : C ≅ C.op.op := (SSet.opFunctorCompOpFunctorIso.app C).symm
  let b := liftEdge (t ≫ J.hom)
  let r := U.map (SSet.opFunctorCompOpFunctorIso.app C.op).inv
  let μ := (Functor.Monoidal.μIso U C.op.op.op C.op.op).hom
  let T := printedYonedaMap C.op.op
  let H : A ⊗ (Δ[1] : SSet.{u+1}) ⟶ spaces.{u} :=
    lift (fst A Δ[1] ≫ r) (snd A Δ[1] ≫ b) ≫ μ ≫ T
  have hx : edgeSource t = x := by
    rw [edgeSource_eq_d1, Equiv.apply_symm_apply]
    exact e.src_eq
  have hy : edgeTarget t = y := by
    rw [edgeTarget_eq_d0, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have horig : IsEquivalenceEdge t := by
    apply isIso_homMk_of_edge_eq e
    · exact (Equiv.apply_symm_apply _ _).symm
    · exact he
  have hside (i : Fin 2) (z : C.op _⦋0⦌)
      (h : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ t ≫ J.hom = SSet.const (SSet.opObjEquiv.symm z)) :
      lift (𝟙 A) (SSet.const (X := A) (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H =
        printedCovariantYonedaRestriction z := by
    let δ := stdSimplex.δ.{u+1} i
    have hδ : δ = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    have hk : SSet.const (X := A) (stdSimplex.obj₀Equiv.symm i.rev) ≫ b =
        U.map (SSet.const (X := C.op) (SSet.opObjEquiv.symm z)) := by
      have hg := lifted_edge_endpoint (t ≫ J.hom) i (SSet.opObjEquiv.symm z) h
      change δ ≫ b = SSet.const (X := Δ[0])
        (show (U.obj C.op.op) _⦋0⦌ from ULift.up (SSet.opObjEquiv.symm z)) at hg
      have hconst : SSet.const (X := A) (stdSimplex.obj₀Equiv.symm i.rev) =
          SSet.const (X := A) (stdSimplex.obj₀Equiv.symm 0) ≫ δ := by
        rw [hδ, SSet.comp_const]
      rw [hconst, Category.assoc, hg, SSet.comp_const]
      rfl
    dsimp only [H]
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
    simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp]
    rw [hk]
    change (lift (U.map _) (U.map _) ≫ μ) ≫ T = _
    rw [liftedPair]
    rfl
  have h₀ : ι₀ ≫ H = printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : C.op _⦋0⦌) := by
    change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2).rev)) ≫ H = _
    apply hside
    rw [← Category.assoc, delta_one_comp_eq_const_edgeSource, hx, SSet.const_comp]
    rfl
  have h₁ : ι₁ ≫ H = printedCovariantYonedaRestriction (SSet.opObjEquiv.symm y : C.op _⦋0⦌) := by
    change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2).rev)) ≫ H = _
    apply hside
    rw [← Category.assoc, delta_zero_comp_eq_const_edgeTarget, hy, SSet.const_comp]
    rfl
  apply homotopic_of_equivalenceCylinder h₀ h₁
  rw [isEquivalenceCylinder_iff]
  intro z
  let k : U.obj C.op.op ⟶ spaces.{u} :=
    lift (SSet.const (r.app (op ⦋0⦌) z)) (𝟙 _) ≫ μ ≫ T
  have hz : lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u+1})) ≫ H = b ≫ k := by
    dsimp only [H, k]
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
    simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp, SSet.const_comp]
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
    rw [SSet.comp_const, Category.comp_id]
    rfl
  change IsEquivalenceEdge (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u+1})) ≫ H)
  rw [hz]
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : (U.obj C.op.op).Quasicategory := (quasicategory_ulift_iff C.op.op).2 inferInstance
  exact equivalence_after_postcomp b k (isEquivalenceEdge_lift _ ((isEquivalenceEdge_iff_of_iso J).2 horig))

end
end HigherToposTheory.PresentableRepresentability
