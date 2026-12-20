module

public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.RightMappingComparisonSquare

/-!
# Relative initiality under comparison of slices

The proof of [HTT Lemma 4.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=299)
transports a relative initial vertex across categorical equivalences. The
actual pullback model from HTT 4.3.1.13 carries the identity at the image
vertex to the identity at the new image vertex.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev point {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x

private theorem idVertex_extension {X : SSet.{u}} (x : X _⦋0⦌) :
    (simplicialUndercategoryHomEquiv (point x) Δ[0]
      (point (simplicialUndercategoryIdVertex x))).val = SSet.const x := by
  rw [simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
  unfold simplicialUndercategoryIdVertex
  rw [Equiv.apply_symm_apply]

private theorem undercategoryChange_idVertex {X Y : SSet.{u}} (f : X ⟶ Y)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : point x ≫ f = point y) :
    point (simplicialUndercategoryIdVertex x) ≫
        simplicialUndercategoryChange (point x) (𝟙 _) f (by rw [Category.id_comp, h]) =
      point (simplicialUndercategoryIdVertex y) := by
  apply (simplicialUndercategoryHomEquiv (point y) Δ[0]).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, idVertex_extension, idVertex_extension]
  rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, SSet.const_comp]
  have e := congrArg SSet.yonedaEquiv h
  rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  rw [e]

/-- Relative initiality is preserved and reflected by a strict square of
inner fibrations of quasicategories with categorical equivalences on the
horizontal sides. The vertex on the second side is its actual image. -/
theorem isRelativeInitial_iff_of_categoricalEquivalences
    {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [C'.Quasicategory] [D'.Quasicategory]
    {p : C ⟶ D} {p' : C' ⟶ D'} [InnerFibration p] [InnerFibration p']
    {f : C ⟶ C'} {g : D ⟶ D'} (w : p ≫ g = f ≫ p')
    (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔ IsRelativeInitial p' (f.app (op ⦋0⦌) c) := by
  let c' := f.app (op ⦋0⦌) c
  let d := p.app (op ⦋0⦌) c
  let d' := p'.app (op ⦋0⦌) c'
  have hd : g.app (op ⦋0⦌) d = d' :=
    congrArg (fun k : C ⟶ D' ↦ k.app (op ⦋0⦌) c) w
  have hpoint : point d ≫ g = point d' := by rw [SSet.const_comp, hd]
  let u := simplicialUndercategoryChange (point d) (𝟙 Δ[0]) g (by rw [Category.id_comp, hpoint])
  let π := simplicialUndercategoryProjection (point d)
  let π' := simplicialUndercategoryProjection (point d')
  have hu : u ≫ π' = π ≫ g := simplicialUndercategoryChange_projection _ _ _ _
  have he : categoricalEquivalences u := by
    have step (r : (Δ[0] : SSet.{u}) ⟶ D') (hr : point d ≫ g = r) :
        categoricalEquivalences
          (simplicialUndercategoryChange (point d) (𝟙 Δ[0]) g (by rw [Category.id_comp, hr])) := by
      subst r
      exact categoricalEquivalences_simplicialUndercategoryChange (point d) g hg
    exact step _ hpoint
  let m : pullback p π ⟶ pullback p' π' :=
    pullback.map p π p' π' f u g w hu.symm
  have hmFst : m ≫ pullback.fst p' π' = pullback.fst p π ≫ f := by
    simp [m, pullback.map]
  have hmSnd : m ≫ pullback.snd p' π' = pullback.snd p π ≫ u := by
    simp [m, pullback.map]
  have hm : categoricalEquivalences m := by
    have hπ := categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection (point d)))
    have hπ' := categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection (point d')))
    exact categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p π)
      (IsPullback.of_hasPullback p' π') hπ hπ' w hu.symm hf hg he hmFst hmSnd
  have hv : point (relativeInitialTargetVertex p c) ≫ m =
      point (relativeInitialTargetVertex p' c') := by
    dsimp only [point]
    apply pullback.hom_ext
    · rw [Category.assoc, hmFst, ← Category.assoc, const_relativeInitialTargetVertex,
        pullback.lift_fst, SSet.const_comp, const_relativeInitialTargetVertex, pullback.lift_fst]
    · rw [Category.assoc, hmSnd, ← Category.assoc, const_relativeInitialTargetVertex,
        pullback.lift_snd, const_relativeInitialTargetVertex, pullback.lift_snd]
      exact undercategoryChange_idVertex g d d' hpoint
  have hvertex : m.app (op ⦋0⦌) (relativeInitialTargetVertex p c) =
      relativeInitialTargetVertex p' c' := by
    simpa only [point, SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hv
  rw [isRelativeInitial_iff_isHInitial_pullback_undercategory,
    isRelativeInitial_iff_isHInitial_pullback_undercategory, ← hvertex]
  exact (SimplicialMap.isHInitial_iff_of_categoricalEquivalences_of_rightMappingComparison
    forall_simplicialGeometricWeakEquivalences_rightMappingComparison hm _).symm

end

end HigherToposTheory
