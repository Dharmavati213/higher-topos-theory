module

public import HigherToposTheory.Chapter1.LabeledResolutionLatchingMonos
public import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.LabeledResolutionRepresentables
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Realized lifting for the labeled resolution latching maps

The two realized lifting tests hold for the actual latching comparison
over every simplicial monomorphism. The proof checks the boundary
generators by contractibility. The dimension argument uses Mathlib’s
relative cell complex of a simplicial monomorphism and follows the checked
internal relative-representation handoff. These lifting properties are used
in the comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Limits Opposite SSet MorphismProperty
open scoped Simplicial

universe u v w

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

private def rightAdjoint (F : SSet.{u} ⥤ SSet.{u}) [PreservesColimitsOfSize.{0,u} F] :
    SSet.{u} ⥤ SSet.{u} :=
  let : F.IsLeftAdjoint := Presheaf.isLeftAdjoint_of_preservesColimits F
  F.rightAdjoint

private def resolutionAdjunction (F : SSet.{u} ⥤ SSet.{u}) [PreservesColimitsOfSize.{0,u} F] :
    F ⊣ rightAdjoint F :=
  let : F.IsLeftAdjoint := Presheaf.isLeftAdjoint_of_preservesColimits F
  Adjunction.ofIsLeftAdjoint F

private def bottomMate : rightAdjoint mappingCylinder.{u} ⟶ rightAdjoint functor.{u} :=
  conjugateEquiv (resolutionAdjunction mappingCylinder) (resolutionAdjunction functor) mappingCylinderBottom

private def rightDiagram : WalkingParallelPairᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u} :=
  (parallelPair (Quiver.Hom.op bottomMate) (Quiver.Hom.op bottomMate)).leftOp

private def latchingAdjunction : latchingDiagram.{u} ⊣₂ rightDiagram.{u} where
  adj p := by
    cases p
    · exact resolutionAdjunction functor
    · exact resolutionAdjunction mappingCylinder
  unit_whiskerRight_map {p q} f := by
    cases f with
    | left =>
      apply NatTrans.ext
      funext X
      exact (unit_conjugateEquiv (resolutionAdjunction mappingCylinder)
        (resolutionAdjunction functor) mappingCylinderBottom X).symm
    | right =>
      apply NatTrans.ext
      funext X
      exact (unit_conjugateEquiv (resolutionAdjunction mappingCylinder)
        (resolutionAdjunction functor) mappingCylinderBottom X).symm
    | id p =>
      simp

/-- The dimension-bounded part of the lifting test, needed for the boundary itself. -/
private theorem bounded_lift {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    (n : ℕ) [B.HasDimensionLT n]
    (h : ∀ m < n, HasLiftingProperty (boundary.{u} m).ι p) : HasLiftingProperty i p := by
  let W : MorphismProperty SSet.{u} := .ofHoms (fun m : Fin n => (boundary m.val).ι)
  have hp : W.rlp p := by
    rintro _ _ _ ⟨m⟩
    exact h m.val m.isLt
  apply transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u} W ℕ i _ _ hp
  refine ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' ?_⟩
  intro c
  have hd : c.j < n := B.dim_lt_of_nonDegenerate ⟨c.k.simplex, c.k.nonDegenerate⟩ n
  exact ⟨(⟨c.j, hd⟩ : Fin n)⟩

/-- Induct on the source of the latching problem at a generating boundary.
The conclusion includes relative lifting for any vertex inclusion. -/
private theorem relative_latching {D : Type w} [Category.{v} D]
    {F : D ⥤ SSet.{u} ⥤ SSet.{u}} {G : Dᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}}
    (adj : F ⊣₂ G) {d e : D} (j : d ⟶ e)
    (W : MorphismProperty SSet.{u})
    (step : ∀ n, W.llp ((F.map j).app (boundary n)) →
      W.llp (Functor.PushoutObjObj.ofHasPushout F j (boundary n).ι).ι)
    {A B : SSet.{u}} {f : A ⟶ B} [Mono f] (sq : F.PushoutObjObj j f) :
    W.llp sq.ι := by
  let := (adj.adj d).isLeftAdjoint
  let := (adj.adj e).isLeftAdjoint
  have hb (n : ℕ) :
      W.llp (Functor.PushoutObjObj.ofHasPushout F j (boundary n).ι).ι := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      apply step
      intro X Y p hp
      let t := Functor.PullbackObjObj.ofHasPullback G j p
      let i := (⊥ : (boundary.{u} n : SSet).Subcomplex).ι
      let s := Functor.PushoutObjObj.ofIsInitialRight F j i Subcomplex.isInitialBot
      apply (adj.hasLiftingProperty_iff s t).mpr
      apply bounded_lift i t.π n
      intro m hm
      exact (adj.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout F j (boundary m).ι) t).mp (ih m hm p hp)
  intro X Y p hp
  let t := Functor.PullbackObjObj.ofHasPullback G j p
  apply (adj.hasLiftingProperty_iff sq t).mpr
  suffices h : (monomorphisms _).rlp t.π from h f inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (adj.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout F j (boundary n).ι) t).mp (hb n p hp)

private theorem boundary_latching_llp (n : ℕ)
    (h : realizedLiftingTests.{u}.llp ((latchingDiagram.{u}.map latchingEdge).app (boundary.{u} n))) :
    realizedLiftingTests.{u}.llp
      (Functor.PushoutObjObj.ofHasPushout latchingDiagram.{u} latchingEdge (boundary.{u} n).ι).ι := by
  let sq := Functor.PushoutObjObj.ofHasPushout latchingDiagram.{u} latchingEdge (boundary n).ι
  have hj : Mono (sq.inr) := by
    apply IsStableUnderCobaseChange.of_isPushout (P := monomorphisms SSet.{u}) sq.isPushout.flip
    change Mono (mappingCylinderBottom.app (boundary n))
    infer_instance
  have hW : realizedLiftingTests.llp sq.inr :=
    IsStableUnderCobaseChange.of_isPushout (P := realizedLiftingTests.llp) sq.isPushout.flip h
  obtain ⟨r⟩ := (realizedLiftingTests_iff_deformationRetract sq.inr).mp hW
  let e : ContinuousMap.HomotopyEquiv |sq.pt| |functor.obj (Δ[n] : SSet.{u})| :=
    { toFun := r.retraction
      invFun := (toTop.map sq.inr).hom
      left_inv := ⟨⟨r.homotopy, r.homotopy_zero, r.homotopy_one⟩⟩
      right_inv := by
        have hr : r.retraction.comp (toTop.map sq.inr).hom = ContinuousMap.id _ :=
          ContinuousMap.ext r.retraction_apply
        rw [hr]
        exact ContinuousMap.Homotopic.refl _ }
  let : ContractibleSpace |functor.obj (Δ[n] : SSet.{u})| := representableContractible n
  let : ContractibleSpace |sq.pt| := e.contractibleSpace
  let : ContractibleSpace |(latchingDiagram.{u}.obj WalkingParallelPair.one).obj Δ[n]| :=
    mappingCylinderRepresentableContractible n
  let : Mono sq.ι := mappingCylinder_latching_mono (boundary n).ι sq
  exact realizedLiftingTests_llp_of_contractible sq.ι

/-- Every actual labeled cylinder latching map over a simplicial mono passes
the two realized lifting tests. -/
theorem mappingCylinder_latching_llp {A B : SSet.{u}} {f : A ⟶ B} [Mono f]
    (sq : latchingDiagram.{u}.PushoutObjObj latchingEdge f) : realizedLiftingTests.llp sq.ι :=
  relative_latching latchingAdjunction latchingEdge realizedLiftingTests boundary_latching_llp sq

/-- The actual realization of the labeled cylinder latching map admits a
strong deformation retraction fixing its whole realized source. -/
theorem mappingCylinder_latching_deformationRetract {A B : SSet.{u}} {f : A ⟶ B} [Mono f]
    (sq : latchingDiagram.{u}.PushoutObjObj latchingEdge f) :
    Nonempty (RealizedDeformationRetract sq.ι) := by
  let : Mono sq.ι := mappingCylinder_latching_mono f sq
  exact (realizedLiftingTests_iff_deformationRetract sq.ι).mp (mappingCylinder_latching_llp sq)

end

end HigherToposTheory.LabeledSimplicialResolution
