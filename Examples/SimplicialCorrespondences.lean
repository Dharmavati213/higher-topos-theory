module

import HigherToposTheory.Chapter2.SimplicialCorrespondences
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-! Correspondences with distinct endpoints and a nonisomorphic categorical identification. -/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

namespace SimplicialCorrespondencesExamples

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private abbrev constantProjection : coherentIso.{0} ⟶ (Δ[1] : SSet.{0}) :=
  SSet.const (vertex 0)

private noncomputable def zeroFiberIso :
    correspondenceFiber constantProjection 0 ≅ coherentIso.{0} where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) (by
    simp [constantProjection, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

private instance : InnerFibration constantProjection :=
  (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{0} 1) _).2
    (inferInstanceAs (Quasicategory (nerve WalkingIso)))

private instance : (correspondenceFiber constantProjection 1).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd _ _)

/-- A correspondence whose source is a point and whose target is empty. The source
identification selects one of the two distinct vertices of the strict source fiber. -/
private noncomputable def exampleCorrespondence :
    SimplicialCorrespondence (Δ[0] : SSet.{0}) (correspondenceFiber constantProjection 1) where
  total := coherentIso.{0}
  total_quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  projection := constantProjection
  sourceIdentification := coherentIso.sourceInclusion ≫ zeroFiberIso.inv
  targetIdentification := 𝟙 _
  sourceEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      coherentIso.categoricalEquivalence_sourceInclusion).comp (.of_isIso _)
  targetEquivalence := .id _

example : IsEmpty ((correspondenceFiber constantProjection 1) _⦋0⦌) := by
  refine ⟨fun x ↦ ?_⟩
  have condition : (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _) ≫ pullback.fst _ _ ≫ constantProjection =
      SSet.const x ≫ pullback.snd _ _ ≫ SSet.const (vertex 1) :=
    congrArg (SSet.const x ≫ ·) (pullback.condition (f := constantProjection) (g := SSet.const (vertex 1)))
  have h := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) condition
  simp only [constantProjection, SSet.comp_const, SSet.yonedaEquiv_const, vertex,
    Equiv.apply_symm_apply] at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

example : ¬ IsIso exampleCorrespondence.sourceIdentification := by
  intro h
  change IsIso (coherentIso.sourceInclusion ≫ zeroFiberIso.inv) at h
  let := h
  have hIso : IsIso ((coherentIso.sourceInclusion ≫ zeroFiberIso.inv) ≫ zeroFiberIso.hom) :=
    inferInstance
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hIso
  let := hIso
  have hSurj := (isIso_iff_bijective (coherentIso.sourceInclusion.{0}.app (op ⦋0⦌))).1 inferInstance
  obtain ⟨v, hv⟩ := hSurj.surjective coherentIso.x₁
  rw [coherentIso.sourceInclusion_eq_const] at hv
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) hv)

private instance : InnerFibration (𝟙 (Δ[2] : SSet.{0})) :=
  (innerFibration_iff _).2 (innerFibrations.of_isIso _)

private abbrev longEdge : (Δ[1] : SSet.{0}) ⟶ Δ[2] :=
  stdSimplex.δ (1 : Fin 3)

-- The target of the correspondence over the long edge retains its projection
-- to the original triangle over the edge's terminal vertex.
example :
    (SimplicialCorrespondence.ofEdge (𝟙 (Δ[2] : SSet.{0})) longEdge).targetIdentification ≫
        pullback.fst _ _ ≫ pullback.fst (𝟙 _) longEdge = pullback.fst _ _ := by
  change (SimplicialCorrespondence.edgeEndpointFiberIso (𝟙 _) longEdge 1).inv ≫
    pullback.fst _ _ ≫ pullback.fst (𝟙 _) longEdge = pullback.fst _ _
  rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (𝟙 _) longEdge 1,
    Iso.inv_hom_id_assoc]

-- The projection supplies the input of HTT Proposition 2.4.7.10.
example : IsBifibration (correspondenceEndpoints exampleCorrespondence.projection) :=
  isBifibration_correspondenceEndpoints _

end SimplicialCorrespondencesExamples
