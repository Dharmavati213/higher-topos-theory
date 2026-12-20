module

import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

open CategoryTheory HigherToposTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace DetectQuasicategoryAdjunctionExamples

/-- An arbitrary enriched right adjoint of the actual homotopy functor is
equivalent to the existence of a simplicial right adjoint with a universal unit. -/
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    (∃ G : EnrichedFunctor SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichment D) (SimplicialMap.homotopyEnrichment C),
      Nonempty (HomotopyEnrichedAdjunction (SimplicialMap.homotopyEnrichedFunctor f) G)) ↔
      ∃ (g : D ⟶ C) (η : AdjunctionUnitTransformation f g), η.IsUnit := by
  constructor
  · rintro ⟨G, ⟨adj⟩⟩
    obtain ⟨g, hg⟩ := exists_quasicategoryRightAdjoint_of_homotopyEnrichedAdjunction f adj
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hg
    exact ⟨g, η, hη⟩
  · rintro ⟨g, η, hη⟩
    have adj := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2 ⟨η, hη⟩
    exact ⟨SimplicialMap.homotopyEnrichedFunctor g, adj.nonempty_homotopyEnrichedAdjunction⟩

noncomputable section

private abbrev point := (Δ[0] : SSet.{u})
private abbrev triangle := (Δ[2] : SSet.{u})
private abbrev initialVertex : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev initialInclusion : point ⟶ triangle := SSet.const initialVertex
private abbrev collapse : triangle ⟶ point := stdSimplex.isTerminalObj₀.from _

private theorem initialVertex_isHInitial : SimplicialMap.IsHInitial (initialVertex.{u}) := by
  let e := SSet.stdSimplex.isoNerve.{u} 2
  have h := SimplicialMap.isHInitial_nerve_of_forall_le.{u}
    (a := (ULift.up 0 : ULift.{u} (Fin 3))) fun b ↦ ULift.up_le.2 (Fin.zero_le b.down)
  exact (SimplicialMap.isHInitial_iff_of_iso e _).1 (by
    have hv : e.hom.app (op ⦋0⦌) initialVertex = nerveEquiv.symm (ULift.up (0 : Fin 3)) :=
      ComposableArrows.ext₀ rfl
    rwa [hv])

private theorem initialInclusion_isLeftAdjoint : IsQuasicategoryLeftAdjoint
    (initialInclusion.{u}) collapse := by
  let hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint (triangle.{u})
  let : InnerFibration (collapse.{u}) := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp initialInclusion
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialInclusion.app (op ⦋0⦌) x
  let d : point.{u} ⟶ point := SSet.const (collapse.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst collapse d)
  let y := strictFiberVertex collapse v rfl
  let : (pullback collapse d).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [show e.hom.app (op ⦋0⦌) y = v from strictFiberVertex_fst collapse v rfl]
  exact initialVertex_isHInitial

/-- The initial vertex of the triangle has an enriched right adjoint. Detection
recovers a right adjoint of that same non-isomorphic simplicial inclusion. -/
example : ¬ IsIso (initialInclusion.{u}) ∧
    ∃ g : triangle ⟶ point, g = collapse ∧ IsQuasicategoryLeftAdjoint initialInclusion g := by
  constructor
  · intro h
    let : IsIso (initialInclusion.{u}) := h
    have hs := ((isIso_iff_bijective (initialInclusion.app (op ⦋0⦌))).1 inferInstance).2
    obtain ⟨x, hx⟩ := hs (stdSimplex.obj₀Equiv.symm (2 : Fin 3))
    change initialVertex = stdSimplex.obj₀Equiv.symm (2 : Fin 3) at hx
    exact (by decide : (0 : Fin 3) ≠ 2) (stdSimplex.obj₀Equiv.symm.injective hx)
  · obtain ⟨adj⟩ := initialInclusion_isLeftAdjoint.nonempty_homotopyEnrichedAdjunction
    obtain ⟨g, hg⟩ := exists_quasicategoryRightAdjoint_of_homotopyEnrichedAdjunction initialInclusion adj
    exact ⟨g, stdSimplex.isTerminalObj₀.hom_ext _ _, hg⟩

end

end DetectQuasicategoryAdjunctionExamples
