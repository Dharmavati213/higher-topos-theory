module

import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
The inclusion contains the initial vertex of the walking arrow and omits its
terminal vertex. The identity-edge comparison applies to the nonconstant
diagram into the walking coherent isomorphism. An alternative cylinder moves
between the two isomorphic vertices and yields a strict extension by the
existence assertion.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.FullInclusionKanExtension
open HigherToposTheory.PointwiseKanExtension (inducedCommaCone)
open scoped Simplicial

namespace FullInclusionKanExtensionExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

private def initialOnly : ObjectProperty I.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = timeVertex 0

private def walk : I ⟶ coherentIso.{0} := SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem cone_colimit {K : SSet.{0}} (c : simplicialJoin K Δ[0] ⟶ coherentIso.{0}) :
    IsColimitDiagram c := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{0})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  apply (isRelativeColimitDiagram_terminal_iff c).1
  apply (isRelativeColimitDiagram_iff_shared (terminal.from coherentIso) c).2
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
    _ c _ coherentIso.rlp_terminal_from

example :
    (identityLeftExtension initialOnly walk).IsLeftKan ∧
      walk.app (op ⦋0⦌) (timeVertex 0) ≠ walk.app (op ⦋0⦌) (timeVertex 1) ∧
      (¬ ∃ p : (source initialOnly) _⦋0⦌,
        (sourceInclusion initialOnly).app (op ⦋0⦌) p = timeVertex 1) ∧
      IsColimitDiagram (inducedCommaCone initialOnly walk (timeVertex 1)) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hKan := (identityLeftExtension_isLeftKan_iff initialOnly walk).2 (fun _ ↦ cone_colimit _)
  refine ⟨hKan, ?_, ?_, (identityLeftExtension_isLeftKan_iff initialOnly walk).1 hKan _⟩
  · have h (i : Fin 2) :
        SSet.yonedaEquiv ((SSet.const (timeVertex i) : Δ[0] ⟶ I) ≫ walk) =
          walk.app (op ⦋0⦌) (timeVertex i) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [← h 0, ← h 1]
    simp only [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const, walk,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      coherentIso.hom.src_eq, coherentIso.hom.tgt_eq]
    exact fun e ↦ (by decide : WalkingIso.zero.{0} ≠ WalkingIso.one) (congrArg nerveEquiv e)
  · rintro ⟨p, hp⟩
    have he := (mem_fullSubcategory_obj_zero initialOnly p.val).1 p.property
    change p.val = timeVertex 0 at he
    exact (by decide : (0 : Fin 2) ≠ 1)
      (stdSimplex.obj₀Equiv.symm.injective (he.symm.trans hp))

private abbrev δ := sourceInclusion initialOnly

private def movingCylinder : LeftExtensionCylinder δ ⟶ coherentIso.{0} :=
  LeftExtensionCylinder.projection δ ≫ walk

example :
    ∃ f : I ⟶ coherentIso.{0},
      δ ≫ f = LeftExtensionCylinder.sourceIn δ ≫ movingCylinder ∧
      IsColimitDiagram (inducedCommaCone initialOnly f (timeVertex 1)) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : InnerFibration (time initialOnly) :=
    ⟨((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_time initialOnly)).1⟩
  have hAlong : IsLeftKanExtensionAlong movingCylinder :=
    ⟨⟨mixed initialOnly, quasicategory_of_innerFibration (time initialOnly),
      time initialOnly, cylinderIn initialOnly, categoricalEquivalences_cylinderIn initialOnly,
      cylinderIn_time initialOnly, time initialOnly ≫ walk, by
        rw [← Category.assoc, cylinderIn_time]
        rfl,
      fun _ ↦ cone_colimit _⟩⟩
  obtain ⟨f, hf, hKan⟩ := (exists_leftKanExtensionAlong_iff initialOnly _).1
    ⟨movingCylinder, rfl, hAlong⟩
  exact ⟨f, hf, hKan _⟩

end

end FullInclusionKanExtensionExamples
