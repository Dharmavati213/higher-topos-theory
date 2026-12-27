module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter5.DiagramSliceConeSectionComparison

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet HigherToposTheory
open HigherToposTheory.DiagramSliceAdjunction
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

namespace Examples.DiagramSliceConeFibers

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev point (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev endpoint (i : Fin 2) : P ⟶ I := SSet.const (point i)

private instance : I.Quasicategory := quasicategory_stdSimplex 1

private def cylinder : SSet.Homotopy (endpoint 0 ≫ 𝟙 I) (endpoint 1) :=
  simplicialHomotopyOfCylinder (CartesianMonoidalCategory.snd P I)
    ((SSet.ι₀_snd P).trans (Category.comp_id _).symm) (SSet.ι₁_snd P)

/-- The actual cone map has the stated fixed-apex comparison when the base of
the cone moves from the initial to the final vertex of the walking arrow. -/
theorem cone_fiber_walking_arrow :
    endpoint 0 ≠ endpoint 1 ∧ ∃ t : Postcomposition cylinder,
      vertexFiberMap _ _ (t.coneComparison (𝟙 I)).left (t.coneComparison (𝟙 I)).w (endpoint 0) ≫
        (coneComparisonTargetFiberIso (d := endpoint 1) (𝟙 I) (point 0)).hom =
      overcategoryApexFiberChange (endpoint 0) (point 0) (𝟙 P) (𝟙 I) (Category.id_comp _) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (endpoint 0) := by
  obtain ⟨t⟩ := exists_postcomposition cylinder
  refine ⟨?_, t, t.coneComparison_fiber (𝟙 I) (point 0)⟩
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h))

/-- The source restriction for the walking-arrow cylinder is already invertible
on the Kan homotopy type of the cones with apex at the initial vertex. -/
theorem isIso_walking_arrow_source_restriction :
    IsIso (classOf (X := kanOvercategoryApexFiber cylinder.h (point 0))
      (Y := kanOvercategoryApexFiber (endpoint 0 ≫ 𝟙 I) (point 0))
      (simplicialOvercategoryFiberRestrict SSet.ι₀ cylinder.h₀ (endpoint 0))) := by
  obtain ⟨t⟩ := exists_postcomposition cylinder
  exact (t.fixedApex_cylinderSpan (point 0)).choose

private abbrev q := simplicialUndercategoryProjection (endpoint 0)

private theorem q_leftFibration : leftFibrations q :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private theorem stage_terminal_rlp (i : Fin 2) (v : P ⟶ P) :
    (monomorphisms SSet.{0}).rlp
      (stdSimplex.isTerminalObj₀.from (pullback (pullback.snd q (endpoint i)) v)) := by
  have hv : v ≫ endpoint i = endpoint i := by
    rw [stdSimplex.isTerminalObj₀.hom_ext v (𝟙 P), Category.id_comp]
  let e := pullbackLeftPullbackSndIso q (endpoint i) v ≪≫ pullback.congrHom rfl hv ≪≫
    simplicialUndercategoryPointFiberIsoLeftMappingSpace (point 0) (point i)
  have hinit := (SimplicialMap.isHInitial_iff_isInitial (point 0)).1 isHInitial_stdSimplex_zero
  have hp := (isInitial_iff_trivialKanFibrations_leftMappingSpace (point 0)).1 hinit (point i)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  let δ : (⊤_ SSet.{0}) ≅ P := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have he : stdSimplex.isTerminalObj₀.from (pullback (pullback.snd q (endpoint i)) v) =
      e.hom ≫ terminal.from _ ≫ δ.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he]
  exact (monomorphisms SSet.{0}).rlp.comp_mem _ _ (rlp_of_isIso _ _)
    ((monomorphisms SSet.{0}).rlp.comp_mem _ _ hp (rlp_of_isIso _ _))

/-- Postcomposing cones along the nonidentity edge of the walking arrow gives
an equivalence at the initial apex, via the actual transport of sections. -/
theorem walking_arrow_cone_equivalence_by_section_transport :
    ∃ t : Postcomposition cylinder,
      IsIso (classOf (X := kanOvercategoryApexFiber (endpoint 0) (point 0))
        (Y := kanOvercategoryApexFiber (endpoint 1) (point 0))
        (overcategoryApexFiberChange (endpoint 0) (point 0) (𝟙 P) (𝟙 I) (Category.id_comp _) ≫
          vertexFiberMap _ _ t.functor t.functor_projection (endpoint 0))) := by
  obtain ⟨t⟩ := exists_postcomposition cylinder
  obtain ⟨L⟩ := exists_sectionTransportLift (h := cylinder) q_leftFibration _
    (ambientSectionMap_over (endpoint 0) (𝟙 I) (point 0))
  refine ⟨t, coneMap_fixedApex_isIso_of_sectionTransport (endpoint 0) (𝟙 I) (point 0) t L ?_⟩
  intro v
  let : P.KanComplex := kanComplex_standardPoint
  let X : KanHomotopyCategory.{0} := ⟨_, kanComplex_pullback_of_leftFibrations _
    (leftFibrations.pullback_snd q (endpoint 0) q_leftFibration) v⟩
  let Y : KanHomotopyCategory.{0} := ⟨_, kanComplex_pullback_of_leftFibrations _
    (leftFibrations.pullback_snd q (endpoint 1) q_leftFibration) v⟩
  let T : KanHomotopyCategory.{0} := ⟨P, kanComplex_standardPoint⟩
  let m := vertexFiberMap _ _ L.target.left L.target.w v
  let a : X ⟶ T := classOf (stdSimplex.isTerminalObj₀.from X.obj)
  let b : Y ⟶ T := classOf (stdSimplex.isTerminalObj₀.from Y.obj)
  let : IsIso a := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (stage_terminal_rlp 0 v))
  let : IsIso b := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (stage_terminal_rlp 1 v))
  let : IsIso (classOf (X := X) (Y := Y) m ≫ b) := by
    change IsIso (classOf (X := X) (Y := Y) m ≫
      classOf (X := Y) (Y := T) (stdSimplex.isTerminalObj₀.from Y.obj))
    rw [← classOf_comp (Y := Y), stdSimplex.isTerminalObj₀.hom_ext
      (m ≫ stdSimplex.isTerminalObj₀.from Y.obj) (stdSimplex.isTerminalObj₀.from X.obj)]
    exact ‹IsIso a›
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) m).1
    (IsIso.of_isIso_comp_right _ b)

end

end Examples.DiagramSliceConeFibers
