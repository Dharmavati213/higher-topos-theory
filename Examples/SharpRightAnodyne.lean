module

import HigherToposTheory.Chapter3.SharpRightAnodyne

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.SharpRightAnodyne

private abbrev B : SSet.{0} := Δ[2]
private abbrev J : SSet.{0} := coherentIso

private noncomputable abbrev projection : B ⨯ J ⟶ B := Limits.prod.fst

private theorem projectionRightFibration : rightFibrations projection := by
  have hJ : rightFibrations (terminal.from J) := by
    rintro _ _ _ ⟨_, _⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  exact rightFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' B J).flip hJ

private theorem projectionCartesian : IsCartesianFibration projection :=
  (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations _ projectionRightFibration)

private noncomputable def triangle : sharp.obj B ⟶ natural projection projectionCartesian :=
  ⟨prod.lift (𝟙 _) (SSet.yonedaEquiv.symm coherentIso.homInvId.simplex), fun {_} _ ↦
    (isCartesianEdge_iff_shared _ _).2 (isCartesianEdge_of_rightFibrations _ projectionRightFibration _)⟩

private noncomputable def markedLastHorn :
    sharp.obj (Λ[2, 2] : SSet.{0}) ⟶ natural projection projectionCartesian :=
  sharp.map (horn 2 2).ι ≫ triangle

private theorem projectionSquare :
    CommSq markedLastHorn (sharp.map (horn 2 2).ι) (naturalHom projection projectionCartesian)
      (𝟙 (sharp.obj B)) := by
  refine ⟨hom_ext ?_⟩
  change ((horn 2 2).ι ≫ prod.lift (𝟙 B) _) ≫ prod.fst = (horn 2 2).ι ≫ 𝟙 B
  rw [Category.assoc, prod.lift_fst]

-- The source data are a last horn over the nonterminal base Δ², with a nonconstant
-- second coordinate in the walking isomorphism. The lift preserves maximal marking.
example : projectionSquare.HasLift := by
  have h : rightAnodyneExtensions (horn.{0} 2 2).ι :=
    fun _ _ _ hp ↦ hp _ (.intro _ (by decide))
  exact ((rlp_markedAnodyne_naturalHom projectionCartesian) _
    (markedAnodyne_sharp_map_of_rightAnodyne h)).sq_hasLift projectionSquare

end HigherToposTheory.Examples.SharpRightAnodyne
