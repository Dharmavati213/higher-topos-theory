module

public import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
public import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Section equivalences of left fibrations

The contravariant recognition theorem under simplicial reversal gives the
covariant theorem on actual families of sections. The comparison uses
postcomposition over the base and preserves the original diagram.
-/

public section

open CategoryTheory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A covariant equivalence between left fibrations induces a homotopy
equivalence of their actual section spaces over every test diagram. -/
theorem sectionEquivalence_of_covariantHEquivalences {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) : RightFibrationSectionEquivalence f := by
  let F := overOpFunctor S
  let O := SSet.opFunctor.{u}
  have hp' : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hq' : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).1 hq
  have hpt := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (F.map f) hp' hq' (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  have H := ((rightFibrationPointwiseEquivalence_tfae (F.map f) hp' hq').out 1 3).1 hpt
  intro B
  obtain ⟨_, _, h⟩ := H (F.obj B)
  let : (sectionSpace P.hom B.hom).KanComplex := kanComplex_sectionSpace_left hp B.hom
  let : (sectionSpace Q.hom B.hom).KanComplex := kanComplex_sectionSpace_left hq B.hom
  refine ⟨inferInstance, inferInstance, (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_⟩
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  rw [← simplicialGeometricWeakEquivalences_opFunctor_map_iff,
    ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (sectionSpaceOpIso Q.hom B.hom).hom,
    sectionSpaceOpIso_postcompose, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse h

/-- A comparison between left fibrations that is an equivalence on every
strict vertex fibre is an equivalence on sections over every diagram. -/
theorem sectionEquivalence_of_leftFibrationVertexFibres {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : ∀ v : Δ[0] ⟶ S, HasSimplicialHomotopyInverse (vertexFiberMap P.hom Q.hom f.left f.w v)) :
    RightFibrationSectionEquivalence f :=
  sectionEquivalence_of_covariantHEquivalences f hp hq
    ((covariantHEquivalences_iff_geometric_vertexFibres f hp hq).2
      (fun v ↦ simplicialGeometricWeakEquivalences_of_homotopyInverse (hf v)))

end HigherToposTheory
