module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Correspondences of quasicategories

[HTT Definition 2.3.1.3, April 2017, printed p. 97](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115).
A correspondence from `C` to `D` is an actual quasicategory over `Δ¹` together with chosen
categorical equivalences identifying `C` and `D` with the strict fibers over 0 and 1.
An inner fibration produces a correspondence between its vertex fibers over each base edge.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The data of HTT Definition 2.3.1.3, using the Book's strict endpoint fibers and its
categorical-equivalence predicate. -/
structure SimplicialCorrespondence (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] where
  total : SSet.{u}
  total_quasicategory : total.Quasicategory
  projection : total ⟶ Δ[1]
  sourceIdentification : C ⟶ correspondenceFiber projection 0
  targetIdentification : D ⟶ correspondenceFiber projection 1
  sourceEquivalence : SimplicialMap.IsCategoricalEquivalence sourceIdentification
  targetEquivalence : SimplicialMap.IsCategoricalEquivalence targetIdentification

namespace SimplicialCorrespondence

/-- The projection of a correspondence is an inner fibration by HTT Proposition 2.3.1.5. -/
instance innerFibration_projection {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) : InnerFibration M.projection :=
  (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) M.projection).2
    M.total_quasicategory

variable {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S)

/-- The actual fiber of the pullback to the edge over endpoint `i` is the fiber of the
original map over the image of that endpoint. -/
noncomputable def edgeEndpointFiberIso (i : Fin 2) :
    correspondenceFiber (pullback.snd p e) i ≅
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm i)) : Δ[0] ⟶ S) :=
  pullbackLeftPullbackSndIso p e (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≪≫
    pullback.congrHom rfl (SSet.const_comp _ _)

/-- The endpoint isomorphism commutes with the projection to the original total space. -/
theorem edgeEndpointFiberIso_hom_fst (i : Fin 2) :
    (edgeEndpointFiberIso p e i).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst p e := by
  simp [edgeEndpointFiberIso]

variable [InnerFibration p]

/-- Both endpoint fibers of the original inner fibration are quasicategories. -/
instance edgeEndpointFiber_quasicategory (i : Fin 2) :
    (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm i)) : Δ[0] ⟶ S)).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd _ _)

/-- Pull back an inner fibration along a base edge and identify its two endpoint fibers
with the original vertex fibers, in source-to-target order. -/
@[expose] noncomputable def ofEdge :
    SimplicialCorrespondence
      (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
      (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)) where
  total := pullback p e
  total_quasicategory := quasicategory_of_innerFibration (pullback.snd p e)
  projection := pullback.snd p e
  sourceIdentification := (edgeEndpointFiberIso p e 0).inv
  targetIdentification := (edgeEndpointFiberIso p e 1).inv
  sourceEquivalence := SimplicialMap.IsCategoricalEquivalence.of_isIso _
  targetEquivalence := SimplicialMap.IsCategoricalEquivalence.of_isIso _

end SimplicialCorrespondence
end HigherToposTheory
