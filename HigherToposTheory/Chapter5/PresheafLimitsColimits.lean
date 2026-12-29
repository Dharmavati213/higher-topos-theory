module

public import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
public import HigherToposTheory.Chapter4.SpacesLimitExistence
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Small limits and colimits of presheaves

[HTT Corollary 5.1.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=337)
gives all small limits and colimits in the quasicategory of small-space-valued
presheaves. Opposing the pointwise functor colimit construction gives actual
limiting cones. The defining restriction equations retain the given diagrams.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise existence of a limit for a diagram in a functor quasicategory. -/
theorem exists_limitDiagram_functorSimplicialSet {K A D : SSet.{u}} [D.Quasicategory]
    (q : K ⟶ functorSimplicialSet A D)
    (h : ∀ a : A _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ c = q ≫ evalAtVertex a D ∧ IsLimitDiagram c) :
    ∃ c : simplicialLeftCone K ⟶ functorSimplicialSet A D,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  let e := functorSimplicialSetOpIso A D
  let X := functorSimplicialSet A D
  let qOp := opFunctor.map q ≫ e.hom
  let : D.op.Quasicategory := quasicategory_op
  have hOp (a : A.op _⦋0⦌) : ∃ c : simplicialRightCone K.op ⟶ D.op,
      simplicialRightConeDiagram.app K.op ≫ c = qOp ≫ evalAtVertex a D.op ∧
        IsColimitDiagram c := by
    obtain ⟨c, hc, hLim⟩ := h (opObjEquiv a)
    refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hLim⟩
    have ha : e.hom ≫ evalAtVertex a D.op = opFunctor.map (evalAtVertex (opObjEquiv a) D) := by
      simpa only [e, Equiv.symm_apply_apply] using
        functorSimplicialSetOpIso_hom_evalAtVertex (opObjEquiv a) D
    change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c =
      (opFunctor.map q ≫ e.hom) ≫ evalAtVertex a D.op
    rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
      ← opFunctor.map_comp, hc, opFunctor.map_comp, Category.assoc, ha]
  obtain ⟨c, hc, hColim⟩ := exists_colimitDiagram_functorSimplicialSet qOp hOp
  let : X.Quasicategory := functorSimplicialSet_quasicategory A D
  let : X.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet A.op D.op).Quasicategory :=
    functorSimplicialSet_quasicategory A.op D.op
  have hOppColim : IsColimitDiagram (c ≫ e.inv) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hColim
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let r : simplicialLeftCone K ⟶ X :=
    opFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c ≫ e.inv)
  have hr : oppositeLimitConeDiagram r = c ≫ e.inv := by
    change (simplicialLeftConeOpIso K).inv ≫
      opFunctor.map (opFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c ≫ e.inv)) = c ≫ e.inv
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  refine ⟨r, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite r).2 (hr.symm ▸ hOppColim)⟩
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change opFunctor.map (simplicialLeftConeDiagram.app K ≫ r) = opFunctor.map q
  rw [opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
  change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram r = opFunctor.map q
  have hc' : simplicialRightConeDiagram.app K.op ≫ c = opFunctor.map q ≫ e.hom := hc
  rw [hr, ← Category.assoc, hc', Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem exists_limitAndColimitDiagrams_functorSpaces {K A : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    (q : K ⟶ functorSimplicialSet A spaces.{u}) :
    (∃ c : simplicialLeftCone K ⟶ functorSimplicialSet A spaces.{u},
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c) ∧
    (∃ c : simplicialRightCone K ⟶ functorSimplicialSet A spaces.{u},
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c) :=
  ⟨exists_limitDiagram_functorSimplicialSet q (fun a ↦ by
      obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces (q ≫ evalAtVertex a spaces.{u})
      exact ⟨c, hc, hLim⟩),
    exists_colimitDiagram_functorSpaces q⟩

/-- HTT Corollary 5.1.2.4. Small-space-valued presheaves on any simplicial
base admit limits and colimits of all degreewise-small shapes. -/
theorem exists_limitAndColimitDiagrams_presheavesWithSmallSpaces {K A : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    (q : K ⟶ presheavesWith.{u + 1, u + 1} spaces.{u} A) :
    (∃ c : simplicialLeftCone K ⟶ presheavesWith.{u + 1, u + 1} spaces.{u} A,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c) ∧
    (∃ c : simplicialRightCone K ⟶ presheavesWith.{u + 1, u + 1} spaces.{u} A,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c) :=
  exists_limitAndColimitDiagrams_functorSpaces q

/-- The small-base case of HTT Corollary 5.1.2.4, for Book `presheaves`. -/
theorem exists_limitAndColimitDiagrams_presheaves {K : SSet.{u + 1}} {A : SSet.{u}}
    [FunctorToTypes.Small.{u} K] (q : K ⟶ presheaves A) :
    (∃ c : simplicialLeftCone K ⟶ presheaves A,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c) ∧
    (∃ c : simplicialRightCone K ⟶ presheaves A,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c) :=
  exists_limitAndColimitDiagrams_functorSpaces q

end HigherToposTheory
