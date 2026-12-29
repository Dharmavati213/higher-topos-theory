module

import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter3.CartesianExponentials

/-!
The identity diagram of the opposite walking arrow varies between its two
original vertices. Take the opposite of a specified cocone on the identity
of the walking arrow and postcompose this limit cone with the printed map.
-/

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PrintedYonedaLimits

noncomputable section

universe u

private abbrev WalkingArrow := (Δ[1] : SSet.{u}).op
private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev yoneda : L.obj WalkingArrow.{u} ⟶
    (ihom (L.obj WalkingArrow.{u}.op)).obj spaces.{u} :=
  curry (Functor.LaxMonoidal.μ L WalkingArrow.op WalkingArrow ≫ printedYonedaMap WalkingArrow)

private def leftVertex : WalkingArrow.{u} _⦋0⦌ :=
  SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))

private def rightVertex : WalkingArrow.{u} _⦋0⦌ :=
  SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))

private theorem vertices_ne : leftVertex.{u} ≠ rightVertex.{u} := by
  intro h
  have e := congrArg (fun x : WalkingArrow.{u} _⦋0⦌ ↦
    SSet.stdSimplex.obj₀Equiv (SSet.opObjEquiv x)) h
  have h01 : (0 : Fin 2) = 1 := by
    simpa only [leftVertex, rightVertex, Equiv.apply_symm_apply] using e
  exact (by decide : (0 : Fin 2) ≠ 1) h01

private theorem exists_originalCone : ∃ q : simplicialLeftCone WalkingArrow.{u} ⟶ WalkingArrow.{u},
    simplicialLeftConeDiagram.app _ ≫ q = 𝟙 _ ∧ IsLimitDiagram q := by
  obtain ⟨c, hc, h⟩ := exists_isColimitDiagram_stdSimplex 1 (𝟙 (Δ[1] : SSet.{u}))
  refine ⟨oppositeCoconeDiagram c, ?_, (isColimitDiagram_iff_isLimitDiagram_opposite c).1 h⟩
  change simplicialJoinInr _ _ ≫ oppositeCoconeDiagram c = _
  rw [oppositeCoconeDiagram_restrict, hc, opFunctor.map_id]
  rfl

private def originalCone : simplicialLeftCone WalkingArrow.{u} ⟶ WalkingArrow.{u} :=
  Classical.choose exists_originalCone

private theorem originalCone_base : simplicialLeftConeDiagram.app _ ≫ originalCone.{u} = 𝟙 _ :=
  (Classical.choose_spec exists_originalCone).1

/-- The base of the actual input cone is nonconstant on vertices. -/
example :
    (simplicialLeftConeDiagram.app _ ≫ originalCone.{u}).app (op ⦋0⦌) leftVertex ≠
    (simplicialLeftConeDiagram.app _ ≫ originalCone.{u}).app (op ⦋0⦌) rightVertex := by
  rw [originalCone_base]
  exact vertices_ne

private def imageCone : simplicialLeftCone (L.obj WalkingArrow.{u}) ⟶ presheaves WalkingArrow.{u} :=
  (printedYonedaLiftedConeIso WalkingArrow).inv ≫ L.map originalCone ≫ yoneda

/-- Restricting the actual image cone returns the original Yoneda diagram. -/
example : simplicialLeftConeDiagram.app _ ≫ imageCone.{u} = yoneda := by
  change simplicialLeftConeDiagram.app _ ≫
    (printedYonedaLiftedConeIso WalkingArrow).inv ≫ L.map originalCone ≫ yoneda.{u} = _
  rw [← Category.assoc (simplicialLeftConeDiagram.app _), printedYonedaLiftedConeIso_diagram,
    ← Category.assoc, ← Functor.map_comp, originalCone_base]
  change L.map (𝟙 WalkingArrow.{u}) ≫ yoneda = yoneda
  rw [L.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The original image cone is limiting, and the literal evaluation at
either original presheaf vertex is limiting as well. -/
example : IsLimitDiagram imageCone.{u} ∧
    ∀ x : WalkingArrow.{u} _⦋0⦌,
      IsLimitDiagram (imageCone ≫ evalAtVertex (ULift.up (SSet.opObjEquiv.symm x)) spaces.{u}) := by
  let : WalkingArrow.{u}.Quasicategory := quasicategory_op
  have h := isLimitDiagram_printedYoneda originalCone.{u} (Classical.choose_spec exists_originalCone).2
  refine ⟨h, fun x ↦ ?_⟩
  let c := (printedYonedaLiftedConeIso WalkingArrow.{u}).inv ≫ L.map originalCone
  -- Prove the evaluated claim using the actual lifted source cone.
  have hc : IsLimitDiagram c := by
    exact isLimitDiagram_printedYonedaLiftedCone originalCone
      (Classical.choose_spec exists_originalCone).2
  have he := isLimitDiagram_printedYoneda_evaluation c hc
    (ULift.up (SSet.opObjEquiv.symm x))
  change IsLimitDiagram ((c ≫ yoneda) ≫ _)
  rw [Category.assoc]
  exact he

end

end HigherToposTheory.Examples.PrintedYonedaLimits
