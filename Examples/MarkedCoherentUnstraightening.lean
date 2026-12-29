module

import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts

/-! The transpose of a constant transformation into a properly marked diagram
over a walking arrow is a section with a marked, nondegenerate edge. -/

open CategoryTheory CartesianMonoidalCategory SSet
open HigherToposTheory
open scoped Simplicial MonoidalCategory

namespace MarkedCoherentUnstraighteningExamples

noncomputable section

universe u

private abbrev I : SSet.{u} := Δ[1]
private abbrev B := coherentRealization.obj I
private abbrev φ : coherentRealization.obj I ⟶ B := 𝟙 _
private abbrev M := MarkedSSetOver.mk (MarkedSSet.sharp.obj I) (𝟙 I)

set_option backward.isDefEq.respectTransparency false in
private def F : MarkedSimplicialPresheafDiagram B where
  diagram := ⟨SimplicialPresheaf.const B I⟩
  marked _ := (MarkedSSet.flat.obj I).marked
  const_mem _ := (MarkedSSet.flat.obj I).const_mem
  action_mem g := by
    intro e he
    rw [SimplicialPresheaf.translateSimplex_eq, SimplicialPresheaf.const_action]
    change lift g (e : I ⟶ I) ≫ snd _ I ∈ _
    rw [lift_snd]
    exact he

private theorem endpoints_distinct :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I) ≠ stdSimplex.δ (1 : Fin 2) := by
  intro h
  have h' := congrArg (fun g ↦ (SSet.yonedaEquiv g : I _⦋0⦌) 0) h
  exact absurd h' (by decide)

private theorem identity_unmarked (x : B) : (𝟙 I : I ⟶ I) ∉ F.marked x := by
  change 𝟙 I ∉ (MarkedSSet.flat.obj I).marked
  rintro ⟨v, hv⟩
  apply endpoints_distinct
  have h : stdSimplex.δ (0 : Fin 2) ≫ SSet.const v =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.const v := by
    simp only [SSet.comp_const]
  simpa only [hv, Category.comp_id] using h

private abbrev vertexZero : I.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

set_option backward.isDefEq.respectTransparency false in
private def toVertex : (coherentMarkedStraighteningFunctor φ).obj M ⟶ F := by
  let P := ((coherentMarkedStraighteningFunctor φ).obj M).diagram.presheaf
  let v (x : B) : P.value x ⟶ F.diagram.presheaf.value x := SSet.const vertexZero
  have hAction (x y : B) :
      P.action x y ≫ v x = (x ⟶[SSet.{u}] y) ◁ v y ≫ F.diagram.presheaf.action x y := by
    change _ = _ ≫ (SimplicialPresheaf.const B I).action x y
    rw [SimplicialPresheaf.const_action]
    change _ = _ ≫ snd _ I
    rw [whiskerLeft_snd]
    simp only [v, SSet.comp_const]
  let a : P.Transformation F.diagram.presheaf :=
    SimplicialPresheaf.Transformation.ofAction v hAction
  refine ⟨a, ?_⟩
  intro x e _
  have hv : a.mapValue x = v x :=
    SimplicialPresheaf.Transformation.mapValue_ofAction v hAction x
  change e ≫ a.mapValue x ∈ F.marked x
  rw [hv]
  exact ⟨vertexZero, (SSet.comp_const _ _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The target values omit their identity interval, but the transposed section
has a marked edge over the identity of the nonterminal base. -/
example :
    (∀ x : B, (𝟙 I : I ⟶ I) ∉ F.marked x) ∧
    ∃ e : I ⟶ (coherentMarkedUnstraightening φ F).left.obj,
      e ∈ (coherentMarkedUnstraightening φ F).left.marked ∧
        e ≫ (coherentMarkedUnstraightening φ F).hom.hom = 𝟙 I ∧
        stdSimplex.δ (0 : Fin 2) ≫ e ≠ stdSimplex.δ (1 : Fin 2) ≫ e := by
  let m := (coherentMarkedStraighteningAdjunction φ).homEquiv M F toVertex
  have hm : m.left.hom ≫ (coherentMarkedUnstraightening φ F).hom.hom = 𝟙 I :=
    congrArg MarkedSSet.Hom.hom (Over.w m)
  refine ⟨identity_unmarked, m.left.hom, ?_, hm, ?_⟩
  · have h := m.left.map_mem (MarkedSSet.mem_sharp_marked I (𝟙 I))
    change 𝟙 I ≫ m.left.hom ∈ (coherentMarkedUnstraightening φ F).left.marked at h
    rwa [Category.id_comp] at h
  · intro h
    apply endpoints_distinct
    have hc := congrArg (· ≫ (coherentMarkedUnstraightening φ F).hom.hom) h
    simpa only [Category.assoc, hm, Category.comp_id] using hc

end

end MarkedCoherentUnstraighteningExamples
