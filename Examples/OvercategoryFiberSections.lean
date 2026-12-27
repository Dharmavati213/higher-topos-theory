module

import HigherToposTheory.Chapter4.OvercategoryFiberSections
import HigherToposTheory.Chapter2.HomotopicMorphisms

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

namespace Examples.OvercategoryFiberSections

noncomputable section

private abbrev W := coherentIso.{0}
private instance : W.KanComplex := coherentIso_kanComplex

private def diagram : (Δ[1] : SSet.{0}) ⟶ W :=
  (coherentIso.homEquivVertices _).symm fun z =>
    if stdSimplex.obj₀Equiv z = 0 then WalkingIso.zero else WalkingIso.one

private def endpoint (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The natural comparison carries evaluation at the first endpoint of a nonconstant
diagram to the corresponding restriction of sections. -/
theorem overcategoryFiberSections_restrict_moving :
    endpoint 0 ≫ diagram ≠ endpoint 1 ≫ diagram ∧
    (let x := coherentIso.x₀
     let p := endpoint 0 ≫ diagram
     let h : endpoint 0 ≫ diagram ≫ 𝟙 W = p := by simp [p]
     classOf (X := kanOvercategoryApexFiber diagram x) (Y := kanOvercategoryApexFiber p x)
        (overcategoryApexFiberChange diagram x (endpoint 0) (𝟙 W) h) ≫
          (overcategoryFiberSectionsIso p x).hom =
       (overcategoryFiberSectionsIso diagram x).hom ≫ classOf
        (X := kanJoinRightMapping (SSet.const x) diagram)
        (Y := kanJoinRightMapping (SSet.const x) p)
        (joinRightMappingChange (SSet.const x) diagram (𝟙 Δ[0]) (endpoint 0) (𝟙 W)
          (by simp) h)) := by
  constructor
  · intro h
    have ht := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ W ↦
      coherentIso.homEquivVertices _ f (stdSimplex.obj₀Equiv.symm 0)) h
    rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply] at ht
    change coherentIso.homEquivVertices _ diagram (stdSimplex.obj₀Equiv.symm 0) =
      coherentIso.homEquivVertices _ diagram (stdSimplex.obj₀Equiv.symm 1) at ht
    simp only [diagram, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at ht
    have h01 : WalkingIso.zero = WalkingIso.one := by simpa using ht
    exact Bool.noConfusion (congrArg WalkingIso.equivBool h01)
  · exact overcategoryFiberSectionsIso_change diagram _ (endpoint 0) (𝟙 W) (by simp)

end

end Examples.OvercategoryFiberSections
