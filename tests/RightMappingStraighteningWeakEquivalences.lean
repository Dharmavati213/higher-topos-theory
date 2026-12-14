import HigherToposTheory

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories RightMappingComparison Straightening
open scoped Simplicial

universe u

namespace RightMappingStraighteningWeakEquivalencesTest

local notation "R" => coherentRealization
local notation "vtx" => coherentRealizationObjectsIso

private theorem simplexQuasicategory (n : ℕ) : (Δ[n] : SSet.{u}).Quasicategory := by
  let e := stdSimplex.isoNerve.{u} n
  refine ⟨fun _ _ σ h₀ hₙ => ?_⟩
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hₙ (σ ≫ e.hom)
  refine ⟨τ ≫ e.inv, ?_⟩
  rw [← Category.assoc, ← hτ, Category.assoc, e.hom_inv_id, Category.comp_id]

private def firstMark (n : ℕ) : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private def lastMark (n : ℕ) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm (Fin.last n)

theorem pointedRaw :
    simplicialGeometricWeakEquivalences (pointToSliceStraightening R vtx (firstMark.{u} 0)
      (firstMark 0)) ∧
    simplicialGeometricWeakEquivalences (fromStraightening R vtx (firstMark.{u} 0) (firstMark 0)) := by
  let : (Δ[0] : SSet.{u}).Quasicategory := simplexQuasicategory 0
  exact ⟨simplicialGeometricWeakEquivalences_pointToSliceStraightening _ _,
    simplicialGeometricWeakEquivalences_fromStraightening _ _⟩

theorem pointedLocalization :
    IsIso (simplicialGeometricWeakEquivalences.Q.map
      (pointToSliceStraightening R vtx (firstMark.{u} 0) (firstMark 0))) ∧
    IsIso (simplicialGeometricWeakEquivalences.Q.map
      (fromStraightening R vtx (firstMark.{u} 0) (firstMark 0))) := by
  let : (Δ[0] : SSet.{u}).Quasicategory := simplexQuasicategory 0
  exact ⟨isIso_map_pointToSliceStraightening _ _ simplicialGeometricWeakEquivalences.Q,
    isIso_map_fromStraightening _ _ simplicialGeometricWeakEquivalences.Q⟩

private abbrev x := firstMark.{u} 2
private abbrev y := lastMark.{u} 2
private noncomputable abbrev g := pointToSliceStraightening R vtx x.{u} y
private noncomputable abbrev f := fromStraightening R vtx x.{u} y

private noncomputable abbrev coneComparison :=
  relativeRightConeMap (identityInclusion y.{u}) (pointOvercategoryIdentity_comp_projection y)

theorem distinctConeMarks :
    x.{u} ≠ y ∧
    coneComparison.{u}.app (op ⦋0⦌) (atBase (pointMap y) x) = atBase (sliceProjection y) x ∧
    coneComparison.{u}.app (op ⦋0⦌) (apex (pointMap y)) = apex (sliceProjection y) ∧
    (project y.{u}).app (op ⦋0⦌) (atBase (sliceProjection y) x) = x ∧
    (project y.{u}).app (op ⦋0⦌) (apex (sliceProjection y)) = y := by
  refine ⟨?_, map_atBase x (identityInclusion y) (pointOvercategoryIdentity_comp_projection y),
    map_apex (identityInclusion y) (pointOvercategoryIdentity_comp_projection y),
    project_atBase x y, project_apex y⟩
  intro h
  exact (by decide : (0 : Fin 3) ≠ Fin.last 2) (stdSimplex.obj₀Equiv.symm.injective h)

theorem distinctRaw :
    simplicialGeometricWeakEquivalences g.{u} ∧ simplicialGeometricWeakEquivalences f.{u} := by
  let : (Δ[2] : SSet.{u}).Quasicategory := simplexQuasicategory 2
  exact ⟨simplicialGeometricWeakEquivalences_pointToSliceStraightening x y,
    simplicialGeometricWeakEquivalences_fromStraightening x y⟩

theorem distinctComponents :
    Function.Bijective (zerothHomotopyMap (toTop.map g.{u}).hom) ∧
    Function.Bijective (zerothHomotopyMap (toTop.map f.{u}).hom) :=
  ⟨distinctRaw.1.1, distinctRaw.2.1⟩

theorem distinctGroups
    (a : toTop.obj (realizedHom R vtx (atBase (pointMap y.{u}) x) (apex (pointMap y))))
    (b : toTop.obj (realizedHom R vtx (atBase (sliceProjection y.{u}) x) (apex (sliceProjection y))))
    (n : ℕ) :
    Function.Bijective (homotopyGroupMap (toTop.map g).hom a n) ∧
    Function.Bijective (homotopyGroupMap (toTop.map f).hom b n) :=
  ⟨distinctRaw.1.2 a n, distinctRaw.2.2 b n⟩

theorem distinctLocalization :
    IsIso (simplicialGeometricWeakEquivalences.Q.map g.{u}) ∧
    IsIso (simplicialGeometricWeakEquivalences.Q.map f.{u}) := by
  let : (Δ[2] : SSet.{u}).Quasicategory := simplexQuasicategory 2
  exact ⟨isIso_map_pointToSliceStraightening x y simplicialGeometricWeakEquivalences.Q,
    isIso_map_fromStraightening x y simplicialGeometricWeakEquivalences.Q⟩

#print axioms simplicialGeometricWeakEquivalences_pointToSliceStraightening
#print axioms simplicialGeometricWeakEquivalences_fromStraightening
#print axioms isIso_map_pointToSliceStraightening
#print axioms isIso_map_fromStraightening
#print axioms pointedRaw
#print axioms pointedLocalization
#print axioms distinctConeMarks
#print axioms distinctRaw
#print axioms distinctComponents
#print axioms distinctGroups
#print axioms distinctLocalization

end RightMappingStraighteningWeakEquivalencesTest
