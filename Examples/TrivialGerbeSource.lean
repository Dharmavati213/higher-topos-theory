module

import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import all Examples.EilenbergMacLaneObjects
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225

/-! The degree-two trivial gerbe with canonical Eilenberg–Mac Lane factor over `B(ℤ/2)`. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.BandedGerbeLemma72225 HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.TrivialGerbeSource

noncomputable section

private instance : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/-- Over the nonfinal space `B(ℤ/2)`, the canonical degree-two Eilenberg–Mac Lane factor has a
section and the specified product projection gives a vertex of the unbanded gerbe classifier. -/
theorem exists_trivialGerbe_over_B2
    (A : CommGrp (discreteObjectsCategory spaces.{0})) :
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f = xB2),
      Nonempty (Edge (overcategoryVertex (Edge.id xB2))
        (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌)) ∧
      ¬ IsFinal spaces.{0} ((unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f) := by
  let hX := isInfinityTopos_spaces.{0}
  let p := abelianEMObject hX 2 A
  let e := arrowVertexEdge p.val
  obtain ⟨ht, htr, hconn⟩ := (isEilenbergMacLaneObject_iff).1
    (isEilenbergMacLaneObject_abelianEMObject hX 2 A)
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice xB2
  obtain ⟨q, hq, hlim, p₁, p₂, h₁, h₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 2 A)
  obtain ⟨s, _, f, hS, -, hs, -⟩ :=
    exists_trivialGerbeProductSource hX e ht ⟨htr, hconn⟩ π hπ hq hlim h₁ h₂
  exact ⟨f, hS, ⟨s.ofEq rfl hs.symm⟩, hS.symm ▸ not_isFinal_xB2⟩

end

end HigherToposTheory.Examples.TrivialGerbeSource
