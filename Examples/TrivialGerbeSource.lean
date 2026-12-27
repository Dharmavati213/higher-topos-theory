module

import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import all Examples.EilenbergMacLaneObjects
import all HigherToposTheory.Chapter6.DiscretePresheaves
import Mathlib.Data.ZMod.Defs
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225

/-! The degree-two trivial gerbe with canonical Eilenberg–Mac Lane factor over `B(ℤ/2)`. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225 HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.UndercategoryMappingFiber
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

private def twoCoefficients : CommGrp (discreteObjectsCategory spaces.{0}) :=
  letI : discreteSpacesπ₀.{0}.inv.Braided := .ofChosenFiniteProducts _
  discreteSpacesπ₀.{0}.inv.mapCommGrp.obj
    (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of (Multiplicative (ZMod 2))))

/-- The actual source for the discrete coefficient ℤ/2 over the nonfinal base `B(ℤ/2)`. -/
theorem exists_trivialTwoGerbe_over_B2 :
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f = xB2),
      Nonempty (Edge (overcategoryVertex (Edge.id xB2))
        (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌)) ∧
      ¬ IsFinal spaces.{0} ((unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f) := by
  let hX := isInfinityTopos_spaces.{0}
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let p := abelianEMObject hX 2 twoCoefficients
  obtain ⟨piK⟩ := nonempty_sphereHomotopyGroupData hX 1 (abelianEMTarget hX 2 twoCoefficients)
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (arrowVertexEdge p.val)
  let A := HomotopyCategory.objEquiv twoCoefficients.X
  obtain ⟨_, _⟩ := exists_pointedFibreIso_abelianEMObject hX 0 A twoCoefficients (Iso.refl _) piK P
  exact exists_trivialGerbe_over_B2 twoCoefficients

/-- The literal degree-two product over `B(ℤ/2)` has the pointed sphere fibre of the
transported discrete ℤ/2, including the group law. -/
theorem exists_trivialTwoGerbeProductBanding_over_B2 :
    let hX := isInfinityTopos_spaces.{0}
    letI : (sliceAt spaces.{0} xB2).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hX xB2
    letI := discSliceCart hX xB2
    letI := discSliceBraided hX xB2
    ∃ (π : GeometricMorphism.{0, 1} (sliceAt spaces.{0} xB2) spaces.{0})
      (A_S : (truncatedObjects 0 (sliceAt spaces.{0} xB2) : SSet.{1}) _⦋0⦌)
      (eG : (commGrpInverseImage π twoCoefficients).X ≅ HomotopyCategory.mk A_S)
      (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f = xB2)
      (α : ArrowShape.{1} ⟶ sliceAt spaces.{0} xB2)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id xB2))),
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt spaces.{0} xB2) _⦋0⦌) =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ α) ∧
      Nonempty (PointedSphereFibre π.sourceTopos 1 (edgeOfArrowShape α)
        (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id xB2)
        (grpObjOfDiscreteIso π.sourceTopos A_S (commGrpInverseImage π twoCoefficients).toGrp eG)) := by
  intro hX
  let : (sliceAt spaces.{0} xB2).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX xB2
  let := discSliceCart hX xB2
  let := discSliceBraided hX xB2
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory hX
  let A := HomotopyCategory.objEquiv twoCoefficients.X
  let eA : twoCoefficients.X ≅ HomotopyCategory.mk A := Iso.refl _
  obtain ⟨π, adjπ, -⟩ := hX.exists_geometricMorphism_slice xB2
  obtain ⟨qS, hqS, hlimS, _, _, hS₁, hS₂⟩ := exists_binaryProductCone hX xB2 A.val
  let A_S := constantSliceTruncatedVertex π adjπ A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val π adjπ A hqS hlimS hS₁ hS₂
  obtain ⟨qK, hqK, hlimK, _, _, hK₁, hK₂⟩ :=
    exists_binaryProductCone hX xB2 (abelianEMTarget hX 2 twoCoefficients)
  obtain ⟨f, hS, α, hα₀, -, hf, -, D⟩ :=
    exists_trivialGerbeProductBanding hX 0 xB2 A twoCoefficients eA π adjπ hqS hlimS hS₁ hS₂ A_S hAS
      hqK hlimK hK₁ hK₂
  exact ⟨π, A_S, _, f, hS, α, hα₀, hf, D⟩

end

end HigherToposTheory.Examples.TrivialGerbeSource
