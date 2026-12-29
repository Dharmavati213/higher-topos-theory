module

import HigherToposTheory.Chapter3.SliceCylinderCartesianEdges
import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import Mathlib.CategoryTheory.Limits.Over

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.SimplicialSliceCylinder
open scoped Simplicial

namespace SliceCylinderCartesianEdgesExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev parameter := coherentIso.{0}
private abbrev forward : interval ⟶ parameter := SSet.yonedaEquiv.symm coherentIso.hom.edge

private noncomputable abbrev projection (B : SSet.{0}) : B ⊗ parameter ⟶ B := fst _ _

private noncomputable def family {A B : SSet.{0}} (b : A ⟶ B) : A ⊗ interval ⟶ B ⊗ parameter :=
  lift (fst _ _ ≫ b) (snd _ _ ≫ forward)

private theorem vertical_parameter {A B : SSet.{0}} (b : A ⟶ B) (x : A _⦋0⦌) :
    lift (SSet.const x) (𝟙 interval) ≫ family b ≫ snd B parameter = forward := by
  simp [family]

private theorem projection_cartesian {B : SSet.{0}} (f : interval ⟶ B ⊗ parameter) :
    IsCartesianEdge (projection B) f := by
  have hRight : IsRightFibration (projection B) := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  exact ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge (projection B)).1 hRight).2 f

private theorem forward_endpoints_ne :
    stdSimplex.δ (1 : Fin 2) ≫ forward ≠ stdSimplex.δ (0 : Fin 2) ≫ forward := by
  intro h
  have hVertices := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ parameter ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) h
  simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at hVertices
  exact Bool.false_ne_true hVertices

private noncomputable abbrev firstVertex : (interval ⊗ parameter) _⦋0⦌ :=
  SSet.yonedaEquiv (lift (stdSimplex.δ (1 : Fin 2)) (SSet.const coherentIso.x₀))

-- The boundary of a standard interval detects a nonconstant Cartesian
-- vertical family on its product with the walking isomorphism.
example :
    (∀ x : (interval ⊗ parameter) _⦋0⦌,
      IsCartesianEdge (projection interval) (lift (SSet.const x) (𝟙 interval) ≫
        family (projection interval))) ∧
    (stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const firstVertex) (𝟙 interval) ≫
        family (projection interval) ≠
      stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const firstVertex) (𝟙 interval) ≫
        family (projection interval)) := by
  refine ⟨(forall_isCartesianEdge_vertical_iff_of_boundary (n := 1) (by decide)
    (projection interval) (projection interval) (family (projection interval)) (𝟙 interval)).2
      (fun _ ↦ projection_cartesian _), ?_⟩
  intro h
  apply forward_endpoints_ne
  have he := congrArg (· ≫ snd interval parameter) h
  simpa only [Category.assoc, vertical_parameter] using he

private noncomputable abbrev diagram := Discrete.functor (fun _ : Bool ↦ interval)
private noncomputable abbrev c := colimit.toOver diagram
private noncomputable abbrev base := colimit diagram
private noncomputable abbrev pullbackFamily : pullback c.pt.hom (projection base) ⊗ interval ⟶
    base ⊗ parameter :=
  family (pullback.snd c.pt.hom (projection base) ≫ projection base)

-- Two interval summands detect the Cartesian condition on the pullback
-- cylinder. Its restrictions to both summands still traverse the same
-- nondegenerate walking-isomorphism edge.
example :
    (∀ x : (pullback c.pt.hom (projection base)) _⦋0⦌,
      IsCartesianEdge (projection base) (lift (SSet.const x) (𝟙 interval) ≫ pullbackFamily)) ∧
    (∀ (i : Discrete Bool) (x : (pullback ((colimit.toCostructuredArrow diagram ⋙
        CostructuredArrow.toOver diagram base).obj i).hom (projection base)) _⦋0⦌),
      lift (SSet.const x) (𝟙 interval) ≫
          (((Over.pullback (projection base)).map (c.ι.app i)).left ▷ interval) ≫
            pullbackFamily ≫ snd base parameter = forward) := by
  refine ⟨(forall_isCartesianEdge_vertical_iff_of_isColimit (colimit.isColimitToOver diagram)
    (projection base) (projection base) pullbackFamily (𝟙 interval)).2
      (fun _ _ ↦ projection_cartesian _), ?_⟩
  intro i x
  let m := ((Over.pullback (projection base)).map (c.ι.app i)).left
  change lift (SSet.const x) (𝟙 interval) ≫ (m ▷ interval) ≫ pullbackFamily ≫ snd base parameter = forward
  simp [pullbackFamily, family]

end SliceCylinderCartesianEdgesExamples
