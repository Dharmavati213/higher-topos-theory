module

import HigherToposTheory.Chapter2.SkeletalCellGluing
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
The two endpoints of the walking isomorphism give a diagram on the
vertices of the standard interval. The skeletal extension criterion
produces an extension with those endpoints. The relative criterion
glues a cylinder on the extended diagram while fixing both vertices.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

private abbrev step : (I.skeleton 1 : SSet.{0}) ⟶ I.skeleton 2 :=
  Subcomplex.homOfLE (I.skeleton.monotone (Nat.le_succ 1))

private def edge : I ⟶ coherentIso.{0} := yonedaEquiv.symm coherentIso.hom.edge

private def vertices : (I.skeleton 1 : SSet.{0}) ⟶ coherentIso.{0} :=
  (I.skeleton 1).ι ≫ edge

private def cell : I.nonDegenerate 1 :=
  ⟨yonedaEquiv (𝟙 I), stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1⟩

example : ∃ F : (I.skeleton 2 : SSet.{0}) ⟶ coherentIso.{0}, step ≫ F = vertices ∧
    stdSimplex.δ (1 : Fin 2) ≫ skeletalCell cell ≫ F = SSet.const coherentIso.x₀ ∧
    stdSimplex.δ (0 : Fin 2) ≫ skeletalCell cell ≫ F = SSet.const coherentIso.x₁ := by
  obtain ⟨F, hF⟩ := (exists_skeletal_extension_iff vertices).2 fun x ↦
    ⟨skeletalCell x ≫ (I.skeleton 2).ι ≫ edge, by
      rw [← Category.assoc, skeletalCell_boundary, Category.assoc, ← Category.assoc
        (Subcomplex.homOfLE _), Subcomplex.homOfLE_ι]
      rfl⟩
  have hcell : skeletalCell cell ≫ (I.skeleton 2).ι = 𝟙 I :=
    (skeletalCell_ι cell).trans (Equiv.symm_apply_apply _ _)
  have hb : (boundary 1).ι ≫ skeletalCell cell ≫ F = (boundary 1).ι ≫ edge := calc
    _ = skeletalCellBoundary cell ≫ vertices := by
      rw [← Category.assoc, skeletalCell_boundary, Category.assoc, hF]
    _ = (boundary 1).ι ≫ skeletalCell cell ≫ (I.skeleton 2).ι ≫ edge := by
      rw [← Category.assoc, skeletalCell_boundary, Category.assoc, ← Category.assoc
        (Subcomplex.homOfLE _), Subcomplex.homOfLE_ι]
      rfl
    _ = _ := by rw [← Category.assoc (skeletalCell cell), hcell, Category.id_comp]
  refine ⟨F, hF, ?_, ?_⟩
  · have h := congrArg (fun m ↦ boundary.ι (1 : Fin 2) ≫ m) hb
    simp only [boundary.ι_ι_assoc] at h
    exact h.trans (coherentIso.hom.δ_one_yonedaEquiv_symm.trans (yonedaEquiv_symm_zero _))
  · have h := congrArg (fun m ↦ boundary.ι (0 : Fin 2) ≫ m) hb
    simp only [boundary.ι_ι_assoc] at h
    exact h.trans (coherentIso.hom.δ_zero_yonedaEquiv_symm.trans (yonedaEquiv_symm_zero _))

example : IsHomotopicRelOver (terminal.from coherentIso.{0}) step
    (step ≫ ((I.skeleton 2).ι ≫ edge)) (((I.skeleton 2).ι ≫ edge) ≫ terminal.from _)
    ((I.skeleton 2).ι ≫ edge) ((I.skeleton 2).ι ≫ edge) :=
  (isHomotopicRelOver_skeletalStep_iff (by decide) _ _).2
    ⟨rfl, fun _ ↦ IsHomotopicRelOver.refl _ _ _⟩
