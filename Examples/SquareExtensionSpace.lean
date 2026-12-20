module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.SquareExtensionSpace
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite SimplexCategory SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace SquareExtensionSpace

/-- A nonidentity tetrahedron into a standard simplex. -/
def tetrahedron : (Δ[3] : SSet.{0}) ⟶ Δ[4] :=
  stdSimplex.δ 1

/-- The square obtained by restricting the original tetrahedron. -/
def boundaryDiagram : (squareExtensionBoundary : SSet.{0}) ⟶ Δ[4] :=
  squareExtensionBoundary.ι ≫ tetrahedron

/-- The two triangles of the original square have different middle vertices. -/
theorem boundaryDiagram_distinct :
    SimplicialSquareGluing.triangle10 ≫ squareExtensionBoundaryIso.hom ≫ boundaryDiagram ≠
      SimplicialSquareGluing.triangle01 ≫ squareExtensionBoundaryIso.hom ≫ boundaryDiagram := by
  rw [boundaryDiagram, triangle10_squareExtensionBoundaryIso_assoc,
    triangle01_squareExtensionBoundaryIso_assoc]
  intro h
  have h' := congrArg (fun f : (Δ[2] : SSet.{0}) ⟶ Δ[4] ↦
    SSet.yonedaEquiv f (1 : Fin 3)) h
  exact (by decide : (2 : Fin 5) ≠ 3) h'

/-- The chosen tetrahedron defines an extension of the fixed nonconstant square. -/
def originalExtension : (Δ[0] : SSet.{0}) ⟶ squareExtensionFiber boundaryDiagram :=
  (squareExtensionFiberHomEquiv boundaryDiagram).symm
    ⟨fst (Δ[3] : SSet.{0}) Δ[0] ≫ tetrahedron, by
      simp only [whiskerRight_fst_assoc, boundaryDiagram]⟩

/-- Passing through the original iterated-slice mapping space recovers the
chosen nonidentity tetrahedron. -/
theorem comparison_recovers_tetrahedron :
    (squareExtensionFiberHomEquiv boundaryDiagram
      (originalExtension ≫ squareExtensionFiberToMappingSpace boundaryDiagram ≫
        squareMappingSpaceToExtensionFiber boundaryDiagram)).val =
      fst (Δ[3] : SSet.{0}) Δ[0] ≫ tetrahedron := by
  let i := squareExtensionBoundary.ι ▷ (Δ[0] : SSet.{0})
  have hi : Function.Surjective (i.app (op ⦋0⦌)) := by
    rintro ⟨x, y⟩
    obtain ⟨x', hx'⟩ := squareExtensionBoundary_surjective_vertices x
    exact ⟨⟨x', y⟩, Prod.ext hx' rfl⟩
  apply stdSimplex_hom_ext_of_surjective_vertices i hi
  exact ((squareExtensionFiberHomEquiv boundaryDiagram _).property).trans
    (show i ≫ (fst (Δ[3] : SSet.{0}) Δ[0] ≫ tetrahedron) = _ by
      simp only [i, whiskerRight_fst_assoc, boundaryDiagram]).symm

/-- Prescribe the same two triangles with their middle vertices interchanged. -/
def swappedSquare : (squareExtensionBoundary : SSet.{0}) ⟶ Δ[4] :=
  squareExtensionBoundaryIso.inv ≫ SimplicialSquareGluing.isPushout.desc
    (stdSimplex.δ 1 ≫ tetrahedron)
    (stdSimplex.δ 2 ≫ tetrahedron) (by
      simp only [← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i <;> rfl)

/-- The square with swapped middle vertices cannot extend across the directed edge 1 → 2. -/
theorem swappedSquare_no_extension :
    IsEmpty ((Δ[0] : SSet.{0}) ⟶ squareExtensionFiber swappedSquare) := by
  refine ⟨fun t ↦ ?_⟩
  let d := (squareExtensionFiberHomEquiv swappedSquare t).val
  let t₀ := SSet.stdSimplex.isTerminalObj₀.from (Δ[3] : SSet.{0})
  let g := lift (𝟙 (Δ[3] : SSet.{0})) t₀ ≫ d
  have h : squareExtensionBoundary.ι ≫ g = swappedSquare := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
    have h' :
        squareExtensionBoundary.ι ≫ t₀ =
          SSet.stdSimplex.isTerminalObj₀.from (squareExtensionBoundary : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h']
    have hf : lift squareExtensionBoundary.ι (SSet.stdSimplex.isTerminalObj₀.from _) =
        lift (𝟙 (squareExtensionBoundary : SSet.{0}))
          (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (squareExtensionBoundary.ι ▷ Δ[0]) := by
      rw [lift_whiskerRight, Category.id_comp]
    rw [hf, Category.assoc]
    change _ ≫ (squareExtensionBoundary.ι ▷ (Δ[0] : SSet.{0})) ≫ d = _
    rw [(squareExtensionFiberHomEquiv swappedSquare t).property, lift_fst_assoc,
      Category.id_comp]
  have hl : stdSimplex.δ (2 : Fin 4) ≫ g = stdSimplex.δ 1 ≫ tetrahedron := by
    rw [← triangle10_squareExtensionBoundaryIso, Category.assoc, Category.assoc, h,
      swappedSquare, Iso.hom_inv_id_assoc]
    exact SimplicialSquareGluing.isPushout.inl_desc _ _ _
  have hr : stdSimplex.δ (1 : Fin 4) ≫ g = stdSimplex.δ 2 ≫ tetrahedron := by
    rw [← triangle01_squareExtensionBoundaryIso, Category.assoc, Category.assoc, h,
      swappedSquare, Iso.hom_inv_id_assoc]
    exact SimplicialSquareGluing.isPushout.inr_desc _ _ _
  have hl' : SSet.yonedaEquiv g (1 : Fin 4) = (3 : Fin 5) := by
    have e := congrArg (fun a : (Δ[2] : SSet.{0}) ⟶ Δ[4] ↦ SSet.yonedaEquiv a (1 : Fin 3)) hl
    rw [stdSimplex.yonedaEquiv_δ_comp] at e
    exact e
  have hr' : SSet.yonedaEquiv g (2 : Fin 4) = (2 : Fin 5) := by
    have e := congrArg (fun a : (Δ[2] : SSet.{0}) ⟶ Δ[4] ↦ SSet.yonedaEquiv a (1 : Fin 3)) hr
    rw [stdSimplex.yonedaEquiv_δ_comp] at e
    exact e
  have hle : SSet.yonedaEquiv g (1 : Fin 4) ≤ SSet.yonedaEquiv g (2 : Fin 4) :=
    (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv g)).monotone (by decide)
  rw [hl', hr'] at hle
  exact (by decide : ¬ ((3 : Fin 5) ≤ 2)) hle


end SquareExtensionSpace
