module

public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies

/-!
# Vertex components of simplicial homotopies and triangles

In [HTT Proposition 5.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361), a
triangle of natural transformations restricts at each vertex to a composition
triangle in the correspondence. The restriction uses the three original edge
maps. It commutes with the functors used to restrict an associated cylinder or
project from the correspondence.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K L M : SSet.{u}}

/-- Evaluate a family of simplicial maps at a specified vertex of its parameter. -/
@[expose]
def vertexEvaluation (x : K _⦋0⦌) (T : K ⊗ L ⟶ M) : L ⟶ M :=
  lift (SSet.const x) (𝟙 L) ≫ T

/-- Evaluating vertices commutes with postcomposition in the ambient simplicial set. -/
@[reassoc]
theorem vertexEvaluation_postcomp {N : SSet.{u}} (x : K _⦋0⦌) (T : K ⊗ L ⟶ M) (g : M ⟶ N) :
    vertexEvaluation x (T ≫ g) = vertexEvaluation x T ≫ g :=
  (Category.assoc _ _ _).symm

/-- Changing the parameter of the family sends the evaluating vertex along that map. -/
@[reassoc]
theorem vertexEvaluation_whiskerRight {J : SSet.{u}} (x : J _⦋0⦌) (f : J ⟶ K)
    (T : K ⊗ L ⟶ M) :
    vertexEvaluation x ((f ▷ L) ≫ T) = vertexEvaluation (f.app (op ⦋0⦌) x) T := by
  unfold vertexEvaluation
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-- Restricting the shape of a family commutes with evaluation at the parameter vertex. -/
@[reassoc]
theorem vertexEvaluation_whiskerLeft {I : SSet.{u}} (x : K _⦋0⦌) (k : I ⟶ L)
    (T : K ⊗ L ⟶ M) :
    vertexEvaluation x ((K ◁ k) ≫ T) = k ≫ vertexEvaluation x T := by
  unfold vertexEvaluation
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- A family factoring through the parameter is constant at its evaluating vertex. -/
@[simp]
theorem vertexEvaluation_fst (x : K _⦋0⦌) (f : K ⟶ M) :
    vertexEvaluation x (fst K L ≫ f) = SSet.const (f.app (op ⦋0⦌) x) := by
  rw [vertexEvaluation_postcomp]
  change (lift (SSet.const x) (𝟙 L) ≫ fst K L) ≫ f = _
  rw [lift_fst, SSet.const_comp]

/-- Evaluating the shape projection gives the identity of the shape. -/
@[simp]
theorem vertexEvaluation_snd (x : K _⦋0⦌) : vertexEvaluation x (snd K L) = 𝟙 L :=
  lift_snd _ _

private theorem yonedaEquiv_symm_prism_edge :
    SSet.yonedaEquiv.symm ((SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} (p := 0) 0).val) =
      lift (SSet.stdSimplex.σ (0 : Fin 1)) (𝟙 (Δ[1] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm ((SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} (p := 0) 0).val.1) = _
    calc
      _ = SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1))) :=
        congrArg _ (SSet.prodStdSimplex₁.nonDegenerateEquiv_fst (0 : Fin 1))
      _ = _ := by rw [← SSet.yonedaEquiv_map, Equiv.symm_apply_apply]; rfl
  · rw [lift_snd, SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm ((SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} (p := 0) 0).val.2) = _
    calc
      _ = SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk₁ (1 : Fin 3)) :=
        congrArg _ (SSet.prodStdSimplex₁.nonDegenerateEquiv_snd (0 : Fin 1))
      _ = _ := SSet.yonedaEquiv.symm_apply_eq.mpr (by decide)

/-- The component of a simplicial homotopy is its actual edge at the given vertex. -/
theorem simplicialHomotopy_component_yoneda {f g : K ⟶ M} (η : SSet.Homotopy f g)
    (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x).edge =
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ η.h := by
  rw [Edge.ofSimplicialObjectHomotopy_edge]
  change SSet.yonedaEquiv.symm (((SSet.yonedaEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫ η.h).app _
      ((SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} (p := 0) 0).val)) = _
  rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_prism_edge,
    SSet.yonedaEquiv_symm_zero, ← Category.assoc]
  congr 1

/-- The simplex obtained by evaluating a triangle of maps has the three specified edges. -/
def vertexEvaluation_compStruct (x : K _⦋0⦌) (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ M)
    {a b c : M _⦋0⦌} {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c}
    (h₂ : vertexEvaluation x ((K ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ T) = SSet.yonedaEquiv.symm e₀₁.edge)
    (h₀ : vertexEvaluation x ((K ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ T) = SSet.yonedaEquiv.symm e₁₂.edge)
    (h₁ : vertexEvaluation x ((K ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ T) = SSet.yonedaEquiv.symm e₀₂.edge) :
    Edge.CompStruct e₀₁ e₁₂ e₀₂ := by
  refine Edge.CompStruct.mk (SSet.yonedaEquiv (vertexEvaluation x T)) ?_ ?_ ?_
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← vertexEvaluation_whiskerLeft, h₂, Equiv.apply_symm_apply]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← vertexEvaluation_whiskerLeft, h₀, Equiv.apply_symm_apply]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← vertexEvaluation_whiskerLeft, h₁, Equiv.apply_symm_apply]

/-- If a map out of `K ⊗ Δ[2]` has the given homotopies as faces, evaluating it at `x`
gives a composition triangle on their actual components. -/
def simplicialHomotopy_components_compStruct (x : K _⦋0⦌) (T : K ⊗ (Δ[2] : SSet.{u}) ⟶ M)
    {f₀ f₁ f₂ : K ⟶ M} (η₀₁ : SSet.Homotopy f₀ f₁) (η₁₂ : SSet.Homotopy f₁ f₂)
    (η₀₂ : SSet.Homotopy f₀ f₂)
    (h₂ : (K ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ T = η₀₁.h)
    (h₀ : (K ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ T = η₁₂.h)
    (h₁ : (K ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ T = η₀₂.h) :
    Edge.CompStruct (Edge.ofSimplicialObjectHomotopy η₀₁.toSimplicialObjectHomotopy x)
      (Edge.ofSimplicialObjectHomotopy η₁₂.toSimplicialObjectHomotopy x)
      (Edge.ofSimplicialObjectHomotopy η₀₂.toSimplicialObjectHomotopy x) := by
  apply vertexEvaluation_compStruct x T
  · exact (congrArg (vertexEvaluation x) h₂).trans (simplicialHomotopy_component_yoneda η₀₁ x).symm
  · exact (congrArg (vertexEvaluation x) h₀).trans (simplicialHomotopy_component_yoneda η₁₂ x).symm
  · exact (congrArg (vertexEvaluation x) h₁).trans (simplicialHomotopy_component_yoneda η₀₂ x).symm

/-- Reversing a composition triangle exchanges its two short sides and reverses its long side. -/
def opCompStruct {a b c : M _⦋0⦌} {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c}
    (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) : Edge.CompStruct (opEdge e₁₂) (opEdge e₀₁) (opEdge e₀₂) :=
  opTriangle τ

@[simp]
theorem opCompStruct_simplex {a b c : M _⦋0⦌} {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c}
    (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) : (opCompStruct τ).simplex = SSet.opObjEquiv.symm τ.simplex := by
  unfold opCompStruct opTriangle
  rfl

end

end HigherToposTheory
