module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
# Filtered colimits of functors that preserve a small limit diagram

[HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412) says that the
colimit functor `Fun(K, 𝒮) ⟶ 𝒮` of a `κ`-filtered simplicial set `K` preserves `κ`-small limits.
This module puts the statement in the form needed for sheaf conditions.

* `IsKappaFiltered.isLimitDiagram_comp_of_pointwise_colimitDiagram`: let `c` be a `κ`-small cone in
  `A`, and let `q : K▹ ⟶ Fun(A, 𝒮)` be a pointwise colimit diagram. If every functor in the
  base of `q` sends `c` to a limit diagram, then so does the functor at the cone point.
* `IsKappaFiltered.isPullbackSquare_comp_of_pointwise_colimitDiagram`: the case of a square in `A`.

A cone `Λ ⟶ A` turns `q` into a colimit diagram in `Fun(Λ, 𝒮)`. Its cone point is equivalent to the
composite of the transposed diagram `Λ ⟶ Fun(K, 𝒮)` with the colimit functor, because both are
colimits of the same diagram `K ⟶ Fun(Λ, 𝒮)`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A K L : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

set_option backward.isDefEq.respectTransparency false in
/-- Let `q : K▹ ⟶ Fun(Λ, 𝒮)` be a colimit diagram. The functor at its cone point is equivalent to
the composite of the colimit functor of `K` with the transpose `Λ ⟶ Fun(K, 𝒮)` of the base of
`q`. -/
private theorem areHomotopic_apex_transpose {Λ : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ (ihom Λ).obj spaces.{u}) (hq : IsColimitDiagram q) :
    AreHomotopic ((functionSpaceVertexEquiv Λ spaces.{u}).symm (colimitConeApex q))
      (transposeFamily (simplicialRightConeDiagram.app K ≫ q) ≫ spaceColimitFunctor K) := by
  let C := spaces.{u}
  let p := simplicialRightConeDiagram.app K ≫ q
  let t : Λ ⟶ (ihom K).obj C := transposeFamily p
  let r := spaceColimitCone K ≫ (pre t).app C
  let : ((ihom Λ).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : IsColimitDiagram r :=
    isColimitDiagram_spaceFamily_pre t (isColimitDiagram_spaceColimitCone K)
  have hb : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r := by
    dsimp only [r]
    rw [← Category.assoc, spaceColimitCone_base]
    change p = transposeFamily (𝟙 ((ihom K).obj C)) ≫ (pre t).app C
    rw [← transposeFamily_pre, Category.comp_id]
    exact (transposeFamily_twice p).symm
  have hrApex : colimitConeApex r = functionSpaceVertexEquiv Λ C (t ≫ spaceColimitFunctor K) := by
    unfold colimitConeApex
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
      spaceColimitCone K ≫ (pre t).app C) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← functionSpaceVertexEquiv_pre]
    have h : functionSpaceVertexEquiv ((ihom K).obj C) C (spaceColimitFunctor K) =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ spaceColimitCone K) :=
      Equiv.apply_symm_apply _ _
    exact congrArg (fun z ↦ ((pre t).app C).app (op ⦋0⦌) z) h.symm
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base hq hr hb
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  change Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
    SSet.HomotopyCategory.mk (functionSpaceVertexEquiv Λ C (t ≫ spaceColimitFunctor K)))
  rw [← hrApex]
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A `κ`-filtered colimit of functors preserves the `κ`-small limit diagrams that all the
functors preserve.** Let `c` be a cone in `A` over a `κ`-small diagram, and let
`q : K▹ ⟶ Fun(A, 𝒮)` be a cone of functors whose values at the objects of `c` are colimit diagrams.
If every functor in the base of `q` sends `c` to a limit diagram, then so does the functor at the
cone point of `q`. -/
theorem IsKappaFiltered.isLimitDiagram_comp_of_pointwise_colimitDiagram {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ) (hL : HasCardinalLT L.N κ) (c : simplicialLeftCone L ⟶ A)
    (q : simplicialRightCone K ⟶ (ihom A).obj spaces.{u})
    (hq : ∀ x : (simplicialLeftCone L) _⦋0⦌,
      IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) spaces.{u}))
    (hc : ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A spaces.{u}).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex q)) := by
  let C := spaces.{u}
  have hpre (z : ((ihom A).obj C) _⦋0⦌) :
      (functionSpaceVertexEquiv _ C).symm (((pre c).app C).app (op ⦋0⦌) z) =
        c ≫ (functionSpaceVertexEquiv A C).symm z := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv A C).surjective z
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let q' : simplicialRightCone K ⟶ (ihom (simplicialLeftCone L)).obj C := q ≫ (pre c).app C
  have hq' : IsColimitDiagram q' := (isColimitDiagram_functorSpaces_iff q').2 fun x ↦ by
    change IsColimitDiagram (q ≫ (pre c).app C ≫ evalAtVertex x C)
    rw [evalAtVertex_pre]
    exact hq x
  let t : simplicialLeftCone L ⟶ (ihom K).obj C :=
    transposeFamily (simplicialRightConeDiagram.app K ≫ q')
  have ht : IsLimitDiagram t := isLimitDiagram_functor_of_pointwise t fun k ↦ by
    dsimp only [t, q']
    rw [transposeFamily_apply, ← Category.assoc]
    change IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm (((pre c).app C).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    exact (congrArg (fun f : simplicialLeftCone L ⟶ C ↦ IsLimitDiagram f) (hpre _)).mpr (hc k)
  have h := (isLimitDiagram_iff_of_areHomotopic_spaces (areHomotopic_apex_transpose q' hq')).2
    (hK.isLimitDiagram_spaceColimitFunctor hL t ht)
  have hapex : colimitConeApex q' = ((pre c).app C).app (op ⦋0⦌) (colimitConeApex q) := by
    unfold colimitConeApex
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  rwa [hapex, hpre] at h

/-- A `κ`-filtered colimit of functors sends a square to a pullback square if each functor in the
diagram does. The colimit has to be computed pointwise. -/
theorem IsKappaFiltered.isPullbackSquare_comp_of_pointwise_colimitDiagram {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ) (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A)
    (q : simplicialRightCone K ⟶ (ihom A).obj spaces.{u})
    (hq : ∀ x : A _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex x spaces.{u}))
    (hs : ∀ k : K _⦋0⦌, IsPullbackSquare (s ≫ (functionSpaceVertexEquiv A spaces.{u}).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsPullbackSquare (s ≫ (functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex q)) :=
  hK.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (L := (horn 2 (2 : Fin 3) : SSet.{u + 1}))
    (hasCardinalLT_of_finite _ κ hK.2.1.aleph0_le) (horn22LeftConeIsoSquare.hom ≫ s) q
    (fun _ ↦ hq _) hs

end

end HigherToposTheory
