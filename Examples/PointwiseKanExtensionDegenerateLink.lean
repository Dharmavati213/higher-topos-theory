module

import HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (prefixPointJoinStdIso prefixPointJoinStdIso_base prefixPointJoinStdIso_point)

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev P := (Δ[0] : SSet.{1})
private abbrev I := (Δ[1] : SSet.{1})
private abbrev i : P ⟶ I := firstVertex 1
private abbrev τ : P ⟶ I := SSet.stdSimplex.δ 0
private abbrev σ : I ⟶ I := SSet.stdSimplex.σ 0 ≫ τ

private abbrev edgeFactor : DegeneracyFactorization σ :=
  ⟨0, Nat.zero_lt_one, SimplexCategory.σ 0, inferInstance, τ, rfl⟩

private def intervalProbe : P ⟶ relativeLink i τ := by
  let z := (simplicialOvercategoryHomEquiv τ P).symm
    ⟨(prefixPointJoinStdIso.{1} 0).hom, prefixPointJoinStdIso_base 0⟩
  have hz : z ≫ simplicialOvercategoryProjection τ = i := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact prefixPointJoinStdIso_point 0
  exact pullback.lift z (𝟙 P) (by simpa only [Category.id_comp] using hz)

private theorem intervalProbe_eval :
    simplicialJoinBifunctor.map (intervalProbe ×ₘ 𝟙 P) ≫ linkEvaluation i τ =
      (prefixPointJoinStdIso.{1} 0).hom := by
  rw [linkEvaluation_on_probe]
  unfold intervalProbe
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

-- The σ factor is a degenerate edge, but the shorter join evaluation is
-- the actual interval isomorphism, with distinct values on the two factors.
example :
    SSet.yonedaEquiv σ ∈ I.degenerate 1 ∧
      IsIso (simplicialJoinBifunctor.map (intervalProbe ×ₘ 𝟙 P) ≫ linkEvaluation i τ) ∧
      simplicialJoinInl P P ≫ (prefixPointJoinStdIso.{1} 0).hom ≠
        simplicialJoinInr P P ≫ (prefixPointJoinStdIso.{1} 0).hom := by
  refine ⟨DegeneracyFactorization.nonempty_iff.1 ⟨edgeFactor⟩, ?_, ?_⟩
  · rw [intervalProbe_eval]
    exact (prefixPointJoinStdIso.{1} 0).isIso_hom
  · change LeanFormalizations.Quasicategories.simplicialJoinInl P P ≫
      (prefixPointJoinStdIso.{1} 0).hom ≠ LeanFormalizations.Quasicategories.simplicialJoinInr P P ≫
        (prefixPointJoinStdIso.{1} 0).hom
    rw [prefixPointJoinStdIso_point, prefixPointJoinStdIso_base]
    intro h
    have h' := congrArg (fun k : P ⟶ I ↦
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) h
    exact (by decide : (0 : Fin 2) ≠ 1) h'

-- The point in the original link really comes from the proper quotient,
-- and its join evaluation is the degeneracy of the shorter interval map.
example : ∃ x : (relativeLink i σ) _⦋0⦌,
    x ∈ (degenerateLink i σ).obj (op ⦋0⦌) ∧
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 I) ≫ linkEvaluation i σ =
      simplicialJoinBifunctor.map (𝟙 P ×ₘ SSet.stdSimplex.σ 0) ≫ (prefixPointJoinStdIso.{1} 0).hom := by
  let x := SSet.yonedaEquiv (intervalProbe ≫ degenerationLinkMap i edgeFactor)
  have h : simplicialJoinBifunctor.map ((intervalProbe ≫ degenerationLinkMap i edgeFactor)
      ×ₘ 𝟙 I) ≫ linkEvaluation i σ =
      simplicialJoinBifunctor.map (𝟙 P ×ₘ SSet.stdSimplex.σ 0) ≫ (prefixPointJoinStdIso.{1} 0).hom :=
    (degenerationLinkMap_eval i edgeFactor intervalProbe).trans
      (congrArg (simplicialJoinBifunctor.map (𝟙 P ×ₘ SSet.stdSimplex.σ 0) ≫ ·)
        intervalProbe_eval)
  have hx : simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 I) ≫
      linkEvaluation i σ =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ SSet.stdSimplex.σ 0) ≫ (prefixPointJoinStdIso.{1} 0).hom := by
    dsimp only [x]
    rw [Equiv.symm_apply_apply]
    exact h
  exact ⟨x, (mem_degenerateLink_iff_join_factor i x).2
    ⟨edgeFactor, (prefixPointJoinStdIso.{1} 0).hom, hx.symm⟩, hx⟩

example : SSet.categoricalEquivalences (degenerateLink i σ).ι :=
  categoricalEquivalences_degenerateLink_ι i
    (DegeneracyFactorization.nonempty_iff.1 ⟨edgeFactor⟩)

private abbrev triangleQuotient : ⦋2⦌ ⟶ ⦋0⦌ :=
  SimplexCategory.σ 0 ≫ SimplexCategory.σ 0

private abbrev triangle : (Δ[2] : SSet.{1}) ⟶ I :=
  SSet.stdSimplex.map triangleQuotient ≫ τ

private abbrev vertexFactor : DegeneracyFactorization triangle :=
  ⟨0, by decide, triangleQuotient, inferInstance, τ, rfl⟩

private def triangleEdgeFactor (j : Fin 2) : DegeneracyFactorization triangle :=
  ⟨1, by decide, SimplexCategory.σ j, inferInstance, σ, by
    change SSet.stdSimplex.map (SimplexCategory.σ j) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ τ = _
    rw [← Category.assoc, ← SSet.stdSimplex.map_comp]
    exact congrArg (fun q : ⦋2⦌ ⟶ ⦋0⦌ ↦ SSet.stdSimplex.map q ≫ τ)
      (Subsingleton.elim _ _)⟩

private def triangleEdgeToVertex (j : Fin 2) : triangleEdgeFactor j ⟶ vertexFactor :=
  InducedCategory.homMk (Under.homMk (SimplexCategory.σ (0 : Fin 1)) (by
    change SimplexCategory.σ j ≫ SimplexCategory.σ (0 : Fin 1) = triangleQuotient
    exact Subsingleton.elim _ _))

-- The same interval probe occurs in the ranges of two distinct elementary
-- quotients of the triangle. Their overlap contains its vertex quotient.
example :
    triangleEdgeFactor 0 ≠ triangleEdgeFactor 1 ∧
    ∃ x : (relativeLink i triangle) _⦋0⦌,
      x ∈ (SSet.Subcomplex.range (degenerationLinkMap i (triangleEdgeFactor 0))).obj (op ⦋0⦌) ∧
      x ∈ (SSet.Subcomplex.range (degenerationLinkMap i (triangleEdgeFactor 1))).obj (op ⦋0⦌) ∧
      x ∈ (SSet.Subcomplex.range (degenerationLinkMap i vertexFactor)).obj (op ⦋0⦌) := by
  let y := SSet.yonedaEquiv intervalProbe
  let x := (degenerationLinkMap i vertexFactor).app (op ⦋0⦌) y
  have hx : x ∈ (SSet.Subcomplex.range (degenerationLinkMap i vertexFactor)).obj (op ⦋0⦌) :=
    ⟨y, rfl⟩
  refine ⟨?_, x, degenerationLinkRange_le_of_hom i (triangleEdgeToVertex 0) _ hx,
    degenerationLinkRange_le_of_hom i (triangleEdgeToVertex 1) _ hx, hx⟩
  intro h
  have hw := congrArg (fun a : DegeneracyFactorization triangle ↦
    (a.quotient.toOrderHom (1 : Fin 3)).val) h
  exact (by decide : (0 : ℕ) ≠ 1) hw

example : IsColimit (degenerateLinkCocone i triangle) :=
  degenerateLinkCocone_isColimit i triangle

example : SSet.categoricalEquivalences (degenerateLink i triangle).ι :=
  categoricalEquivalences_degenerateLink_ι i
    (DegeneracyFactorization.nonempty_iff.1 ⟨vertexFactor⟩)

example : SSet.categoricalEquivalences (degenerateLinkJoinedBoundary i triangle).ι :=
  categoricalEquivalences_degenerateLinkJoinedBoundary_ι i
    (DegeneracyFactorization.nonempty_iff.1 ⟨vertexFactor⟩)

end

end HigherToposTheory.PointwiseKanExtension.Examples
