import HigherToposTheory.Chapter2.CartesianFiberSequences

/-!
Import checks for HTT Definition 2.4.1.11, Remark 2.4.1.12 and Proposition
2.4.4.2.
See `Examples/FiberSequenceEndpoints.lean` for witnesses.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace CartesianFiberSequencesImportTests

noncomputable section

/-! Definition 2.4.1.11 and Remark 2.4.1.12. -/

-- A locally `p`-Cartesian edge is a `p'`-Cartesian edge of `X ×_S Δ¹` for the projection
-- `p'`, with the fiber product taken along `p ∘ e` and the edge `(e, 𝟙 Δ¹)`.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyPCartesianEdge p e ↔
      IsPCartesianEdge (pullback.snd p (e ≫ p)) (pullback.lift e (𝟙 _) (by simp)) :=
  isLocallyPCartesianEdge_iff p e

/-! Proposition 2.1.2.5 for overcategories. -/

/-! The square of fibers for the target vertex is the square of HTT 2.4.4.3. -/

example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    restrictionFiberSquareTop (stdSimplex.δ (0 : Fin 2)) f x = cartesianEdgeFiberSquareTop f x ∧
      restrictionFiberSquareLeft p f x = cartesianEdgeFiberSquareLeft p f x ∧
      restrictionFiberSquareRight (stdSimplex.δ (0 : Fin 2)) p f x =
        cartesianEdgeFiberSquareRight p f x ∧
      restrictionFiberSquareBottom (stdSimplex.δ (0 : Fin 2)) p f x =
        cartesianEdgeFiberSquareBottom p f x ∧
      restrictionFiberPullbackComparison (stdSimplex.δ (0 : Fin 2)) p f x =
        cartesianEdgeFiberPullbackComparison p f x :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! The vertex `σ = s₀(ē)`: its join extension is the degeneracy `Δ⁰ ⋆ Δ¹ ⟶ Δ¹` followed by
`ē`, and the degeneracy restricts to `Δ⁰ ⋆ Δ⁰ ≅ Δ¹` on the target and to the constant map at
`0` on the source. -/

/-! The Cartesian case: both restriction maps out of `F` are trivial Kan fibrations, and
they are the restrictions to the target and to the source of `Δ¹`. -/

section CartesianCase

variable {C D : SSet.{u}} (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
  (hx : (e ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
  (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)

-- The vertex `ē` of `Hom^R_D(p(X), p(Y))` has the join extension `Δ⁰ ⋆ Δ⁰ ≅ Δ¹ ⟶ D` given
-- by `ē = p ∘ e`.
example :
    (rightMappingSpaceHomEquiv Δ[0] _ _ (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) :
      (Δ[0] : SSet.{u}) ⟶ _)).val = (simplicialJoinStdIso 0 0).hom ≫ e ≫ p :=
  rightMappingSpaceHomEquiv_const_edgeVertex _ _ _

end CartesianCase

/-! The locally Cartesian case and the three forms of Proposition 2.4.4.2. -/

section LocallyCartesianCase

variable {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
  (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
  (hx : (e ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
  (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)

-- The space `F` is that of the base change `C ×_D Δ¹ ⟶ Δ¹` of `p` along `ē`.
example : locallyCartesianFiberSequenceTotal p e hx =
    cartesianFiberSequenceTotal (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e)
      (locallyCartesian_source_hx p e hx) :=
  rfl

example (he : IsLocallyPCartesianEdge p e) :
    trivialKanFibrations (locallyCartesianFiberSequenceFst p e hx hy) ∧
      trivialKanFibrations (locallyCartesianFiberSequenceSnd p e hx) :=
  ⟨trivialKanFibrations_locallyCartesianFiberSequenceFst p e hx hy he,
    trivialKanFibrations_locallyCartesianFiberSequenceSnd p e hx⟩

example (he : IsLocallyPCartesianEdge p e) :
    ∃ (F : SSet.{u}) (_ : F.KanComplex)
      (a : F ⟶ pullback (rightMappingSpaceMap p x y)
        (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _))
      (b : F ⟶ cartesianFiberSequenceFiber p e hx),
      trivialKanFibrations a ∧ trivialKanFibrations b :=
  exists_trivialKanFibrations_of_isLocallyPCartesianEdge p e hx hy he

end LocallyCartesianCase

end

end CartesianFiberSequencesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.IsCartesianEdge.isLocallyCartesianEdge,
  ``HigherToposTheory.isLocallyCartesianEdge_iff_of_isPullback,
  ``HigherToposTheory.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne,
  ``HigherToposTheory.simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex,
  ``HigherToposTheory.trivialKanFibrations_cartesianFiberSequenceFst,
  ``HigherToposTheory.trivialKanFibrations_cartesianFiberSequenceSnd,
  ``HigherToposTheory.cartesianFiberSequenceFst_fst,
  ``HigherToposTheory.exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge,
  ``HigherToposTheory.exists_isHomotopyCartesian_of_isLocallyPCartesianEdge]
