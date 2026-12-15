import HigherToposTheory.Chapter2.CartesianFiberSequences

/-!
Narrow-import regressions for HTT Definition 2.4.1.11, Remark 2.4.1.12 and Proposition
2.4.4.2. Run with `lake env lean -DwarningAsError=true tests/CartesianFiberSequencesImports.lean`
after building the Book.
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

example {X S : SSet.{u}} {p : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCartesianEdge p e) :
    IsLocallyCartesianEdge p e :=
  he.isLocallyCartesianEdge

example {X' X S' S : SSet.{u}} {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (h : IsPullback q p' p g) (e : (Δ[1] : SSet.{u}) ⟶ X') :
    IsLocallyCartesianEdge p' e ↔ IsLocallyCartesianEdge p (e ≫ q) :=
  isLocallyCartesianEdge_iff_of_isPullback h e

/-! Proposition 2.1.2.5 for overcategories. -/

example {A B X S : SSet.{u}} (k : A ⟶ B) (hk : IsLeftAnodyne k) (p : B ⟶ X) (q : X ⟶ S)
    [InnerFibration q] :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k p q) :=
  trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne k hk p q

example : IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  isLeftAnodyne_stdSimplex_δ_one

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

example {D : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ D) (z : (Δ[0] : SSet.{u}) ⟶ D)
    (hz : stdSimplex.δ (1 : Fin 2) ≫ g = z) :
    (simplicialOvercategoryFiberHomEquiv g z Δ[0] (edgeDegenerateVertex g z hz)).val =
      joinPointEdgeCollapse ≫ g :=
  simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex g z hz

example : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      joinPointEdgeCollapse = (simplicialJoinStdIso 0 0).hom ∧
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      joinPointEdgeCollapse = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) :=
  ⟨joinPointEdgeCollapse_target, joinPointEdgeCollapse_source⟩

/-! The Cartesian case: both restriction maps out of `F` are trivial Kan fibrations, and
they are the restrictions to the target and to the source of `Δ¹`. -/

section CartesianCase

variable {C D : SSet.{u}} (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
  (hx : (e ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
  (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)

example (he : IsCartesianEdge p e) :
    trivialKanFibrations (cartesianFiberSequenceFst p e hx hy :
      cartesianFiberSequenceTotal p e hx ⟶
        pullback (rightMappingSpaceMap p x y)
          (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _)) :=
  trivialKanFibrations_cartesianFiberSequenceFst p e hx hy he

example [InnerFibration p] :
    trivialKanFibrations (cartesianFiberSequenceSnd p e hx :
      cartesianFiberSequenceTotal p e hx ⟶
        rightMappingSpace (C := pullback p (SSet.const (p.app (op ⦋0⦌) x) :
          (Δ[0] : SSet.{u}) ⟶ D)) (strictFiberVertex p x rfl)
          (strictFiberVertex p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hx)) :=
  trivialKanFibrations_cartesianFiberSequenceSnd p e hx

example :
    cartesianFiberSequenceFst p e hx hy ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
        (cartesianFiberSequence_target_eq hy) (SSet.const x) :=
  cartesianFiberSequenceFst_fst p e hx hy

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

example (he : IsLocallyPCartesianEdge p e) :
    ∃ g : rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy) ⟶
      cartesianFiberSequenceFiber p e hx, HasSimplicialHomotopyInverse g :=
  exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge p e hx hy he

-- The printed fiber sequence: a homotopy Cartesian square with the point over `ē`.
example (he : IsLocallyPCartesianEdge p e) :
    ∃ ι : cartesianFiberSequenceFiber p e hx ⟶ rightMappingSpace x y,
      IsHomotopyCartesian ι (stdSimplex.isTerminalObj₀.from _) (rightMappingSpaceMap p x y)
        (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _) :=
  exists_isHomotopyCartesian_of_isLocallyPCartesianEdge p e hx hy he

end LocallyCartesianCase

end

end CartesianFiberSequencesImportTests
