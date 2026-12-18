import HigherToposTheory.Chapter2.HomotopyCartesianSquares

/-!
Narrow-import regressions for homotopy Cartesian squares of Kan complexes and HTT
Proposition 2.4.4.3 in square form. Run with
`lake env lean -DwarningAsError=true tests/HomotopyCartesianSquaresImports.lean`
after building the Book.
-/

open CategoryTheory HomotopicalAlgebra Limits HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HomotopyCartesianSquaresImportTests

noncomputable section

variable {P A B S : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-! The definition: some replacement of the right leg by a Kan fibration has a gap map
with a simplicial homotopy inverse. -/

-- A replacement is a factorization through a homotopy equivalence and a Kan fibration.
example (R : KanFibrationReplacement f) :
    R.i ≫ R.p = f ∧ Fibration R.p ∧ HasSimplicialHomotopyInverse R.i :=
  ⟨R.fac, R.fibration, R.hasSimplicialHomotopyInverse⟩

-- The gap map lands in the strict pullback of the replaced cospan.
example (R : KanFibrationReplacement f) (sq : CommSq fst snd f g) :
    R.gap sq ≫ pullback.fst R.p g = fst ≫ R.i ∧ R.gap sq ≫ pullback.snd R.p g = snd :=
  ⟨R.gap_fst sq, R.gap_snd sq⟩

/-! Independence of the replacement. -/

-- Any map of cospans by homotopy equivalences into a Kan cospan with a fibration leg.
example [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {A' B' S' : SSet.{u}} [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    (sq : CommSq fst snd f g) {f' : A' ⟶ S'} [Fibration f'] {g' : B' ⟶ S'}
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : a ≫ f' = f ≫ z) (hb : b ≫ g' = g ≫ z)
    (hA : HasSimplicialHomotopyInverse a) (hB : HasSimplicialHomotopyInverse b)
    (hS : HasSimplicialHomotopyInverse z) :
    IsHomotopyCartesian fst snd f g ↔
      HasSimplicialHomotopyInverse (pullback.lift (f := f') (g := g') (fst ≫ a) (snd ≫ b)
        (by simp only [Category.assoc, ha, hb]; rw [← Category.assoc, sq.w, Category.assoc])) :=
  isHomotopyCartesian_iff_of_kanCospan sq a b z ha hb hA hB hS

/-! The key lemma, strict pullbacks and symmetry. -/

/-! HTT Lemma 2.4.4.1 on strict fibers and Proposition 2.4.4.3 in square form. -/

example {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [SSet.InnerFibration p]
    (y x : (Δ[0] : SSet.{u}) ⟶ C) :
    Fibration (simplicialOvercategoryFiberChange y (𝟙 _) p (r := y ≫ p) (Category.id_comp _) x) :=
  fibration_simplicialOvercategoryFiberChange_of_vertex p y x _

-- The square commutes, and its strict pullback is the target of `φ_X`, compatibly with `φ_X`.
example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsIso (cartesianEdgeFiberPullbackComparison p f x) ∧
      cartesianEdgeFiberComparison p f x ≫ cartesianEdgeFiberPullbackComparison p f x =
        pullback.lift (cartesianEdgeFiberSquareTop f x) (cartesianEdgeFiberSquareLeft p f x)
          (cartesianEdgeFiberSquare_commSq p f x).w :=
  ⟨isIso_cartesianEdgeFiberPullbackComparison p f x,
    cartesianEdgeFiberComparison_comp_pullbackComparison p f x⟩

-- HTT's square of strict fibers: the corners are the strict fibers over `X` and `p(X)`.
example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (cartesianEdgeFiberSquareTop f x : simplicialOvercategoryFiber f x ⟶
      simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) x) =
        simplicialOvercategoryFiberRestrict (SSet.stdSimplex.δ (0 : Fin 2)) rfl x ∧
    (cartesianEdgeFiberSquareRight p f x : simplicialOvercategoryFiber
      (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) x ⟶
        simplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p)) =
        simplicialOvercategoryFiberChange _ (𝟙 _) p (by rw [Category.id_comp, Category.assoc]) x :=
  ⟨rfl, rfl⟩

end

end HomotopyCartesianSquaresImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isHomotopyCartesian_iff_exists,
  ``HigherToposTheory.KanFibrationReplacement.exists_anodyne,
  ``HigherToposTheory.KanFibrationReplacement.hasSimplicialHomotopyInverse_gap_iff,
  ``HigherToposTheory.isHomotopyCartesian_iff_forall,
  ``HigherToposTheory.isHomotopyCartesian_iff_of_fibration,
  ``HigherToposTheory.isHomotopyCartesian_of_isPullback,
  ``HigherToposTheory.isHomotopyCartesian_flip_iff,
  ``HigherToposTheory.isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare,
  ``HigherToposTheory.isHomotopyCartesian_cartesianEdgeFiberSquare_iff]
