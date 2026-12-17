import HigherToposTheory.Chapter4.Cofinality

/-! Examples for HTT §4.1.1 and Definition 4.1.2.9. -/

open CategoryTheory Limits MonoidalClosed HigherToposTheory SSet
open scoped Simplicial
open LeanFormalizations

universe u

namespace CofinalityTests

-- Definition 4.1.1.1 tests the actual restriction of section spaces
-- against every Book right fibration in the same universe.
example {S T : SSet.{u}} (p : S ⟶ T) :
    HigherToposTheory.IsCofinal p ↔
      ∀ ⦃X : SSet.{u}⦄ (q : X ⟶ T), IsRightFibration q →
        Quasicategories.HasSimplicialHomotopyInverse
          (Quasicategories.sectionSpaceRestriction p q (𝟙 T)) :=
  Iff.rfl

example {S T : SSet.{u}} (p : S ⟶ T) :
    HigherToposTheory.IsCofinal p ↔ Quasicategories.IsRightCofinal p :=
  isCofinal_iff_isRightCofinal p

-- Remark 4.1.1.2. Map_T(S, X) is the fiber of X^S ⟶ T^S over the vertex g.
example {S T X : SSet.{u}} (q : X ⟶ T) (g : S ⟶ T) :
    Quasicategories.sectionSpace q g =
      pullback ((ihom S).map q) (Quasicategories.functionSpaceDiagramPoint g) :=
  rfl

example {S T X : SSet.{u}} (q : X ⟶ T) (hq : IsRightFibration q) :
    IsRightFibration ((ihom S).map q) :=
  isRightFibration_ihom_map S hq

example {S T X : SSet.{u}} (q : X ⟶ T) (hq : Quasicategories.rightFibrations q) :
    Quasicategories.rightFibrations ((ihom S).map q) :=
  rightFibrations_ihom_map S hq

example {S T X : SSet.{u}} (p : S ⟶ T) (q : X ⟶ T) (hq : IsRightFibration q) :
    (Quasicategories.sectionSpace q p).KanComplex ∧
      (Quasicategories.sectionSpace q (𝟙 T)).KanComplex :=
  ⟨kanComplex_sectionSpace_of_isRightFibration hq p,
    kanComplex_sectionSpace_of_isRightFibration hq (𝟙 T)⟩

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

-- The vertex 1 of Δ[1] is cofinal and the vertex 0 is not.
example : HigherToposTheory.IsCofinal (point.{u} 1) := by
  rw [show point.{u} 1 = stdSimplex.δ 0 from stdSimplex.δ_zero_eq_const.symm]
  exact isCofinal_terminalEndpoint

example : ¬ HigherToposTheory.IsCofinal (point.{u} 0) := by
  rw [show point.{u} 0 = stdSimplex.δ 1 from stdSimplex.δ_one_eq_const.symm]
  exact not_isCofinal_initialEndpoint

-- The collapse Δ[1] ⟶ Δ[0] is cofinal but not a monomorphism.
example (g : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : HigherToposTheory.IsCofinal g ∧ ¬ Mono g := by
  refine ⟨isCofinal_stdSimplexOne_toPoint g, fun _ ↦ ?_⟩
  have h : point.{u} 1 = point 0 := (cancel_mono g).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h' := congrArg SSet.yonedaEquiv h
  simp only [point, SSet.yonedaEquiv_const] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

-- Corollary 4.1.1.12 for the collapse: a right anodyne map followed by a
-- trivial Kan fibration.
example (g : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    ∃ (Y : SSet.{u}) (i : (Δ[1] : SSet.{u}) ⟶ Y) (r : Y ⟶ Δ[0]),
      IsRightAnodyne i ∧ trivialKanFibrations r ∧ i ≫ r = g :=
  (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations g).1
    (isCofinal_stdSimplexOne_toPoint g)

-- Warning 4.1.1.4.
example : ∃ (K K' K'' : SSet.{u}) (f : K ⟶ K') (g : K' ⟶ K''),
    HigherToposTheory.IsCofinal g ∧ HigherToposTheory.IsCofinal (f ≫ g) ∧
      ¬ HigherToposTheory.IsCofinal f :=
  exists_isCofinal_comp_not_isCofinal

-- Corollary 4.1.1.11 in both directions.
example {X S : SSet.{u}} (p : X ⟶ S) (h : HigherToposTheory.IsCofinal p)
    (hp : IsRightFibration p) (n : ℕ) : HasLiftingProperty (boundary n).ι p :=
  (trivialKanFibrations_iff p).1
    ((isCofinal_and_isRightFibration_iff_trivialKanFibrations p).1 ⟨h, hp⟩) n

example {X S : SSet.{u}} (p : X ⟶ S) (h : ∀ n : ℕ, HasLiftingProperty (boundary n).ι p) :
    HigherToposTheory.IsCofinal p ∧ IsRightFibration p :=
  (isCofinal_and_isRightFibration_iff_trivialKanFibrations p).2
    ((trivialKanFibrations_iff p).2 h)

-- Proposition 4.1.1.3(4) on the vertex 0 of Δ[1].
example : ¬ IsRightAnodyne (point.{u} 0) := by
  have : Mono (point.{u} 0) := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [← isCofinal_iff_isRightAnodyne_of_mono,
    show point.{u} 0 = stdSimplex.δ 1 from stdSimplex.δ_one_eq_const.symm]
  exact not_isCofinal_initialEndpoint

-- Definition 4.1.2.9: the induced map A ×_Y X ⟶ B ×_Y X has the given legs.
example {X Y : SSet.{u}} (p : X ⟶ Y) {A B : Over Y} (i : A ⟶ B) :
    ((Over.pullback p).map i).left ≫ pullback.fst B.hom p = pullback.fst A.hom p ≫ i.left ∧
      ((Over.pullback p).map i).left ≫ pullback.snd B.hom p = pullback.snd A.hom p := by
  simp

example {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsSmooth p ↔ Quasicategories.smoothMaps p :=
  isSmooth_iff_smoothMaps p

example (X : SSet.{u}) : IsSmooth (𝟙 X) :=
  (isSmooth_iff_smoothMaps _).2 (Quasicategories.smoothMaps_of_isIso _)

end CofinalityTests

open CategoryTheory HigherToposTheory SSet

namespace CofinalityImportTests

-- The vertex 1 of Δ[1] is cofinal and the vertex 0 is not.
example : HigherToposTheory.IsCofinal
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← stdSimplex.δ_zero_eq_const]
  exact isCofinal_terminalEndpoint

example : ¬ HigherToposTheory.IsCofinal
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← stdSimplex.δ_one_eq_const]
  exact not_isCofinal_initialEndpoint

-- A cofinal map which is not a monomorphism.
example : HigherToposTheory.IsCofinal (stdSimplex.isTerminalObj₀.{u}.from Δ[1]) ∧
    ¬ Mono (stdSimplex.isTerminalObj₀.{u}.from Δ[1]) := by
  refine ⟨isCofinal_stdSimplexOne_toPoint _, fun _ ↦ ?_⟩
  have h : stdSimplex.δ (0 : Fin 2) = stdSimplex.δ 1 :=
    (cancel_mono (stdSimplex.isTerminalObj₀.{u}.from Δ[1])).1
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact not_isCofinal_initialEndpoint (h ▸ isCofinal_terminalEndpoint)

end CofinalityImportTests
