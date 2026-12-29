module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks

/-!
# Homotopy pullbacks in the Joyal model category

We identify the single-leg categorical-fibration test used in HTT Lemmas
5.4.5.2 and 5.4.5.4 with the actual model-category test of
[HTT Remark A.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=834).
The cospan stays in one simplicial universe. The bridge only needs the base
and the second endpoint to be quasicategories.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet

namespace HigherToposTheory

universe u

attribute [local instance] joyalModelCategory

variable {P X B Y : SSet.{u}} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

/-- Fibrancy in the chosen Joyal model structure is the quasicategory condition. -/
theorem joyalModelCategory_isFibrant_iff (T : SSet.{u}) : IsFibrant T ↔ T.Quasicategory := by
  rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.{u}.2.2,
    quasicategory_iff_categoricalFibrations_terminal_from]

private theorem joyalFibration_iff {U V : SSet.{u}} (f : U ⟶ V) :
    Fibration f ↔ categoricalFibrations f := by
  rw [fibration_iff, joyalModelCategory_classes.{u}.2.2]

private theorem joyalWeakEquivalence_iff {U V : SSet.{u}} (f : U ⟶ V) :
    WeakEquivalence f ↔ categoricalEquivalences f := by
  rw [weakEquivalence_iff, joyalModelCategory_classes.{u}.2.1]

/-- The homotopy pullback condition on the given square in the chosen Joyal model. -/
abbrev IsJoyalHomotopyPullback (sq : CommSq a b p q) : Prop :=
  IsHomotopyPullback sq

/-- The unbundled predicate and the model-category predicate agree on the given
square. Resolve both cospan legs over the original fibrant base and apply both
tests to the same gap map. -/
theorem isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback
    [B.Quasicategory] [Y.Quasicategory] (sq : CommSq a b p q) :
    IsJoyalHomotopyCartesian a b p q ↔ IsJoyalHomotopyPullback sq := by
  let L := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) p
  let R := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) q
  have eL := ((mem_trivialCofibrations_iff L.i).1 L.hi).2
  have eR := ((mem_trivialCofibrations_iff R.i).1 R.hi).2
  let : IsFibrant Y := (joyalModelCategory_isFibrant_iff Y).2 inferInstance
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : R.Z.Quasicategory := (joyalModelCategory_isFibrant_iff _).1
    (isFibrant_of_fibration R.p)
  let T : FibrantCospanResolution p q :=
    { base := Y
      left := L.Z
      right := R.Z
      f := L.p
      g := R.p
      k := 𝟙 Y
      i := L.i
      j := R.i
      i_f := L.fac.trans (Category.comp_id p).symm
      j_g := R.fac.trans (Category.comp_id q).symm
      fibrant_base := inferInstance
      fibration_f := (fibration_iff _).2 L.hp
      fibration_g := inferInstance
      weakEquivalence_k := inferInstance
      weakEquivalence_i := eL
      weakEquivalence_j := eR }
  have hGap : T.comparison sq = joyalPullbackGap sq L.i R.i L.fac R.fac := by
    apply pullback.hom_ext
    · exact (T.comparison_fst sq).trans (joyalPullbackGap_fst sq L.i R.i L.fac R.fac).symm
    · exact (T.comparison_snd sq).trans (joyalPullbackGap_snd sq L.i R.i L.fac R.fac).symm
  change IsJoyalHomotopyCartesian a b p q ↔ IsHomotopyPullback sq
  rw [isHomotopyPullback_iff sq T, hGap, joyalWeakEquivalence_iff]
  exact isJoyalHomotopyCartesian_iff_of_fibrantCospan sq L.i R.i L.fac R.fac
    ((joyalFibration_iff _).1 T.fibration_f) ((joyalWeakEquivalence_iff _).1 eL)
    ((joyalWeakEquivalence_iff _).1 eR)

/-- The one-sided replacement used in the existing Chapter 5 arguments computes the
bundled condition. The gap retains both legs of the original square. -/
theorem isJoyalHomotopyPullback_iff_of_fibrantCospan
    [B.Quasicategory] [Y.Quasicategory] (sq : CommSq a b p q)
    {X' B' : SSet.{u}} [B'.Quasicategory] {p' : X' ⟶ Y} {q' : B' ⟶ Y}
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p) (hj : j ≫ q' = q)
    (hf : categoricalFibrations p') (he : categoricalEquivalences i)
    (he' : categoricalEquivalences j) :
    IsJoyalHomotopyPullback sq ↔ WeakEquivalence (joyalPullbackGap sq i j hi hj) :=
  (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).symm.trans
    ((isJoyalHomotopyCartesian_iff_of_fibrantCospan sq i j hi hj hf he he').trans
      (joyalWeakEquivalence_iff _).symm)

end HigherToposTheory
