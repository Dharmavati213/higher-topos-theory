import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.LeftFibrationTransport

/-!
Narrow-import regressions for HTT Lemma 2.1.1.4, Proposition 2.1.3.1,
Lemma 2.1.3.2 and the second sentence of Remark 2.1.3.5. Run with
`lake env lean -DwarningAsError=true tests/LeftFibrationTransportImports.lean`
after building the Book.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet (Edge yonedaEquiv ι₀ ι₁)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeftFibrationTransportImportTests

noncomputable section

/-! ### Lemma 2.1.1.4 -/

-- The functor `hS ⥤ H`, with `H` modelled by Kan complexes and homotopy classes.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) :
    S.HomotopyCategory ⥤ KanHomotopyCategory.{u} :=
  leftFibrationTransport q hq

-- It is the shared transport functor.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) :
    leftFibrationTransport q hq =
      leftFibrationTransportFunctor q ((isLeftFibration_iff_leftFibrations q).1 hq) :=
  rfl

-- A vertex `s` goes to the strict fiber `X ×_S {s}`.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) (s : S _⦋0⦌) :
    ((leftFibrationTransport q hq).obj (.mk s)).obj = pullback q (yonedaEquiv.symm s) :=
  rfl

-- Every solution gives the same class: `f_!` is well defined in `H`.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y)
    (P : pullback q (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
    (hP : P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ P = pullback.fst q (yonedaEquiv.symm x))
    (P' : pullback q (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
    (hP' : P' ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (h₀' : ι₀ ≫ P' = pullback.fst q (yonedaEquiv.symm x))
    (b b' : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y))
    (hb : b ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P)
    (hb' : b' ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P') :
    Nonempty (SSet.Homotopy b b') :=
  (classOf_eq_iff_homotopy (X := (leftFibrationTransport q hq).obj (.mk x))
    (Y := (leftFibrationTransport q hq).obj (.mk y)) b b').1
    ((leftFibrationTransport_map_homMk_eq_classOf q hq e P hP h₀ b hb).symm.trans
      (leftFibrationTransport_map_homMk_eq_classOf q hq e P' hP' h₀' b' hb'))

/-! ### Proposition 2.1.3.1 -/

/-! ### Lemma 2.1.3.2 -/

/-! ### Remark 2.1.3.5 -/

-- Lemma 2.1.3.3 recovered from Proposition 2.1.3.1.
example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) (hp : IsLeftFibration p) : Fibration p :=
  have : IsGroupoid S.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  fibration_of_isLeftFibration_of_isGroupoid p hp

end

end LeftFibrationTransportImportTests

example : List Lean.Name := [
  ``HigherToposTheory.leftFibrationTransport_map_homMk,
  ``HigherToposTheory.exists_leftFibrationTransport_lift,
  ``HigherToposTheory.homotopic_comp_transport_iff_exists_family,
  ``HigherToposTheory.leftFibrationTransport_map_homMk_id,
  ``HigherToposTheory.leftFibrationTransport_map_homMk_comp,
  ``HigherToposTheory.fibration_iff_isIso_leftFibrationTransport_map_homMk,
  ``HigherToposTheory.fibration_iff_isIso_leftFibrationTransport_map,
  ``HigherToposTheory.fibration_iff_hasSimplicialHomotopyInverse_transport,
  ``HigherToposTheory.surjective_of_isLeftFibration_of_isIso_toKanHomotopyCategory_map,
  ``HigherToposTheory.surjective_of_isLeftFibration_of_hasSimplicialHomotopyInverse]
