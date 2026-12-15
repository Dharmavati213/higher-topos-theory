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

-- An edge goes to the shared transport class.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y) :
    (leftFibrationTransport q hq).map (homMk e) =
      transportOnEdge q ((isLeftFibration_iff_leftFibrations q).1 hq) e :=
  leftFibrationTransport_map_homMk q hq e

-- The lifting problem defining `f_!` has a solution.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y) :
    ∃ (P : pullback q (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
      (b : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y)),
      P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ι₀ ≫ P = pullback.fst q (yonedaEquiv.symm x) ∧
      b ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P :=
  exists_leftFibrationTransport_lift q hq e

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

-- The characterization of `f_!` from the source proof, for any simplicial set `K`.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y)
    {K : SSet.{u}} (t : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y))
    (ht : classOf t = (leftFibrationTransport q hq).map (homMk e))
    (a : K ⟶ pullback q (yonedaEquiv.symm x)) (b : K ⟶ pullback q (yonedaEquiv.symm y)) :
    Nonempty (SSet.Homotopy (a ≫ t) b) ↔
      ∃ (P : K ⊗ Δ[1] ⟶ X) (a' : K ⟶ pullback q (yonedaEquiv.symm x))
        (b' : K ⟶ pullback q (yonedaEquiv.symm y)),
        P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
        a' ≫ pullback.fst q _ = ι₀ ≫ P ∧ b' ≫ pullback.fst q _ = ι₁ ≫ P ∧
        Nonempty (SSet.Homotopy a' a) ∧ Nonempty (SSet.Homotopy b' b) :=
  homotopic_comp_transport_iff_exists_family q hq e t ht a b

-- Identities and 2-simplices.
example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) (x : S _⦋0⦌) :
    (leftFibrationTransport q hq).map (homMk (Edge.id x)) = 𝟙 _ :=
  leftFibrationTransport_map_homMk_id q hq x

example {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) {x₀ x₁ x₂ : S _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂} (t : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (leftFibrationTransport q hq).map (homMk e₀₁) ≫ (leftFibrationTransport q hq).map (homMk e₁₂) =
      (leftFibrationTransport q hq).map (homMk e₀₂) :=
  leftFibrationTransport_map_homMk_comp q hq t

/-! ### Proposition 2.1.3.1 -/

example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsLeftFibration p) :
    Fibration p ↔ ∀ {x y : S _⦋0⦌} (e : Edge x y),
      IsIso ((leftFibrationTransport p hp).map (homMk e)) :=
  fibration_iff_isIso_leftFibrationTransport_map_homMk p hp

example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsLeftFibration p) :
    Fibration p ↔ ∀ {a b : S.HomotopyCategory} (f : a ⟶ b),
      IsIso ((leftFibrationTransport p hp).map f) :=
  fibration_iff_isIso_leftFibrationTransport_map p hp

example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsLeftFibration p) :
    Fibration p ↔ ∀ {x y : S _⦋0⦌} (e : Edge x y)
      (P : pullback p (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
      (_ : P ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge)
      (_ : ι₀ ≫ P = pullback.fst p (yonedaEquiv.symm x))
      (b : pullback p (yonedaEquiv.symm x) ⟶ pullback p (yonedaEquiv.symm y))
      (_ : b ≫ pullback.fst p (yonedaEquiv.symm y) = ι₁ ≫ P),
      HasSimplicialHomotopyInverse b :=
  fibration_iff_hasSimplicialHomotopyInverse_transport p hp

/-! ### Lemma 2.1.3.2 -/

example {X S : SSet.{u}} [X.KanComplex] [S.KanComplex] (p : X ⟶ S) (hp : IsLeftFibration p)
    (h : IsIso (toKanHomotopyCategory.map p)) :
    Function.Surjective (p.app (op ⦋0⦌)) :=
  surjective_of_isLeftFibration_of_isIso_toKanHomotopyCategory_map p hp h

example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsLeftFibration p)
    (h : HasSimplicialHomotopyInverse p) :
    Function.Surjective (p.app (op ⦋0⦌)) :=
  surjective_of_isLeftFibration_of_hasSimplicialHomotopyInverse p hp h

/-! ### Remark 2.1.3.5 -/

-- Lemma 2.1.3.3 recovered from Proposition 2.1.3.1.
example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) (hp : IsLeftFibration p) : Fibration p :=
  have : IsGroupoid S.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  fibration_of_isLeftFibration_of_isGroupoid p hp

end

end LeftFibrationTransportImportTests
