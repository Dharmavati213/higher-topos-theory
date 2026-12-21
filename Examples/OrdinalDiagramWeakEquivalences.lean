module

import HigherToposTheory.Chapter1.OrdinalDiagramWeakEquivalences
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Tactic.FinCases

/-! The first horn inclusion gives a noninvertible comparison of two ordinal
diagrams. The model category and its opposite exercise the original colimit
and inverse limit maps, respectively. -/

open CategoryTheory Limits ComposableArrows HomotopicalAlgebra HigherToposTheory
open HigherToposTheory.OrdinalDiagram Opposite SSet
open scoped Simplicial

namespace HigherToposTheoryExamples.OrdinalDiagrams

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev inclusion := (horn.{0} 1 (0 : Fin 2)).ι
private abbrev hornDiagram : Fin 2 ⥤ SSet.{0} := mk₁ (𝟙 (Λ[1, 0] : SSet.{0}))
private abbrev simplexDiagram : Fin 2 ⥤ SSet.{0} := mk₁ inclusion

private def comparison : hornDiagram ⟶ simplexDiagram :=
  homMk₁ (𝟙 _) inclusion (by rfl)

private theorem inclusion_not_iso : ¬ IsIso inclusion := by
  intro h
  let σ : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let τ := (inv inclusion).app (op ⦋1⦌) σ
  have hτ := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[1] ↦ f.app (op ⦋1⦌) σ)
    (IsIso.inv_hom_id inclusion)
  change τ.val = σ at hτ
  have hσ : σ ∈ (horn 1 (0 : Fin 2)).obj (op ⦋1⦌) := hτ ▸ τ.property
  exact objEquiv_symm_notMem_horn_of_isIso 0 (𝟙 ⦋1⦌) hσ

private theorem cofibrantLatching {X Y : SSet.{0}} (f : X ⟶ Y) [Mono f]
    (a : Fin 2) : Cofibration (CellTree.latchingMap (mk₁ f) a) := by
  rw [cofibration_iff, modelCategoryQuillen.cofibrations_eq]
  change Mono _
  fin_cases a
  · let D := CellTree.restrict (mk₁ f) (Set.Iio (0 : Fin 2))
    let : IsEmpty (Set.Iio (0 : Fin 2)) :=
      ⟨fun b ↦ (not_lt_of_ge (Fin.zero_le b.val)) b.property⟩
    let c (Z : SSet.{0}) : Cocone D :=
      Cocone.mk Z
        { app := fun b ↦ isEmptyElim b
          naturality := fun b ↦ isEmptyElim b }
    let initial : IsInitial (colimit D) := IsInitial.ofUniqueHom
      (fun Z ↦ colimit.desc D (c Z))
      (fun _ _ ↦ colimit.hom_ext fun b ↦ isEmptyElim b)
    let e := initial.uniqueUpToIso (Subcomplex.isInitialBot (X := X))
    change Mono (CellTree.latchingMap (mk₁ f) 0)
    rw [initial.hom_ext (CellTree.latchingMap (mk₁ f) 0) (e.hom ≫ (⊥ : X.Subcomplex).ι)]
    infer_instance
  · let D := CellTree.restrict (mk₁ f) (Set.Iio (1 : Fin 2))
    let b : Set.Iio (1 : Fin 2) := ⟨0, by decide⟩
    let term : IsTerminal b := IsTerminal.ofUniqueHom
      (fun c ↦ homOfLE (show c ≤ b from by
        change c.val ≤ (0 : Fin 2)
        have hc : c.val.val < 1 := c.property
        change c.val.val ≤ 0
        omega))
      (fun _ _ ↦ Subsingleton.elim _ _)
    let : IsIso (colimit.ι D b) := (colimit.isColimit D).isIso_ι_app_of_isTerminal b term
    have h : colimit.ι D b ≫ CellTree.latchingMap (mk₁ f) 1 = f :=
      CellTree.ι_latchingMap (mk₁ f) 1 b
    change Mono (CellTree.latchingMap (mk₁ f) 1)
    rw [← mono_comp_iff_of_isIso (colimit.ι D b), h]
    infer_instance

private theorem comparison_weak (a : Fin 2) : WeakEquivalence (comparison.app a) := by
  fin_cases a
  · change WeakEquivalence (𝟙 (Λ[1, 0] : SSet.{0}))
    infer_instance
  · change WeakEquivalence inclusion
    exact (weakEquivalence_iff _).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyneExtensions.horn_ι 0)).2

private theorem fibrantMatchingOp {X Y : SSet.{0}} (f : X ⟶ Y) [Mono f] (a : Fin 2) :
    Fibration (matchingMap (mk₁ f).op a) := by
  let D := CellTree.restrict (mk₁ f) (Set.Iio a)
  let e := limitOpIsoOpColimit D
  have eq : matchingMap (mk₁ f).op a = (CellTree.latchingMap (mk₁ f) a).op ≫ e.inv := by
    apply limit.hom_ext
    intro b
    rw [matchingMap_π]
    change _ = (CellTree.latchingMap (mk₁ f) a).op ≫ e.inv ≫ limit.π D.op b
    rw [limitOpIsoOpColimit_inv_comp_π, ← op_comp, CellTree.ι_latchingMap]
    rfl
  rw [eq]
  let : Fibration (CellTree.latchingMap (mk₁ f) a).op :=
    (fibration_op_iff _).2 (cofibrantLatching f a)
  infer_instance

example :
    WeakEquivalence (colimMap comparison) ∧ WeakEquivalence (limMap (NatTrans.op comparison)) ∧
      ¬ IsIso (comparison.app 1) := by
  refine ⟨weakEquivalence_colimitMap comparison
    (cofibrantLatching (𝟙 (Λ[1, 0] : SSet.{0}))) (cofibrantLatching inclusion)
    comparison_weak, weakEquivalence_limitMap (NatTrans.op comparison)
    (fibrantMatchingOp inclusion) (fibrantMatchingOp (𝟙 (Λ[1, 0] : SSet.{0})))
    (fun a ↦ (weakEquivalences_op_iff _).2 (comparison_weak a.unop)), ?_⟩
  exact inclusion_not_iso

example :
    colimit.ι hornDiagram (1 : Fin 2) ≫ colimMap comparison =
      inclusion ≫ colimit.ι simplexDiagram (1 : Fin 2) :=
  ι_colimMap comparison 1

example :
    limMap (NatTrans.op comparison) ≫ limit.π hornDiagram.op (op (1 : Fin 2)) =
      limit.π simplexDiagram.op (op (1 : Fin 2)) ≫ inclusion.op :=
  limMap_π (NatTrans.op comparison) (op (1 : Fin 2))

end HigherToposTheoryExamples.OrdinalDiagrams
