module

import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Pointwise choices of covers and ordinary isomorphisms

Even over a pointwise fibrant simplicial diagram, independently chosen
pointwise trivial fibrations can fail the naturality equation at an
isomorphism. The identity cover at its source has singleton vertex fibers.
The cover at its target is the product projection with a contractible
codiscrete label nerve, which has two vertices in each fiber.
-/

open CategoryTheory Limits HomotopicalAlgebra
open HigherToposTheory.WalkingArrowProduct
open scoped Simplicial

namespace HigherToposTheory.Examples.StrictificationCoverChoiceObstruction

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev Labels := labelNerve Bool

private theorem labelsToTerminal_trivial : trivialFibrations SSet.{0} (terminal.from Labels) := by
  let q : Labels ⟶ labelNerve PUnit := labelMap (fun _ ↦ PUnit.unit)
  have hq : trivialFibrations SSet.{0} q := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact labelMap_rlp_monomorphisms (fun y ↦ ⟨false, Subsingleton.elim _ y⟩)
  let t : IsTerminal (labelNerve PUnit) :=
    IsTerminal.ofUniqueHom (fun _ ↦ labelLift (fun _ ↦ PUnit.unit))
      (fun _ _ ↦ label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _))
  let e := t.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from Labels = q ≫ e.hom from terminalIsTerminal.hom_ext _ _]
  exact (trivialFibrations SSet.{0}).comp_mem _ _ hq ((trivialFibrations SSet.{0}).of_isIso _)

private theorem projection_trivial (Y : SSet.{0}) :
    trivialFibrations SSet.{0} (prod.fst : Y ⨯ Labels ⟶ Y) :=
  (trivialFibrations SSet.{0}).of_isPullback
    (IsPullback.of_hasBinaryProduct' Y Labels).flip labelsToTerminal_trivial

private theorem projection_not_mono {Y : SSet.{0}} (v : Δ[0] ⟶ Y) :
    ¬ Mono (prod.fst : Y ⨯ Labels ⟶ Y) := by
  intro h
  let l (b : Bool) : Δ[0] ⟶ Labels := labelLift (fun _ ↦ b)
  have hp : prod.lift v (l false) ≫ prod.fst = prod.lift v (l true) ≫ prod.fst := by simp
  have he := congrArg (fun f : Δ[0] ⟶ Y ⨯ Labels ↦ f ≫ prod.snd)
    ((cancel_mono (prod.fst : Y ⨯ Labels ⟶ Y)).1 hp)
  simp only [prod.lift_snd] at he
  let id₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))
  exact Bool.false_ne_true (congrArg (fun f : Δ[0] ⟶ Labels ↦ f.app _ id₀ 0) he)

/-- Both chosen covers have bifibrant domains over fibrant values. The
forward arrow has a lift, and naturality at the inverse forces the reverse
lift to be the projection followed by the inverse. Their reverse-then-forward
composite cannot be the identity. -/
theorem chosenCovers_inverse_equation_fails {I : Type} [SmallCategory I] (Y : I ⥤ SSet.{0})
    {j k : I} (e : j ≅ k) (v : Δ[0] ⟶ Y.obj k)
    (hj : IsFibrant (Y.obj j)) (hk : IsFibrant (Y.obj k)) :
    trivialFibrations SSet.{0} (𝟙 (Y.obj j)) ∧
      trivialFibrations SSet.{0} (prod.fst : Y.obj k ⨯ Labels ⟶ Y.obj k) ∧
      (IsCofibrant (Y.obj j) ∧ IsFibrant (Y.obj j)) ∧
      (IsCofibrant (Y.obj k ⨯ Labels) ∧ IsFibrant (Y.obj k ⨯ Labels)) ∧
      (∃ g : Y.obj j ⟶ Y.obj k ⨯ Labels, g ≫ prod.fst = Y.map e.hom) ∧
      ∀ g : Y.obj j ⟶ Y.obj k ⨯ Labels, prod.fst ≫ Y.map e.inv ≫ g ≠ 𝟙 _ := by
  have hp := projection_trivial (Y.obj k)
  let := hk
  let := ((mem_trivialFibrations_iff _).1 hp).1
  refine ⟨(trivialFibrations SSet.{0}).of_isIso _, hp,
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, hj⟩,
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, isFibrant_of_fibration prod.fst⟩,
    ⟨prod.lift (Y.map e.hom) (labelLift (fun _ ↦ false)), prod.lift_fst _ _⟩, ?_⟩
  intro g hg
  let : IsSplitMono (prod.fst : Y.obj k ⨯ Labels ⟶ Y.obj k) := ⟨⟨⟨Y.map e.inv ≫ g, hg⟩⟩⟩
  exact projection_not_mono v inferInstance

private inductive IndiscretePair where
  | left | right

private instance : SmallCategory IndiscretePair where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def pairIso : IndiscretePair.left ≅ IndiscretePair.right where
  hom := PUnit.unit
  inv := PUnit.unit

private def flipLabels : Labels ≅ Labels where
  hom := labelMap Bool.not
  inv := labelMap Bool.not
  hom_inv_id := label_eq_on_vertices (fun _ ↦ Bool.not_not _)
  inv_hom_id := label_eq_on_vertices (fun _ ↦ Bool.not_not _)

private def coordinates (j : IndiscretePair) : Labels ≅ Labels :=
  match j with
  | IndiscretePair.left => Iso.refl _
  | IndiscretePair.right => flipLabels

private abbrev moving : IndiscretePair ⥤ SSet.{0} :=
  { obj := fun _ ↦ Labels
    map := fun {i j} _ ↦ (coordinates i).inv ≫ (coordinates j).hom
    map_id := fun i ↦ (coordinates i).inv_hom_id
    map_comp := by intros; simp [Category.assoc] }

/-- The chosen covers over a diagram with a moving arrow admit a forward
lift. The equation for composing the inverse arrow with the forward arrow
still fails for every choice of that lift. -/
theorem movingIso_has_incompatibleCovers :
    (moving.map pairIso.hom).app (Opposite.op ⦋0⦌) (fun _ ↦ false) 0 = true ∧
    (∃ g : Labels ⟶ Labels ⨯ Labels, g ≫ prod.fst = moving.map pairIso.hom) ∧
    ∀ g : Labels ⟶ Labels ⨯ Labels, prod.fst ≫ moving.map pairIso.inv ≫ g ≠ 𝟙 _ := by
  have hL : IsFibrant Labels := ((mem_trivialFibrations_iff _).1 labelsToTerminal_trivial).1
  refine ⟨?_, (chosenCovers_inverse_equation_fails moving pairIso
    (SSet.yonedaEquiv.symm (fun _ ↦ false)) hL hL).2.2.2.2⟩
  change ((𝟙 Labels ≫ flipLabels.hom).app _ (fun _ ↦ false)) 0 = true
  rw [Category.id_comp]
  rfl

end

end HigherToposTheory.Examples.StrictificationCoverChoiceObstruction
