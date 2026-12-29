module

import HigherToposTheory.Chapter1.CellTreeTransfiniteRetracts
import Mathlib.CategoryTheory.Presentable.Type

/-!
A noninvertible compact generating arrow in `Type` has the full transfinite
presentation. The terminal universal map descends the cocone obtained by
flipping the two elements of the original target.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory

namespace CellTreeTransfiniteRetractsExample

private noncomputable abbrev κ : Cardinal.{0} := Cardinal.aleph 1

local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private def f : (Empty : Type) ⟶ Bool := ↾Empty.elim

private def G : MorphismProperty (Type 0) := ofHoms (fun _ : PUnit.{1} ↦ f)

private instance : IsSmall.{0} G := by
  unfold G
  infer_instance

private abbrev S := weakSaturation.{0} G

private def swap : Under.mk f ⟶ Under.mk f :=
  Under.homMk (↾Bool.not) (by ext x; exact x.elim)

private theorem originalArrowNoninvertible : ¬ IsIso f := by
  intro h
  obtain ⟨x, _⟩ := (isIso_iff_bijective f).1 h |>.surjective false
  exact x.elim

private theorem compactGenerators : G ≤ compactArrows S κ :=
  (ofHoms_le_iff _ _).2 (fun _ ↦ show S f ∧ IsCardinalPresentable (Empty : Type) κ ∧ IsCardinalPresentable Bool κ from
    ⟨le_weakSaturation G f ⟨PUnit.unit⟩,
    (hasCardinalLT_of_finite _ κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable,
    (hasCardinalLT_of_finite _ κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable⟩)

example : ∃ p : CompactPushoutSequence S κ (Under.mk f),
    ¬ IsIso f ∧
      let c := Cocone.mk (Under.mk f) p.terminalLegs
      let d := (p.terminalIsColimit.desc (c.extend swap)).right
      d false = true ∧ d true = false := by
  have hf : S f := le_weakSaturation G f ⟨PUnit.unit⟩
  obtain ⟨p⟩ :=
    exists_compactPushoutSequence Cardinal.aleph0_lt_aleph_one G rfl compactGenerators hf
  refine ⟨p, originalArrowNoninvertible, ?_⟩
  let c := Cocone.mk (Under.mk f) p.terminalLegs
  have hd : p.terminalIsColimit.desc (c.extend swap) = swap :=
    p.terminalIsColimit.hom_ext (p.terminalIsColimit.fac (c.extend swap))
  change (p.terminalIsColimit.desc (c.extend swap)).right false = true ∧
    (p.terminalIsColimit.desc (c.extend swap)).right true = false
  rw [hd]
  exact ⟨rfl, rfl⟩

end CellTreeTransfiniteRetractsExample
