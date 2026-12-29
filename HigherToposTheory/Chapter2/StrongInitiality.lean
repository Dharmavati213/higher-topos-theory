module

public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Strong initiality of a vertex

[HTT Remark 1.2.12.6, printed p. 45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63)
(April 9, 2017) dualizes Definition 1.2.12.3. The shared strongly initial predicate
`LeanFormalizations.Quasicategories.IsInitial` is strong finality in the simplicial opposite.
A vertex is strongly initial exactly when the projection from the Book undercategory of that
point is a trivial Kan fibration. The proof passes to the opposite and uses the shared lifting
criterion for left join extensions.

This module needs only the Book undercategory comparison, so the criterion can be used without
the rest of `HigherToposTheory.Chapter2.InitialFinalObjects`, which re-exports it.
-/

public section

open CategoryTheory Limits Opposite MorphismProperty
open LeanFormalizations.Quasicategories (IsFinal)

universe u

namespace HigherToposTheory

noncomputable section

open scoped Simplicial

open SSet
open LeanFormalizations.Quasicategories (oppositePointUndercategoryIso
  oppositePointUndercategoryIso_projection joinExtensionsProjection leftJoinExtensionsProjection
  rlp_monomorphisms_op_iff)

/-- **HTT Remark 1.2.12.6** for Definition 1.2.12.3. A vertex is strongly initial
exactly when it is strongly final in the simplicial opposite. -/
theorem isInitial_iff_isFinal_op {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔ IsFinal C.op (opObjEquiv.symm x) :=
  Iff.rfl

/-- **The dual of HTT Definition 1.2.12.3.** A vertex is strongly initial exactly when the
projection from the Book undercategory of that point is a trivial Kan fibration. -/
theorem isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection
    {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔
      trivialKanFibrations (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let p := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let e : Arrow.mk (opFunctor.map (joinExtensionsProjection p)) ≅
      Arrow.mk (leftJoinExtensionsProjection
        (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ C.op)) :=
    Arrow.isoMk (oppositePointUndercategoryIso x) (Iso.refl _) (by
      change _ = _ ≫ 𝟙 _
      rw [Category.comp_id]
      exact oppositePointUndercategoryIso_projection x)
  let e' : Arrow.mk (simplicialUndercategoryProjection p) ≅ Arrow.mk (joinExtensionsProjection p) :=
    Arrow.isoMk (simplicialUndercategoryIsoShared p) (Iso.refl C) (by
      change _ = _ ≫ 𝟙 _
      rw [Category.comp_id]
      exact simplicialUndercategoryIsoShared_projection p)
  rw [isInitial_iff_isFinal_op,
    LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection,
    ← (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e, rlp_monomorphisms_op_iff,
    ← (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e', SSet.rlp_monomorphisms]

end

end HigherToposTheory
