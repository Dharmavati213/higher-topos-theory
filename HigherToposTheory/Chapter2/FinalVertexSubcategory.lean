module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.StrongFinality
public import LeanFormalizations.Quasicategories.FinalVertices

/-!
# The full subcategory of strongly final vertices

[HTT Proposition 1.2.12.9, p. 46](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=64)
(April 9, 2017) states that the full subcategory of an ∞-category spanned by its
final vertices is either empty or a contractible Kan complex.

Here a vertex is strongly final in the sense of Definition 1.2.12.3: the
projection from the Book overcategory of the point is a trivial Kan fibration.
The comparison `isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection`
identifies the Book full subcategory on these vertices with the shared
`finalVertices` subcomplex, and the shared dichotomy then transfers. The
boundary-filling argument needs no horn fillers, so the statements hold for
every simplicial set.

Proposition 1.2.12.9 refers to finality in the homotopy category
(Definition 1.2.12.1). In a quasicategory that notion agrees with strong
finality by Corollary 1.2.12.5 (`SimplicialMap.isHFinal_iff_isFinal`), which
needs Chapter 4 input. The printed form, for the full subcategory spanned by
the H-final vertices of a quasicategory, is therefore stated in
`HigherToposTheory.Chapter4.HFinalVertexSubcategory`
(`fullSubcategory_hFinal_eq_bot_or_contractibleKan` and
`fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan`).
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- An object of the homotopy category is strongly final (HTT Definition 1.2.12.3)
if the projection from the Book overcategory of its vertex is a trivial Kan fibration. -/
@[expose]
def stronglyFinal (C : SSet.{u}) : ObjectProperty C.HomotopyCategory := fun X ↦
  trivialKanFibrations (simplicialOvercategoryProjection
    (SSet.const (SSet.HomotopyCategory.objEquiv X) : (Δ[0] : SSet.{u}) ⟶ C))

/-- Strong finality agrees with the shared boundary-filling predicate. -/
theorem stronglyFinal_iff_isFinal {C : SSet.{u}} (X : C.HomotopyCategory) :
    stronglyFinal C X ↔
      LeanFormalizations.Quasicategories.IsFinal C (SSet.HomotopyCategory.objEquiv X) :=
  (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).symm

/-- The Book full subcategory spanned by the strongly final vertices is the shared
subcomplex of final vertices. -/
theorem fullSubcategory_stronglyFinal (C : SSet.{u}) :
    fullSubcategory C (stronglyFinal C) = LeanFormalizations.Quasicategories.finalVertices C := by
  ext d x
  exact forall_congr' fun _ ↦ stronglyFinal_iff_isFinal _

/-- The full subcategory of strongly final vertices is empty exactly when no object
of the homotopy category is strongly final. -/
theorem fullSubcategory_stronglyFinal_eq_bot_iff (C : SSet.{u}) :
    fullSubcategory C (stronglyFinal C) = ⊥ ↔ ¬ ∃ X : C.HomotopyCategory, stronglyFinal C X := by
  rw [fullSubcategory_stronglyFinal, LeanFormalizations.Quasicategories.finalVertices_eq_bot_iff]
  exact not_congr ⟨fun ⟨x, hx⟩ ↦ ⟨SSet.HomotopyCategory.mk x, (stronglyFinal_iff_isFinal _).2 hx⟩,
    fun ⟨X, hX⟩ ↦ ⟨_, (stronglyFinal_iff_isFinal X).1 hX⟩⟩

/-- If some object is strongly final, the full subcategory of strongly final vertices
is a Kan complex whose terminal map is a trivial Kan fibration. -/
theorem fullSubcategory_stronglyFinal_contractibleKan {C : SSet.{u}}
    (h : ∃ X : C.HomotopyCategory, stronglyFinal C X) :
    SSet.KanComplex (fullSubcategory C (stronglyFinal C) : SSet.{u}) ∧
      trivialKanFibrations (terminal.from (fullSubcategory C (stronglyFinal C) : SSet.{u})) := by
  obtain ⟨X, hX⟩ := h
  have hx : ∃ x : C _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal C x :=
    ⟨_, (stronglyFinal_iff_isFinal X).1 hX⟩
  have hfib := LeanFormalizations.Quasicategories.finalVertices_trivialFibration hx
  rw [SSet.rlp_monomorphisms] at hfib
  rw [fullSubcategory_stronglyFinal]
  exact ⟨LeanFormalizations.Quasicategories.finalVertices_kanComplex hx, hfib⟩

/-- HTT Proposition 1.2.12.9 for strongly final vertices. The full subcategory they
span is empty or a Kan complex whose terminal map is a trivial Kan fibration. -/
theorem fullSubcategory_stronglyFinal_eq_bot_or_contractibleKan (C : SSet.{u}) :
    fullSubcategory C (stronglyFinal C) = ⊥ ∨
      (SSet.KanComplex (fullSubcategory C (stronglyFinal C) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from (fullSubcategory C (stronglyFinal C) : SSet.{u}))) := by
  have h := LeanFormalizations.Quasicategories.finalVertices_eq_bot_or_contractibleKan C
  rw [SSet.rlp_monomorphisms, ← fullSubcategory_stronglyFinal] at h
  exact h

/-! ### The HTT §1.2.11 pullback

The conclusions transfer to the pullback object along `fullSubcategoryPullbackIso`.
For a quasicategory `quasicategoryFullSubcategoryPullbackIso` is the same isomorphism,
and the statements below do not depend on the choice. -/

/-- The pullback full subcategory of strongly final vertices has no vertices exactly
when no object of the homotopy category is strongly final. -/
theorem isEmpty_fullSubcategoryPullback_stronglyFinal_iff (C : SSet.{u}) :
    IsEmpty ((fullSubcategoryPullback C (stronglyFinal C)) _⦋0⦌) ↔
      ¬ ∃ X : C.HomotopyCategory, stronglyFinal C X := by
  let e := (fullSubcategoryPullbackIso C (stronglyFinal C)).app (Opposite.op ⦋0⦌)
  constructor
  · rintro hE ⟨X, hX⟩
    exact hE.false (e.hom ⟨SSet.HomotopyCategory.objEquiv X,
      (mem_fullSubcategory_obj_zero (stronglyFinal C) _).2 hX⟩)
  · intro h
    refine ⟨fun v ↦ h ⟨SSet.HomotopyCategory.mk (e.inv v).1, ?_⟩⟩
    exact (mem_fullSubcategory_obj_zero (stronglyFinal C) _).1 (e.inv v).2

open SSet.modelCategoryQuillen in
/-- If some object is strongly final, the pullback full subcategory of strongly final
vertices is a Kan complex whose terminal map is a trivial Kan fibration. -/
theorem fullSubcategoryPullback_stronglyFinal_contractibleKan {C : SSet.{u}}
    (h : ∃ X : C.HomotopyCategory, stronglyFinal C X) :
    SSet.KanComplex (fullSubcategoryPullback C (stronglyFinal C)) ∧
      trivialKanFibrations (terminal.from (fullSubcategoryPullback C (stronglyFinal C))) := by
  obtain ⟨hKan, hfib⟩ := fullSubcategory_stronglyFinal_contractibleKan h
  let e := fullSubcategoryPullbackIso C (stronglyFinal C)
  let a : Arrow.mk (terminal.from (fullSubcategoryPullback C (stronglyFinal C))) ≅
      Arrow.mk (terminal.from (fullSubcategory C (stronglyFinal C) : SSet.{u})) :=
    Arrow.isoMk e.symm (Iso.refl _) (terminal.hom_ext _ _)
  exact ⟨HomotopicalAlgebra.isFibrant_of_fibration e.inv,
    (trivialKanFibrations.arrow_mk_iso_iff a).2 hfib⟩

/-- HTT Proposition 1.2.12.9 for strongly final vertices, stated for the HTT §1.2.11
pullback. It has no vertices or is a Kan complex whose terminal map is a trivial Kan
fibration. -/
theorem fullSubcategoryPullback_stronglyFinal_isEmpty_or_contractibleKan (C : SSet.{u}) :
    IsEmpty ((fullSubcategoryPullback C (stronglyFinal C)) _⦋0⦌) ∨
      (SSet.KanComplex (fullSubcategoryPullback C (stronglyFinal C)) ∧
        trivialKanFibrations (terminal.from (fullSubcategoryPullback C (stronglyFinal C)))) := by
  by_cases h : ∃ X : C.HomotopyCategory, stronglyFinal C X
  · exact Or.inr (fullSubcategoryPullback_stronglyFinal_contractibleKan h)
  · exact Or.inl ((isEmpty_fullSubcategoryPullback_stronglyFinal_iff C).2 h)

end HigherToposTheory
