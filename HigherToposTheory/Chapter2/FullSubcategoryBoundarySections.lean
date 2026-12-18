module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.SimplicialFactorizations

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InfinityColimits

/-!
# Boundary lifts and sections through a full subcategory

The full subcategory on a collection of vertices is a simplicial
subcomplex. Its positive-dimensional boundary fillers can be constructed
in the ambient simplicial set, since the boundary contains all vertices
of the simplex. Together with the degree-zero lifts this gives sections
through the selected vertices. This is the assembly step used in the
proof of HTT Proposition 3.1.3.5, printed pp. 156–157.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- A map surjective on vertices lifts against the empty boundary of the point. -/
theorem hasLiftingProperty_boundary_zero_of_surjective_vertices {E S : SSet.{u}}
    (p : E ⟶ S) (h : Function.Surjective (p.app (op ⦋0⦌))) :
    HasLiftingProperty (boundary 0).ι p := by
  constructor
  intro f g sq
  obtain ⟨x, hx⟩ := h (SSet.yonedaEquiv g)
  have hEmpty : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact Subcomplex.isInitialBot
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm x, hEmpty.hom_ext _ _, ?_⟩
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx

/-- A positive-dimensional ambient lift of a boundary in the full subcategory
factors through the subcategory, preserving both triangles and the chosen lift. -/
theorem exists_fullSubcategoryBoundaryLift_of_ambient {E S : SSet.{u}}
    (p : E ⟶ S) (P : ObjectProperty E.HomotopyCategory)
    {n : ℕ} (f : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcategory E P : SSet.{u}))
    {g : (Δ[n + 1] : SSet.{u}) ⟶ S} (l : (Δ[n + 1] : SSet.{u}) ⟶ E)
    (h₁ : (boundary (n + 1)).ι ≫ l = f ≫ (fullSubcategory E P).ι)
    (h₂ : l ≫ p = g) :
    ∃ l' : (Δ[n + 1] : SSet.{u}) ⟶ (fullSubcategory E P : SSet.{u}),
      (boundary (n + 1)).ι ≫ l' = f ∧ l' ≫ (fullSubcategory E P).ι ≫ p = g ∧
        l' ≫ (fullSubcategory E P).ι = l := by
  let F := fullSubcategory E P
  have hr : SSet.Subcomplex.range l ≤ F := by
    apply range_le_fullSubcategory_of_boundary
    intro t
    have ht : l.app (op ⦋0⦌) t.val = (f.app (op ⦋0⦌) t).val :=
      ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) t
    rw [ht]
    exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) t).property
  let l' := SSet.Subcomplex.lift l hr
  have hproj : l' ≫ F.ι = l := SSet.Subcomplex.lift_ι l hr
  exact ⟨l', (cancel_mono F.ι).1 (by rw [Category.assoc, hproj, h₁]),
    by rw [← Category.assoc, hproj, h₂], hproj⟩

/-- Vertex lifts in the full subcategory and ambient fillers for its
positive-dimensional boundary squares give a trivial Kan fibration on the
selected subcomplex over the base. -/
theorem trivialKanFibrations_fullSubcategoryProjection {E S : SSet.{u}}
    (p : E ⟶ S) (P : ObjectProperty E.HomotopyCategory)
    (h₀ : Function.Surjective (((fullSubcategory E P).ι ≫ p).app (op ⦋0⦌)))
    (hPos : ∀ (n : ℕ) {f : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcategory E P : SSet.{u})}
      {g : (Δ[n + 1] : SSet.{u}) ⟶ S},
      ∀ sq : CommSq (f ≫ (fullSubcategory E P).ι) (boundary (n + 1)).ι p g, sq.HasLift) :
    trivialKanFibrations ((fullSubcategory E P).ι ≫ p) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  cases n with
  | zero => exact hasLiftingProperty_boundary_zero_of_surjective_vertices _ h₀
  | succ n =>
    constructor
    intro f g sq
    let ambient : CommSq (f ≫ (fullSubcategory E P).ι) (boundary (n + 1)).ι p g :=
      ⟨(Category.assoc _ _ _).trans sq.w⟩
    obtain ⟨l⟩ := (hPos n ambient).exists_lift
    obtain ⟨fill, hBoundary, hBase, _⟩ :=
      exists_fullSubcategoryBoundaryLift_of_ambient p P f l.l l.fac_left l.fac_right
    exact CommSq.HasLift.mk' ⟨fill, hBoundary, hBase⟩

/-- A section of the restricted projection gives a section of the original
map whose vertices satisfy the chosen predicate. -/
theorem exists_section_fullSubcategory_of_trivialKanFibrations {E S : SSet.{u}}
    (p : E ⟶ S) (P : ObjectProperty E.HomotopyCategory)
    (h : trivialKanFibrations ((fullSubcategory E P).ι ≫ p)) :
    ∃ s : S ⟶ E, s ≫ p = 𝟙 S ∧
      ∀ x : S _⦋0⦌, P (SSet.HomotopyCategory.mk (s.app (op ⦋0⦌) x)) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations h
  refine ⟨s ≫ (fullSubcategory E P).ι, (Category.assoc _ _ _).trans hs, fun x ↦ ?_⟩
  exact (mem_fullSubcategory_obj_zero P _).1 (s.app (op ⦋0⦌) x).property

end HigherToposTheory
