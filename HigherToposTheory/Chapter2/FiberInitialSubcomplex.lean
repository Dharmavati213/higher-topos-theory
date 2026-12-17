module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter4.InitialObjectDuality
public import LeanFormalizations.Quasicategories.InitialObjects

import HigherToposTheory.Chapter2.CartesianBoundaryLifting
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.SimplicialFactorizations

/-!
# The full subcomplex of fiber-initial vertices

[HTT Proposition 2.4.4.9(1), April 9, 2017, printed p. 133](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=151)
uses the full simplicial subset spanned by the vertices initial in their
strict fibers. An initial vertex of each fiber supplies the degree-zero
boundary lifts. In positive dimension, an ambient lift stays in the
subcomplex since the boundary contains all its vertices.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- The vertex is strongly initial in the strict fiber of its image. -/
@[expose]
def IsFiberInitial {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) : Prop :=
  IsInitial _ (strictFiberVertex p x rfl)

/-- A specified image of the vertex gives the same strict-fiber initiality test. -/
theorem isFiberInitial_iff {X S : SSet.{u}} (p : X ⟶ S) {x : X _⦋0⦌} {s : S _⦋0⦌}
    (h : p.app (op ⦋0⦌) x = s) : IsFiberInitial p x ↔
      IsInitial _ (strictFiberVertex p x h) := by
  subst s
  rfl

/-- The actual full subcomplex of fiber-initial vertices. -/
@[expose]
def fiberInitialSubcomplex {X S : SSet.{u}} (p : X ⟶ S) : X.Subcomplex :=
  fullSubcategory X (fun x ↦ IsFiberInitial p (SSet.HomotopyCategory.objEquiv x))

/-- At degree zero, membership is exactly initiality in the strict fiber. -/
@[simp]
theorem mem_fiberInitialSubcomplex_zero {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) :
    x ∈ (fiberInitialSubcomplex p).obj (op ⦋0⦌) ↔ IsFiberInitial p x := by
  exact (mem_fullSubcategory_obj_zero (fun o ↦ IsFiberInitial p (SSet.HomotopyCategory.objEquiv o))
    x).trans (by rfl)

/-- The restriction of the map to its full subcomplex of fiber-initial vertices. -/
@[expose]
def fiberInitialProjection {X S : SSet.{u}} (p : X ⟶ S) :
    (fiberInitialSubcomplex p : SSet.{u}) ⟶ S :=
  (fiberInitialSubcomplex p).ι ≫ p

/-- An initial vertex in an actual strict fiber determines a vertex of the
full subcomplex over the chosen point of the base. -/
theorem exists_fiberInitialVertex_over {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌)
    (a : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌)
    (ha : IsInitial _ a) :
    ∃ x : (fiberInitialSubcomplex p : SSet.{u}) _⦋0⦌,
      (fiberInitialProjection p).app (op ⦋0⦌) x = s := by
  let v : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let h := SSet.yonedaEquiv.symm a
  let x := (pullback.fst p v).app (op ⦋0⦌) a
  have hsMap : (h ≫ pullback.fst p v) ≫ p = v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (h ≫ pullback.snd p v) (𝟙 _), Category.id_comp]
  have hs : p.app (op ⦋0⦌) x = s := by
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, h, Equiv.apply_symm_apply, x, v]
      using congrArg SSet.yonedaEquiv hsMap
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  have same : strictFiberVertex p x hs = a := by
    have hi : Mono ((pullback.fst p v).app (op ⦋0⦌)) :=
      (NatTrans.mono_iff_mono_app (pullback.fst p v)).1 inferInstance _
    apply (mono_iff_injective ((pullback.fst p v).app _)).1 hi
    exact strictFiberVertex_fst p x hs
  refine ⟨⟨x, (mem_fiberInitialSubcomplex_zero p x).2
    ((isFiberInitial_iff p hs).2 (same.symm ▸ ha))⟩, ?_⟩
  exact hs

/-- When every strict fiber has an initial vertex, the restricted projection
lifts against the inclusion of the empty boundary of the standard point. -/
theorem hasLiftingProperty_boundary_zero_fiberInitialProjection {X S : SSet.{u}}
    (p : X ⟶ S)
    (h : ∀ s : S _⦋0⦌, ∃ a : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌,
      IsInitial _ a) :
    HasLiftingProperty (SSet.boundary 0).ι (fiberInitialProjection p) := by
  constructor
  intro f g sq
  let s := SSet.yonedaEquiv g
  obtain ⟨a, ha⟩ := h s
  obtain ⟨x, hx⟩ := exists_fiberInitialVertex_over p s a ha
  have hEmpty : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact Subcomplex.isInitialBot
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm x, hEmpty.hom_ext _ _, ?_⟩
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx

/-- An ambient extension of a positive-dimensional boundary in the full
subcomplex factors through it and retains both lift triangles. -/
theorem exists_fiberInitialBoundaryLift_of_ambient {X S : SSet.{u}} (p : X ⟶ S)
    {n : ℕ} (f : (∂Δ[n + 1] : SSet.{u}) ⟶ (fiberInitialSubcomplex p : SSet.{u}))
    {g : (Δ[n + 1] : SSet.{u}) ⟶ S} (l : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (h₁ : (SSet.boundary (n + 1)).ι ≫ l = f ≫ (fiberInitialSubcomplex p).ι)
    (h₂ : l ≫ p = g) :
    ∃ l' : (Δ[n + 1] : SSet.{u}) ⟶ (fiberInitialSubcomplex p : SSet.{u}),
      (SSet.boundary (n + 1)).ι ≫ l' = f ∧ l' ≫ fiberInitialProjection p = g ∧
        l' ≫ (fiberInitialSubcomplex p).ι = l := by
  let F := fiberInitialSubcomplex p
  have hr : SSet.Subcomplex.range l ≤ F := by
    apply range_le_fullSubcategory_of_boundary
    intro t
    have ht : l.app (op ⦋0⦌) t.val = (f.app (op ⦋0⦌) t).val :=
      ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) t
    change IsFiberInitial p (l.app (op ⦋0⦌) t.val)
    rw [ht]
    exact (mem_fiberInitialSubcomplex_zero p _).1 (f.app (op ⦋0⦌) t).property
  let l' := SSet.Subcomplex.lift l hr
  have hproj : l' ≫ F.ι = l := SSet.Subcomplex.lift_ι l hr
  exact ⟨l', (cancel_mono F.ι).1 (by rw [Category.assoc, hproj, h₁]),
    by rw [fiberInitialProjection, ← Category.assoc, hproj, h₂], hproj⟩

/-- For a Cartesian fibration, the selected vertices are exactly those
that are H-initial in their strict fibers. -/
theorem IsCartesianFibration.mem_fiberInitialSubcomplex_zero_iff_isHInitial
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (x : X _⦋0⦌) :
    x ∈ (fiberInitialSubcomplex p).obj (op ⦋0⦌) ↔
      SimplicialMap.IsHInitial (strictFiberVertex p x rfl) := by
  let := hp.innerFibration
  let := SSet.quasicategory_of_innerFibration
    (pullback.snd p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ S))
  exact (mem_fiberInitialSubcomplex_zero p x).trans
    (SimplicialMap.isHInitial_iff_isInitial (strictFiberVertex p x rfl)).symm

/-- HTT Proposition 2.4.4.9(1). If each strict vertex fiber of a Cartesian
fibration has an initial vertex, the projection restricted to the full
subcomplex of fiber-initial vertices is a trivial Kan fibration. -/
theorem IsCartesianFibration.trivialKanFibrations_fiberInitialProjection
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (h : ∀ s : S _⦋0⦌, ∃ a : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌,
      SimplicialMap.IsHInitial a) :
    trivialKanFibrations (fiberInitialProjection p) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  cases n with
  | zero =>
    apply hasLiftingProperty_boundary_zero_fiberInitialProjection
    intro s
    obtain ⟨a, ha⟩ := h s
    let := hp.innerFibration
    let := SSet.quasicategory_of_innerFibration
      (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    exact ⟨a, (SimplicialMap.isHInitial_iff_isInitial a).1 ha⟩
  | succ n =>
    constructor
    intro f g sq
    let j := (fiberInitialSubcomplex p).ι
    let v := f.app (op ⦋0⦌) (boundaryFirstVertex n)
    have hv : IsFiberInitial p v.val := (mem_fiberInitialSubcomplex_zero p v.val).1 v.property
    let ambient : CommSq (f ≫ j) (SSet.boundary (n + 1)).ι p g :=
      ⟨(Category.assoc _ _ _).trans sq.w⟩
    obtain ⟨l⟩ := (hp.hasLift_boundary_of_isInitial_strictFiber ambient hv).exists_lift
    obtain ⟨fill, hBoundary, hBase, _⟩ :=
      exists_fiberInitialBoundaryLift_of_ambient p f l.l l.fac_left l.fac_right
    exact CommSq.HasLift.mk' ⟨fill, hBoundary, hBase⟩

end HigherToposTheory
