module

import HigherToposTheory.Chapter2.FiberInitialSubcomplex
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.InitialObjectDuality

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open scoped Simplicial

noncomputable section

private abbrev A := (Δ[1] : SSet.{0})
private abbrev B := (Δ[0] : SSet.{0})
private abbrev p : A ⟶ B := stdSimplex.isTerminalObj₀.from A
private abbrev x₀ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev x₁ : A _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem initial_iff (x : A _⦋0⦌) : IsFiberInitial p x ↔ IsInitial A x := by
  let v : B ⟶ B := SSet.const (p.app (op ⦋0⦌) x)
  have hv : v = 𝟙 B := stdSimplex.isTerminalObj₀.hom_ext _ _
  let : IsIso v := hv ▸ inferInstance
  let e := asIso (pullback.fst p v)
  let a := strictFiberVertex p x rfl
  have ha : e.hom.app (op ⦋0⦌) a = x := strictFiberVertex_fst _ _ _
  have hinv : e.inv.app (op ⦋0⦌) x = a := by
    rw [← ha]
    change (e.hom ≫ e.inv).app (op ⦋0⦌) a = a
    rw [Iso.hom_inv_id]
    rfl
  constructor
  · intro h
    have h' : IsInitial A (e.hom.app (op ⦋0⦌) a) :=
      IsFinal.map_iso h (SSet.opFunctor.mapIso e)
    exact ha ▸ h'
  · intro h
    have h' : IsInitial _ (e.inv.app (op ⦋0⦌) x) :=
      IsFinal.map_iso h (SSet.opFunctor.mapIso e.symm)
    change IsInitial _ a
    exact hinv ▸ h'

private theorem x₀_mem : x₀ ∈ (fiberInitialSubcomplex p).obj (op ⦋0⦌) :=
  (mem_fiberInitialSubcomplex_zero _ _).2
    ((initial_iff _).2 ((SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero))

-- The full subcomplex contains vertex zero and excludes vertex one of the walking-arrow fiber.
example : x₀ ∈ (fiberInitialSubcomplex p).obj (op ⦋0⦌) ∧
    x₁ ∉ (fiberInitialSubcomplex p).obj (op ⦋0⦌) := by
  refine ⟨x₀_mem, fun h ↦ ?_⟩
  apply not_isHInitial_stdSimplex_one
  exact (SimplicialMap.isHInitial_iff_isInitial _).2
    ((initial_iff _).1 ((mem_fiberInitialSubcomplex_zero _ _).1 h))

-- The strict fiber over the point supplies an actual lift of the zero boundary square.
example : ∃ l : B ⟶ (fiberInitialSubcomplex p : SSet.{0}),
    (SSet.boundary 0).ι ≫ l =
      SSet.const (⟨x₀, x₀_mem⟩ : (fiberInitialSubcomplex p : SSet.{0}) _⦋0⦌) ∧
    l ≫ fiberInitialProjection p = 𝟙 B := by
  let : HasLiftingProperty (SSet.boundary 0).ι (fiberInitialProjection p) :=
    hasLiftingProperty_boundary_zero_fiberInitialProjection p fun s ↦ by
      have hs : p.app (op ⦋0⦌) x₀ = s :=
        SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact ⟨strictFiberVertex p x₀ hs, (isFiberInitial_iff p hs).1
        ((mem_fiberInitialSubcomplex_zero _ _).1 x₀_mem)⟩
  let sq : CommSq
      (SSet.const (⟨x₀, x₀_mem⟩ : (fiberInitialSubcomplex p : SSet.{0}) _⦋0⦌))
      (SSet.boundary 0).ι (fiberInitialProjection p) (𝟙 B) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

-- The ambient constant edge at zero gives the extension in the full subcomplex.
example : ∃ l : A ⟶ (fiberInitialSubcomplex p : SSet.{0}),
    (SSet.boundary 1).ι ≫ l =
      SSet.const (⟨x₀, x₀_mem⟩ : (fiberInitialSubcomplex p : SSet.{0}) _⦋0⦌) ∧
    l ≫ fiberInitialProjection p = p ∧ l ≫ (fiberInitialSubcomplex p).ι = SSet.const x₀ := by
  apply exists_fiberInitialBoundaryLift_of_ambient p _ (SSet.const x₀)
  · rw [SSet.comp_const, SSet.const_comp]
    rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem initialInIdentityFiber (s : A _⦋0⦌)
    (a : (pullback (𝟙 A) (SSet.const s : B ⟶ A)) _⦋0⦌) : IsInitial _ a := by
  let e := asIso (pullback.snd (𝟙 A) (SSet.const s : B ⟶ A))
  let terminalFiber := stdSimplex.isTerminalObj₀.ofIso e.symm
  refine LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 ?_
  intro n f hf
  exact ⟨terminalFiber.from _, terminalFiber.hom_ext _ _⟩

private theorem boundaryInIdentityFiberInitial :
    SSet.Subcomplex.range (SSet.boundary.{0} 1).ι ≤ fiberInitialSubcomplex (𝟙 A) := by
  rintro d _ ⟨t, rfl⟩ φ
  exact initialInIdentityFiber _ _

-- Both ends of the boundary lift over the nondegenerate edge of the base.
example :
    ∃ l : A ⟶ (fiberInitialSubcomplex (𝟙 A) : SSet.{0}),
      (SSet.boundary 1).ι ≫ l =
        SSet.Subcomplex.lift (SSet.boundary 1).ι boundaryInIdentityFiberInitial ∧
      l ≫ fiberInitialProjection (𝟙 A) = 𝟙 A := by
  let idCart := isCartesianFibration_of_isIso (𝟙 A)
  have hTrivial := idCart.trivialKanFibrations_fiberInitialProjection (fun s ↦ by
    let a := strictFiberVertex (𝟙 A) s rfl
    let : InnerFibration (pullback.snd (𝟙 A) (SSet.const s : B ⟶ A)) :=
      (isCartesianFibration_of_isIso _).innerFibration
    let : (pullback (𝟙 A) (SSet.const s : B ⟶ A)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd (𝟙 A) (SSet.const s : B ⟶ A))
    exact ⟨a, (SimplicialMap.isHInitial_iff_isInitial
      (S := pullback (𝟙 A) (SSet.const s : B ⟶ A)) a).2 (initialInIdentityFiber s a)⟩)
  let f := SSet.Subcomplex.lift (SSet.boundary 1).ι boundaryInIdentityFiberInitial
  let sq : CommSq f (SSet.boundary 1).ι (fiberInitialProjection (𝟙 A)) (𝟙 A) :=
    ⟨by
      simpa only [fiberInitialProjection, Category.comp_id] using
        (SSet.Subcomplex.lift_ι (SSet.boundary 1).ι boundaryInIdentityFiberInitial)⟩
  obtain ⟨l⟩ := ((trivialKanFibrations_iff _).1 hTrivial 1).sq_hasLift sq |>.exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩
