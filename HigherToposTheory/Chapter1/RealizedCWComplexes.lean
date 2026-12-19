module

public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Topology.CWComplex.Abstract.Basic

/-!
# The CW decomposition of a simplicial realization

Realization preserves the pushouts and coproducts in the simplicial
skeletal filtration. The realized boundary arrows are the boundary
inclusions of disks, so this filtration gives a categorical CW complex
with one cell for each nondegenerate simplex.

This supplies the cell decomposition used in the realization direction of
[HTT Example 1.2.14.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67)
and supplies realized objects for
[HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial

universe u

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

private def realizationCofanIsColimit {ι : Type u} {A : ι → SSet.{u}}
    (c : Cofan A) (hc : IsColimit c) :
    IsColimit (Cofan.mk (toTop.obj c.pt) (fun i ↦ toTop.map (c.inj i))) := by
  let e := Discrete.compNatIsoDiscrete A toTop
  let s := toTop.mapCocone c
  refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e.symm s).symm
    (isColimitOfPreserves toTop hc)) (Cofan.ext (Iso.refl _) (fun i ↦ ?_))
  simp [e, s, Cofan.inj, Cocone.precompose]

private def realizeAttachments {α : Type} {A B : α → SSet.{u}}
    {g : ∀ a, A a ⟶ B a} {X X' : SSet.{u}} {f : X ⟶ X'}
    (c : AttachCells.{u} g f) :
    AttachCells.{u} (fun a ↦ toTop.map (g a)) (toTop.map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk (toTop.obj c.cofan₁.pt) (fun i ↦ toTop.map (c.cofan₁.inj i))
  cofan₂ := Cofan.mk (toTop.obj c.cofan₂.pt) (fun i ↦ toTop.map (c.cofan₂.inj i))
  isColimit₁ := realizationCofanIsColimit _ c.isColimit₁
  isColimit₂ := realizationCofanIsColimit _ c.isColimit₂
  m := toTop.map c.m
  hm i := by
    simp only [cofan_mk_inj, ← Functor.map_comp, c.hm]
  g₁ := toTop.map c.g₁
  g₂ := toTop.map c.g₂
  isPushout := c.isPushout.map toTop

private def realizeEmptyInclusionIso (X : SSet.{u}) :
    Arrow.mk (toTop.map (SSet.Subcomplex.ι (⊥ : X.Subcomplex))) ≅
      Arrow.mk (initial.to (toTop.obj X)) := by
  let e : toTop.obj ((⊥ : X.Subcomplex) : SSet.{u}) ≅ ⊥_ TopCat.{u} :=
    toTop.mapIso ((SSet.Subcomplex.isInitialBot (X := X)).uniqueUpToIso initialIsInitial) ≪≫
      PreservesInitial.iso toTop.{u}
  refine Arrow.isoMk e (Iso.refl _) ?_
  exact (initialIsInitial.ofIso e.symm).hom_ext _ _

private instance : PreservesWellOrderContinuousOfShape ℕ toTop.{u} where
  preservesColimitsOfShape _ _ := inferInstance

/-- Realizing the simplicial skeletal filtration gives a CW decomposition
of the actual topological realization. -/
def realizationCW (X : SSet.{u}) : TopCat.CWComplex (toTop.obj X) where
  toTransfiniteCompositionOfShape :=
    ((SSet.relativeCellComplex X).toTransfiniteCompositionOfShape.map toTop).ofArrowIso
      (realizeEmptyInclusionIso X)
  attachCells d hd :=
    (realizeAttachments ((SSet.relativeCellComplex X).attachCells d hd)).reindexCellTypes
      (TopCat.RelativeCWComplex.basicCell d) id (fun _ ↦ RealizedSimplex.boundaryArrowIso d)

theorem realizationCW_filtration (X : SSet.{u}) :
    (realizationCW X).F = (SSet.relativeCellComplex X).F ⋙ toTop := by
  rfl

/-- The cells of the realized decomposition are the nondegenerate simplices. -/
def realizationCWCellsEquiv (X : SSet.{u}) :
    (realizationCW X).Cells ≃ X.N :=
  let c := SSet.relativeCellComplex X
  let e : (realizationCW X).Cells ≃ c.Cells :=
    { toFun s := ⟨s.j, s.hj, s.k⟩
      invFun s := ⟨s.j, s.hj, s.k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  e.trans (SSet.relativeCellComplexCellsEquiv (X := X))

theorem realizationCWCellsEquiv_dim (X : SSet.{u}) (s : (realizationCW X).Cells) :
    (realizationCWCellsEquiv X s).dim = s.j := by
  rfl

/-- In particular the realized CW decomposition of a finite simplicial set
has finitely many cells. -/
theorem finite_realizationCWCells (X : SSet.{u}) [X.Finite] :
    Finite (realizationCW X).Cells :=
  Finite.of_equiv _ (realizationCWCellsEquiv X).symm

end

end HigherToposTheory
