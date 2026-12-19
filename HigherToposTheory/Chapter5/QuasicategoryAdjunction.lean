module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CocartesianEdges

/-!
# Interval correspondences for adjunctions

HTT Definition 5.2.2.1 presents an adjunction by a Cartesian and coCartesian
fibration over the walking arrow. The given source and target quasicategories
are identified by categorical equivalences with the actual endpoint fibers.
The associated functors are presented by cylinders over the walking arrow
as in Definition 5.2.1.1 and its dual.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- An interval correspondence with specified endpoints `C` and `D`. -/
structure IntervalCorrespondence (C D : SSet.{u}) where
  /-- The total simplicial set of the correspondence. -/
  total : SSet.{u}
  /-- The map to the walking arrow. -/
  projection : total ⟶ Δ[1]
  /-- The specified map of the source to the strict zero fiber. -/
  source : C ⟶ correspondenceFiber projection 0
  /-- The specified map of the target to the strict one fiber. -/
  target : D ⟶ correspondenceFiber projection 1
  /-- The source comparison is a categorical equivalence. -/
  sourceEquivalence : SSet.categoricalEquivalences source
  /-- The target comparison is a categorical equivalence. -/
  targetEquivalence : SSet.categoricalEquivalences target

namespace IntervalCorrespondence

noncomputable section

variable {C D : SSet.{u}}

/-- The original source functor into the total space. -/
abbrev sourceInclusion (M : IntervalCorrespondence C D) : C ⟶ M.total :=
  M.source ≫ pullback.fst _ _

/-- The original target functor into the total space. -/
abbrev targetInclusion (M : IntervalCorrespondence C D) : D ⟶ M.total :=
  M.target ≫ pullback.fst _ _

/-- The horizontal face at a fixed endpoint of the walking arrow. -/
abbrev intervalFace (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The path across the interval at the given vertex of the diagram shape. -/
abbrev intervalEdge {K : SSet.{u}} (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
  lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))

/-- A natural transformation over the walking arrow, with the prescribed
two endpoint diagrams in the total space. -/
structure Cylinder {K : SSet.{u}} (M : IntervalCorrespondence C D) (left right : K ⟶ M.total) where
  /-- The natural transformation itself. -/
  hom : K ⊗ (Δ[1] : SSet.{u}) ⟶ M.total
  /-- The transformation covers the interval projection. -/
  over : hom ≫ M.projection = snd K Δ[1]
  /-- The zero face is the prescribed source diagram. -/
  atSource : intervalFace K 0 ≫ hom = left
  /-- The one face is the prescribed target diagram. -/
  atTarget : intervalFace K 1 ≫ hom = right

/-- The component of an associated cylinder is over the original forward
edge of the walking arrow. -/
theorem Cylinder.edge_over {K : SSet.{u}} {M : IntervalCorrespondence C D} {left right : K ⟶ M.total}
    (F : M.Cylinder left right) (x : K _⦋0⦌) :
    intervalEdge x ≫ F.hom ≫ M.projection = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [F.over, CartesianMonoidalCategory.lift_snd]

/-- The coCartesian associated functor of the interval correspondence. -/
@[expose]
def IsAssociatedLeft (M : IntervalCorrespondence C D) (f : C ⟶ D) : Prop :=
  ∃ F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion),
    ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ F.hom)

/-- The Cartesian associated functor of the interval correspondence. -/
@[expose]
def IsAssociatedRight (M : IntervalCorrespondence C D) (g : D ⟶ C) : Prop :=
  ∃ G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion,
    ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ G.hom)

end

end IntervalCorrespondence

/-- An adjunction in the sense of HTT Definition 5.2.2.1, using the actual
fibers over the endpoints of the walking arrow. -/
structure QuasicategoryAdjunction (C D : SSet.{u}) extends IntervalCorrespondence C D where
  /-- Cartesian lifts for the right adjoint. -/
  cartesian : IsCartesianFibration projection
  /-- CoCartesian lifts for the left adjoint. -/
  cocartesian : IsCocartesianFibration projection

/-- The two functors are adjoint if they are associated to the same
Cartesian and coCartesian interval correspondence. -/
@[expose]
def IsQuasicategoryLeftAdjoint {C D : SSet.{u}} (f : C ⟶ D) (g : D ⟶ C) : Prop :=
  ∃ M : QuasicategoryAdjunction C D,
    M.toIntervalCorrespondence.IsAssociatedLeft f ∧ M.toIntervalCorrespondence.IsAssociatedRight g

end HigherToposTheory
