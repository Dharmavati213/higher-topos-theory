module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter4.FatConeCartesianEdges

/-!
# Cartesian transformations on fat cones

[HTT Definition 6.1.3.1 and Lemma 6.1.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=562)
(April 2017, printed p. 544). The arrow simplicial set encodes a
transformation. The two triangles of the fat cone's cylinder recover the
pullback square on an arbitrary edge from the squares on the radial edges.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A transformation of diagrams is Cartesian if its square on every edge is a pullback. -/
def IsCartesianTransformation {K X : SSet.{u}}
    (α : K ⟶ (ihom Δ[1]).obj X) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsLimitDiagram (arrowCoherentSquare (e ≫ α))

/-- The pullback tests are the Cartesian edge tests for target evaluation. -/
theorem isCartesianTransformation_iff_cartesianEdges {K X : SSet.{u}} [X.Quasicategory]
    (α : K ⟶ (ihom Δ[1]).obj X) :
    IsCartesianTransformation α ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsCartesianEdge (arrowEndpoint X 1) (e ≫ α) :=
  forall_congr' fun e ↦ (isCartesianEdge_arrowTarget_iff_isLimitDiagram (e ≫ α)).symm

/-- A transformation on a fat right cone is Cartesian exactly when its square
on each vertical edge from a base vertex to the apex is a pullback. -/
theorem isCartesianTransformation_fatRightCone_iff {K X : SSet.{u}} [X.Quasicategory]
    (α : fatJoin K Δ[0] ⟶ (ihom Δ[1]).obj X) :
    IsCartesianTransformation α ↔ ∀ x : (Δ[0] : SSet.{u}) ⟶ K,
      IsLimitDiagram (arrowCoherentSquare (fatConeRadialEdge x ≫ α)) := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  simp only [← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  constructor
  · intro h x
    exact h (fatConeRadialEdge x)
  · intro h e
    let := arrowTarget_innerFibration (X := X)
    exact fatCone_cartesianEdges_of_radial (arrowEndpoint X 1) α h e

/-- HTT Lemma 6.1.3.2. The restrictions to the fat cones on the individual
base vertices detect Cartesian transformations. -/
theorem isCartesianTransformation_fatRightCone_iff_restrictions
    {K X : SSet.{u}} [X.Quasicategory] (α : fatJoin K Δ[0] ⟶ (ihom Δ[1]).obj X) :
    IsCartesianTransformation α ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ K,
        IsCartesianTransformation (fatJoin.map x (𝟙 (Δ[0] : SSet.{u})) ≫ α) := by
  constructor
  · intro h x e
    simpa only [Category.assoc] using h (e ≫ fatJoin.map x (𝟙 (Δ[0] : SSet.{u})))
  · intro h
    refine (isCartesianTransformation_fatRightCone_iff α).2 (fun x ↦ ?_)
    have he := fatConeRadialEdge_naturality (𝟙 (Δ[0] : SSet.{u})) x
    rw [Category.id_comp] at he
    rw [← he, Category.assoc]
    exact h x (fatConeRadialEdge (𝟙 (Δ[0] : SSet.{u})))

end HigherToposTheory
