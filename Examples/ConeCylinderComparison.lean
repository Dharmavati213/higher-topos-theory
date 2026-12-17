import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter5.ConeCylinderComparison

/-! Examples for the comparison `K ⊗ (B ⋆ Δ⁰) ⟶ (K ⊗ B) ⋆ Δ⁰` and the
cylinder collapse `Δ¹ ⊗ K ⟶ K ⋆ Δ⁰`, infrastructure for HTT Proposition 5.3.1.22. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace ConeCylinderComparisonTests

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem app_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (x : X _⦋0⦌) :
    f.app _ x = g.app _ x := by
  rw [h]

-- Each vertex `(k, b)` of `K ⊗ B` is fixed.
example {K B : SSet.{u}} (k : K _⦋0⦌) (b : B _⦋0⦌) :
    (coneCylinderComparison K B).app _ (k, (simplicialJoinInl B Δ[0]).app _ b) =
      (simplicialJoinInl (K ⊗ B) Δ[0]).app _ (k, b) :=
  app_eq (whiskerLeft_simplicialJoinInl_coneCylinderComparison K B) (k, b)

-- Each vertex `(k, ∞)` goes to the cone point.
example {K B : SSet.{u}} (k : K _⦋0⦌) :
    (coneCylinderComparison K B).app _ (k, (simplicialJoinInr B Δ[0]).app _ point) =
      (simplicialJoinInr (K ⊗ B) Δ[0]).app _ point :=
  app_eq (whiskerLeft_simplicialJoinInr_coneCylinderComparison K B) (k, point)

-- On `Δ[1] ⊗ (Δ[0] ⋆ Δ[0])` the two vertices over the diagram are fixed, and the two
-- over the cone point are identified.
example (i : Fin 2) :
    (coneCylinderComparison (Δ[1] : SSet.{u}) Δ[0]).app _
        (vertex i, (simplicialJoinInl Δ[0] Δ[0]).app _ point) =
      (simplicialJoinInl ((Δ[1] : SSet.{u}) ⊗ Δ[0]) Δ[0]).app _ (vertex i, point) :=
  app_eq (whiskerLeft_simplicialJoinInl_coneCylinderComparison _ _) (vertex i, point)

example :
    (coneCylinderComparison (Δ[1] : SSet.{u}) Δ[0]).app _
        (vertex 0, (simplicialJoinInr Δ[0] Δ[0]).app _ point) =
      (coneCylinderComparison (Δ[1] : SSet.{u}) Δ[0]).app _
        (vertex 1, (simplicialJoinInr Δ[0] Δ[0]).app _ point) :=
  (app_eq (whiskerLeft_simplicialJoinInr_coneCylinderComparison _ _) (vertex 0, point)).trans
    (app_eq (whiskerLeft_simplicialJoinInr_coneCylinderComparison _ _) (vertex 1, point)).symm

-- The second component is the projection to the right cone, on vertices.
example {K B : SSet.{u}} (k : K _⦋0⦌) (z : (simplicialJoin B Δ[0]) _⦋0⦌) :
    (simplicialJoinBifunctor.map (snd K B ×ₘ 𝟙 Δ[0])).app _
        ((coneCylinderComparison K B).app _ (k, z)) = z :=
  app_eq (coneCylinderComparison_snd K B) (k, z)

-- For a point, the collapse is the inverse of the standard isomorphism `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`
-- on the first factor.
example : coneCylinderCollapse (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 0 0).hom =
    fst _ _ := by
  rw [← simplicialRightConeCoordinate_point, coneCylinderCollapse_coordinate]

-- The endpoints of the collapse on `Δ[1]`.
example : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[1] ≫
    coneCylinderCollapse (Δ[1] : SSet.{u}) = simplicialJoinInl Δ[1] Δ[0] :=
  leftCylinderEndpoint_zero_coneCylinderCollapse _

example : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[1] ≫
    coneCylinderCollapse (Δ[1] : SSet.{u}) =
      stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr Δ[1] Δ[0] :=
  leftCylinderEndpoint_one_coneCylinderCollapse _

-- The statements in the vocabulary of right cones (HTT Notation 1.2.8.4), as used by the
-- Book predicate of κ-filtered ∞-categories.
example (K B : SSet.{u}) :
    (K ◁ simplicialRightConeDiagram.app B) ≫ coneCylinderComparison K B =
      simplicialRightConeDiagram.app (K ⊗ B) :=
  whiskerLeft_simplicialJoinInl_coneCylinderComparison K B

example (K B : SSet.{u}) :
    coneCylinderComparison K B ≫ simplicialRightConeFunctor.map (snd K B) =
      snd K (simplicialRightCone B) :=
  coneCylinderComparison_snd K B

example (K : SSet.{u}) {B B' : SSet.{u}} (g : B ⟶ B') :
    (K ◁ simplicialRightConeFunctor.map g) ≫ coneCylinderComparison K B' =
      coneCylinderComparison K B ≫ simplicialRightConeFunctor.map (K ◁ g) :=
  coneCylinderComparison_naturality_right K g

-- The shape needed when `B = Δ⁰ ⋆ L` after the associativity isomorphism: the inclusion
-- of `Δ⁰ ⋆ L` in `(Δ⁰ ⋆ L) ⋆ Δ⁰` followed by the inclusion of `L`.
example (K L : SSet.{u}) :
    (K ◁ simplicialJoinInr Δ[0] L) ≫ (K ◁ simplicialJoinInl (simplicialJoin Δ[0] L) Δ[0]) ≫
        coneCylinderComparison K (simplicialJoin Δ[0] L) =
      simplicialJoinInl (K ⊗ L) Δ[0] ≫
        simplicialJoinBifunctor.map ((K ◁ simplicialJoinInr Δ[0] L) ×ₘ 𝟙 Δ[0]) := by
  rw [whiskerLeft_simplicialJoinInl_coneCylinderComparison, simplicialJoinInl_naturality]

end ConeCylinderComparisonTests
