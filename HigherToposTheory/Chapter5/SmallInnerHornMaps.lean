module

public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Cardinal bounds for inner horn maps

The bound on the number of maps from inner horns applies to both the
quasicategorical exhaustion and the cellular replacement in HTT Proposition 5.4.1.2.
-/

public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- In a fixed degree every simplex is a restriction of a nondegenerate
simplex along a simplex-category morphism. -/
private theorem hasCardinalLT_simplices {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hX : IsKappaSmall X κ) (n : ℕ) :
    HasCardinalLT (X _⦋n⦌) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  refine (hasCardinalLT_sigma (fun s : X.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hX
    (fun _ ↦ hasCardinalLT_of_finite _ κ hκ)).of_surjective
      (fun ⟨s, f⟩ ↦ X.map f.op s.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

/-- An assignment of values to a finite set has cardinality at most the
larger of the cardinality of the value type and `ℵ₀`. -/
private theorem hasCardinalLT_finiteAssignments {α : Type} [Fintype α]
    {β : Type u} {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 < κ)
    (hβ : HasCardinalLT β κ) : HasCardinalLT (α → β) κ := by
  simp only [HasCardinalLT, Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_power,
    Cardinal.mk_fintype α, Cardinal.lift_natCast]
  apply Cardinal.power_nat_le_max.trans_lt
  exact max_lt hβ (by simpa using hκ)

/-- A horn map is determined by its values on its finitely many
codimension-one faces. -/
private theorem hasCardinalLT_hornMaps {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ)
    (n : ℕ) (i : Fin (n + 3)) :
    HasCardinalLT ((Λ[n + 2, i] : SSet.{u}) ⟶ X) κ := by
  classical
  refine (hasCardinalLT_finiteAssignments (α := {j : Fin (n + 3) // j ≠ i}) hκ
    (hasCardinalLT_simplices hX (n + 1))).of_injective
      (fun f j ↦ f.app _ (SSet.horn.face i j.1 j.2)) ?_
  intro f g h
  exact SSet.horn.hom_ext f g fun j hj ↦ congrFun h ⟨j, hj⟩

/-- An inner horn of dimension at least two with a map into `X`. -/
abbrev InnerHornMap (X : SSet.{u}) :=
  Σ n : ℕ, Σ i : {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)},
    (Λ[n + 2, i.1] : SSet.{u}) ⟶ X

/-- A small simplicial set admits fewer than `κ` maps from all inner horns. -/
theorem hasCardinalLT_innerHornMaps {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) :
    HasCardinalLT (InnerHornMap X) κ :=
  hasCardinalLT_sigma _ κ (by simpa [HasCardinalLT] using hκ) fun n ↦
    hasCardinalLT_sigma _ κ (hasCardinalLT_of_finite _ κ hκ.le) fun i ↦
      hasCardinalLT_hornMaps hκ hX n i.1

end HigherToposTheory
