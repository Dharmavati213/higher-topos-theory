import HigherToposTheory

/-!
Root-import regressions for the right mapping spaces of the intervals `Iⁿ`. Run with
`lake env lean -DwarningAsError=true tests/IntervalMappingSpaces.lean` after building the Book.

The doubly pointed maps `Iᵐ ⟶ Iⁿ` are the maps `Δ[m] ⟶ Δ[n]`. For `m = 0` and `n = 1` the two
faces of `Δ[1]` give two different edges of `I¹` from `0` to `1`. The right mapping space of `I¹`
between its two points is `Δ[1]`, naturally in the maps of standard simplices. For the family of
intervals, the shaped objects over a doubly pointed simplicial set are the simplices of its right
mapping space. Over the edge `(Δ[1], 0, 1)`, a quasicategory and a categorical interval, they
form a weakly contractible category. The last example has the form of the hypothesis `hNec` of the
replacement proof of HHR Proposition 6.9 for the interval family.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite LeanFormalizations
open HigherToposTheory
open scoped Simplicial

universe u

namespace IntervalMappingSpacesTests
noncomputable section

/-! ### Maps of intervals -/

-- The doubly pointed maps `I¹ ⟶ I²` are the maps `Δ[1] ⟶ Δ[2]`.
example : ((Δ[1] : SSet.{u}) ⟶ Δ[2]) ≃ (rightMappingInterval.{u} 1 ⟶ rightMappingInterval 2) :=
  rightMappingIntervalEquiv 1 2

-- Through `stdSimplex.fullyFaithful.homEquiv`, they are the maps `[1] ⟶ [2]`.
example : (⦋1⦌ ⟶ ⦋2⦌) ≃ (rightMappingInterval.{u} 1 ⟶ rightMappingInterval 2) :=
  stdSimplex.fullyFaithful.homEquiv.trans (rightMappingIntervalEquiv 1 2)

-- Every doubly pointed map `I¹ ⟶ I²` is an interval map.
example (g : rightMappingInterval.{u} 1 ⟶ rightMappingInterval 2) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ Δ[2], rightMappingIntervalMap f = g :=
  rightMappingIntervalMap_surjective 1 2 g

/-- The two faces `Δ[0] ⟶ Δ[1]` induce different doubly pointed maps `I⁰ ⟶ I¹`: the interval
`I¹` has two different edges from `0` to `1`. -/
theorem rightMappingIntervalMap_δ_zero_ne_δ_one :
    rightMappingIntervalMap (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠
      rightMappingIntervalMap (stdSimplex.δ 1) := by
  intro h
  have h' := stdSimplex.map_injective (rightMappingIntervalMap_injective 0 1 h)
  have := congrArg (fun k : ⦋0⦌ ⟶ ⦋1⦌ ↦ k.toOrderHom 0) h'
  exact absurd this (by decide)

-- The bijection is functorial.
example {m n p : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (g : (Δ[n] : SSet.{u}) ⟶ Δ[p]) :
    rightMappingIntervalEquiv m p (f ≫ g) =
      rightMappingIntervalEquiv m n f ≫ rightMappingIntervalEquiv n p g := by
  simp

/-! ### The right mapping space of `I¹` -/

/-- `Hom^R_{I¹}(0, 1) ≅ Δ[1]`. -/
def rightMappingSpaceIntervalOneIso :
    rightMappingSpace (rightMappingInterval.{u} 1).src (rightMappingInterval 1).tgt ≅ Δ[1] :=
  rightMappingIntervalSpaceIso 1

-- The comparison `Δ[1] ⟶ Hom^R_{I¹}(0, 1)` is an isomorphism.
example : IsIso (rightMappingIntervalSimplex.{u} 1) := inferInstance

-- Its vertices are the doubly pointed maps `I⁰ ⟶ I¹`; the face `δ i` gives the interval map.
example (i : Fin 2) :
    rightMappingSimplexHom (stdSimplex.δ i ≫ rightMappingIntervalSimplex.{u} 1) =
      rightMappingIntervalMap (stdSimplex.δ i) := by
  simp

-- Naturality along the degeneracy `Δ[1] ⟶ Δ[0]`.
example :
    rightMappingSpaceMapOfEq (rightMappingIntervalMap (stdSimplex.σ (0 : Fin 1))).hom
        (rightMappingIntervalMap (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0])).map_src
        (rightMappingIntervalMap (stdSimplex.σ (0 : Fin 1))).map_tgt ≫
      (rightMappingIntervalSpaceIso 0).hom =
      (rightMappingIntervalSpaceIso 1).hom ≫ stdSimplex.σ 0 :=
  rightMappingIntervalSpaceIso_hom_naturality _

/-! ### Interval shapes -/

-- The family of intervals, indexed by `ULift ℕ`.
example : intervalShape.{u} = fun n ↦ rightMappingInterval n.down := rfl

-- The shaped objects over `X` for the interval family are the simplices of `Hom^R_X(0, 1)`.
example (X : DoublyPointedSSet.{u}) :
    ShapedOver intervalShape X ≌ CategoryOfSimplices (rightMappingSpace X.src X.tgt) :=
  intervalShapeEquivalence X

example (X : DoublyPointedSSet.{u}) : (simplexToIntervalShape X).IsEquivalence := inferInstance

example (X : DoublyPointedSSet.{u}) : (intervalShapeEquivalence X).inverse.IsEquivalence :=
  inferInstance

-- A simplex `σ : Δ[n] ⟶ Hom^R_X(0, 1)` is sent to its doubly pointed map `Iⁿ ⟶ X`.
example (X : DoublyPointedSSet.{u}) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace X.src X.tgt) :
    ((simplexToIntervalShape X).obj (CategoryOfSimplices.mk σ)).arrow = rightMappingSimplexHom σ :=
  rfl

/-- The edge `Δ[1]`, pointed by its endpoints. -/
abbrev edge : DoublyPointedSSet.{u} :=
  ⟨Δ[1], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1⟩

/-- Over the edge, the shaped objects of the interval family form a weakly contractible
category: `Δ[1]` is a quasicategory and a categorical interval at its endpoints. -/
theorem isWeaklyContractible_nerve_shapedOver_intervalShape_edge :
    IsWeaklyContractible (nerve (ShapedOver intervalShape edge.{u})) :=
  (isCategoricalInterval_stdSimplex_endpoints 1).isWeaklyContractible_nerve_shapedOver_intervalShape

-- The trivially fibrant form, with the right mapping space condition as the hypothesis.
example (X : DoublyPointedSSet.{u})
    (hX : (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace X.src X.tgt))) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape X)) :=
  isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp X hX

/-- The hypothesis on shaped objects over categorical intervals in the replacement proof of HHR
Proposition 6.9 holds for the family of intervals. -/
theorem hNec_intervalShape : ∀ X : DoublyPointedSSet.{u}, X.toSSet.Quasicategory →
    IsCategoricalInterval X.toSSet X.src X.tgt →
      IsWeaklyContractible (nerve (ShapedOver intervalShape X)) :=
  fun _ _ h ↦ h.isWeaklyContractible_nerve_shapedOver_intervalShape

end

end IntervalMappingSpacesTests

#print axioms IntervalMappingSpacesTests.rightMappingIntervalMap_δ_zero_ne_δ_one
#print axioms IntervalMappingSpacesTests.rightMappingSpaceIntervalOneIso
#print axioms IntervalMappingSpacesTests.isWeaklyContractible_nerve_shapedOver_intervalShape_edge
#print axioms IntervalMappingSpacesTests.hNec_intervalShape
#print axioms HigherToposTheory.eq_of_isPushout_of_notMem_range
#print axioms HigherToposTheory.isPushout_rightMappingIntervalCollapse
#print axioms HigherToposTheory.rightMappingIntervalCollapse_eq_coneLeg
#print axioms HigherToposTheory.exists_eq_stdSimplex_map_comp_rightMappingIntervalCollapse
#print axioms HigherToposTheory.eq_of_tensorHomOf_comp_rightMappingIntervalCollapse
#print axioms HigherToposTheory.rightMappingIntervalMap_bijective
#print axioms HigherToposTheory.rightMappingIntervalEquiv
#print axioms HigherToposTheory.rightMappingIntervalEquiv_symm_rightMappingIntervalMap
#print axioms HigherToposTheory.isIso_rightMappingIntervalSimplex
#print axioms HigherToposTheory.rightMappingIntervalSpaceIso
#print axioms HigherToposTheory.rightMappingIntervalSpaceIso_hom_naturality
open HigherToposTheory in
#print axioms isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval
#print axioms HigherToposTheory.intervalShapeToSimplex
#print axioms HigherToposTheory.intervalShapeEquivalence
#print axioms HigherToposTheory.isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp
open HigherToposTheory in
#print axioms IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape
