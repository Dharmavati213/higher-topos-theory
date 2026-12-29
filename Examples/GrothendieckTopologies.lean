module

import HigherToposTheory.Chapter6.GrothendieckTopologies

/-!
# Concrete witnesses for HTT §6.2.2 (`GrothendieckTopologies`)

Positive witnesses and negative controls for `HigherToposTheory.Chapter6.GrothendieckTopologies`
using narrow public imports:
- On `Δ[1]`, `{0} ⊆ Δ[1]` (`InfinitySieve.ofCharMap (𝟙 Δ[1])`) is a proper, non-empty sieve
  (`≠ ⊥` and `≠ ⊤`) whose characteristic map under `charMapEquiv` is `𝟙 Δ[1]`.
- Negative control: the upper predicate `{1} ⊆ Δ[1]` is NOT downward closed along the edge `0 → 1`.
- On the quasicategory `nerve (Fin 2)`, the trivial ∞-Grothendieck topology
  (`trivialInfinityGrothendieckTopology (nerve (Fin 2))`) and the discrete ∞-Grothendieck topology
  (transported from `⊤ : GrothendieckTopology (nerve (Fin 2)).HomotopyCategory`) are genuinely
  distinct: the empty sieve `⊥` on vertex `0` is covering in the discrete topology but NOT covering
  in the trivial topology.
- For the discrete topology on `nerve (Fin 2)`, `covInfinityCat` is a quasicategory, `covForget`
  is a Cartesian fibration, and the fiber `CovCat.Fiber` over vertex `1` contains distinct covering
  sieves (`⊥ ≠ ⊤`), whereas for the trivial topology every covering sieve in the fiber equals `⊤`.
- On the ordinary category `Fin 2`, `infinityGrothendieckTopologyNerveEquiv (Fin 2)` transports the
  distinct ordinary topologies `⊥` and `⊤` to distinct ∞-Grothendieck topologies on `nerve (Fin 2)`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.GrothendieckTopologies

/-- Vertex `0` of `Δ[1]`. -/
private abbrev v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.{0}.symm 0

/-- Vertex `1` of `Δ[1]`. -/
private abbrev v₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.{0}.symm 1

/-- The proper, non-empty sieve `{0} ⊆ Δ[1]` classified by `𝟙 Δ[1]`. -/
private noncomputable def lowerSieveDeltaOne : InfinitySieve (Δ[1] : SSet.{0}) :=
  InfinitySieve.ofCharMap (𝟙 (Δ[1] : SSet.{0}))

/-- Vertex `0` belongs to `{0} ⊆ Δ[1]`. -/
theorem lowerSieveDeltaOne_mem_zero :
    lowerSieveDeltaOne.obj (SSet.HomotopyCategory.mk v₀) := by
  change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)) = 0
  exact Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{0} 0

/-- Vertex `1` does NOT belong to `{0} ⊆ Δ[1]`. -/
theorem lowerSieveDeltaOne_not_mem_one :
    ¬ lowerSieveDeltaOne.obj (SSet.HomotopyCategory.mk v₁) := by
  intro h
  change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)) = 0 at h
  rw [Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{0} 1] at h
  exact absurd h (by decide)

/-- `{0} ⊆ Δ[1]` is strictly between `⊥` and `⊤`. -/
theorem lowerSieveDeltaOne_proper :
    lowerSieveDeltaOne ≠ ⊥ ∧ lowerSieveDeltaOne ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := lowerSieveDeltaOne_mem_zero
    rw [h] at this
    exact this
  · apply lowerSieveDeltaOne_not_mem_one
    rw [h]
    trivial

/-- The characteristic map of `{0} ⊆ Δ[1]` is `𝟙 Δ[1]` (HTT p. 596–597). -/
theorem charMap_lowerSieveDeltaOne :
    InfinitySieve.charMapEquiv (Δ[1] : SSet.{0}) lowerSieveDeltaOne = 𝟙 (Δ[1] : SSet.{0}) :=
  (InfinitySieve.charMapEquiv (Δ[1] : SSet.{0})).apply_symm_apply (𝟙 (Δ[1] : SSet.{0}))

/-- Negative control: the upper subset `{1} ⊆ Δ[1]` is NOT downward closed. -/
theorem upperPredicateDeltaOne_not_downwardClosed :
    ¬ (∀ ⦃x y : (Δ[1] : SSet.{0}).HomotopyCategory⦄, (x ⟶ y) →
        stdSimplex.obj₀Equiv.{0} (SSet.HomotopyCategory.objEquiv y) = 1 →
        stdSimplex.obj₀Equiv.{0} (SSet.HomotopyCategory.objEquiv x) = 1) := by
  intro hClosed
  have hEdge : SSet.HomotopyCategory.mk (edgeVertex (𝟙 (Δ[1] : SSet.{0})) 0) ⟶
      SSet.HomotopyCategory.mk (edgeVertex (𝟙 (Δ[1] : SSet.{0})) 1) :=
    SSet.HomotopyCategory.homMk (edgeOfMap (𝟙 (Δ[1] : SSet.{0})))
  have h1 : stdSimplex.obj₀Equiv.{0} (SSet.HomotopyCategory.objEquiv
      (SSet.HomotopyCategory.mk (edgeVertex (𝟙 (Δ[1] : SSet.{0})) 1))) = 1 := by
    change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)) = 1
    exact Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{0} 1
  have h0 := hClosed hEdge h1
  change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)) = 1 at h0
  rw [Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{0} 0] at h0
  exact absurd h0 (by decide)

/-- Vertex `0` of `nerve (Fin 2)`. -/
private abbrev n₀ : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ (0 : Fin 2)

/-- Vertex `1` of `nerve (Fin 2)`. -/
private abbrev n₁ : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ (1 : Fin 2)

/-- The discrete (largest) ∞-Grothendieck topology on `nerve (Fin 2)`, via HTT Remark 6.2.2.3. -/
private noncomputable def discreteTopologyNerveFin2 :
    InfinityGrothendieckTopology (nerve (Fin 2)) :=
  (infinityGrothendieckTopologyEquivHomotopy (nerve (Fin 2))).symm ⊤

/-- On `nerve (Fin 2)`, the empty sieve `⊥` on vertex `0` is NOT equal to `⊤` (witnessed by `id₀`). -/
theorem bot_ne_top_objectSieve_nerveFin2 :
    (⊥ : ObjectSieve n₀) ≠ (⊤ : ObjectSieve n₀) := by
  intro h
  let idV : (simplicialOvercategory (SSet.const n₀ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const n₀)).symm ⟨SSet.const n₀, SSet.comp_const _ _⟩
  have hTop : (⊤ : ObjectSieve n₀).obj (SSet.HomotopyCategory.mk idV) := trivial
  rw [← h] at hTop
  exact hTop

/-- Negative control: `⊥` is NOT covering in `trivialInfinityGrothendieckTopology (nerve (Fin 2))`,
whereas it IS covering in `discreteTopologyNerveFin2`; hence the two topologies differ. -/
theorem trivial_ne_discrete_nerveFin2 :
    (⊥ : ObjectSieve n₀) ∉ (trivialInfinityGrothendieckTopology (nerve (Fin 2))).sieves n₀ ∧
      (⊥ : ObjectSieve n₀) ∈ discreteTopologyNerveFin2.sieves n₀ ∧
      trivialInfinityGrothendieckTopology (nerve (Fin 2)) ≠ discreteTopologyNerveFin2 := by
  have hNotTriv :
      (⊥ : ObjectSieve n₀) ∉ (trivialInfinityGrothendieckTopology (nerve (Fin 2))).sieves n₀ :=
    bot_ne_top_objectSieve_nerveFin2
  have hDisc : (⊥ : ObjectSieve n₀) ∈ discreteTopologyNerveFin2.sieves n₀ := by
    change (sieveEquivObjectSieve n₀).symm ⊥ ∈ (⊤ : CategoryTheory.GrothendieckTopology _) _
    trivial
  refine ⟨hNotTriv, hDisc, fun hEq ↦ hNotTriv (hEq ▸ hDisc)⟩

/-- Positive witness for HTT Notation 6.2.2.8: `Cov(nerve (Fin 2))` for the discrete topology is a
quasicategory, `covForget` is a Cartesian fibration, and its strict fiber over vertex `1` is
isomorphic to the nerve of a non-subsingleton poset (`⊥ ≠ ⊤`). -/
theorem covNerveFin2_discrete_witness :
    (covInfinityCat discreteTopologyNerveFin2).Quasicategory ∧
      IsCartesianFibration (covForget discreteTopologyNerveFin2) ∧
      Nonempty (Limits.pullback (covForget discreteTopologyNerveFin2)
          (SSet.const n₁ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) ≅
        nerve (CovCat.Fiber
          (infinityGrothendieckTopologyEquivHomotopy (nerve (Fin 2)) discreteTopologyNerveFin2)
          (SSet.HomotopyCategory.mk n₁))) ∧
      ∃ A B : CovCat.Fiber
          (infinityGrothendieckTopologyEquivHomotopy (nerve (Fin 2)) discreteTopologyNerveFin2)
          (SSet.HomotopyCategory.mk n₁), A ≠ B := by
  refine ⟨quasicategory_covInfinityCat discreteTopologyNerveFin2,
    isCartesianFibration_covForget discreteTopologyNerveFin2,
    ⟨covInfinityCatFiberIso discreteTopologyNerveFin2 n₁⟩, ?_⟩
  let K := infinityGrothendieckTopologyEquivHomotopy (nerve (Fin 2)) discreteTopologyNerveFin2
  have hK : K = ⊤ :=
    (infinityGrothendieckTopologyEquivHomotopy (nerve (Fin 2))).apply_symm_apply ⊤
  refine ⟨⟨⊥, by change ⊥ ∈ K _; rw [hK]; trivial⟩, ⟨⊤, K.top_mem _⟩, fun hEq ↦ ?_⟩
  have hSieve : (⊥ : Sieve (SSet.HomotopyCategory.mk n₁)) = ⊤ := congrArg Subtype.val hEq
  have hId : (⊤ : Sieve (SSet.HomotopyCategory.mk n₁)).arrows (𝟙 (SSet.HomotopyCategory.mk n₁)) :=
    trivial
  rw [← hSieve] at hId
  exact hId

/-- Contrast: for `trivialInfinityGrothendieckTopology (nerve (Fin 2))`, every covering sieve in
the fiber over `n₁` is maximal (`⊤`). -/
theorem covNerveFin2_trivial_fiber_subsingleton
    (A : CovCat.Fiber
      (infinityGrothendieckTopologyEquivHomotopy (nerve (Fin 2))
        (trivialInfinityGrothendieckTopology (nerve (Fin 2))))
      (SSet.HomotopyCategory.mk n₁)) :
    A.1 = ⊤ := by
  have hMem : sieveEquivObjectSieve n₁ A.1 = ⊤ := A.2
  exact (sieveEquivObjectSieve n₁).injective (hMem.trans (OrderIso.map_top _).symm)

/-- Specialization of HTT Remark 6.2.2.3 to the nerve of the ordinary category `Fin 2`:
`⊥ ≠ ⊤` as ∞-Grothendieck topologies on `nerve (Fin 2)`. -/
theorem nerve_fin2_distinct_topologies :
    (infinityGrothendieckTopologyNerveEquiv (Fin 2)).symm ⊥ ≠
      (infinityGrothendieckTopologyNerveEquiv (Fin 2)).symm ⊤ := by
  intro hEq
  have hOrd : (⊥ : CategoryTheory.GrothendieckTopology (Fin 2)) = ⊤ :=
    (infinityGrothendieckTopologyNerveEquiv (Fin 2)).symm.injective hEq
  have hBot : (⊥ : Sieve (0 : Fin 2)) ∈ (⊥ : CategoryTheory.GrothendieckTopology (Fin 2)) 0 := by
    rw [hOrd]; trivial
  have hEqTop : (⊥ : Sieve (0 : Fin 2)) = ⊤ := hBot
  have hId : (⊤ : Sieve (0 : Fin 2)).arrows (𝟙 (0 : Fin 2)) := trivial
  rw [← hEqTop] at hId
  exact hId

end HigherToposTheory.Examples.GrothendieckTopologies
