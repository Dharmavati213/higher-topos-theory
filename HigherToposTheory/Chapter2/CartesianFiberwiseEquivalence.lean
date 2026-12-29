module

public import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
public import HigherToposTheory.Chapter2.LocallyCartesianFiberwiseEquivalence

import HigherToposTheory.Chapter2.ProductSimplexTests

/-!
# Categorical equivalences from strict fibers of Cartesian fibrations

A map of Cartesian fibrations that preserves Cartesian edges and is a categorical equivalence
on every strict vertex fiber is a categorical equivalence, including after arbitrary base
change. Testing on standard simplices reduces the claim to the locally Cartesian criterion
(HTT Corollary 2.4.4.4). This supplies the categorical equivalence hypotheses of the
boundary-extension step in [HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
(April 9, 2017 edition, printed pp. 156–157).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X Y S T : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ S)

private theorem categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers_of_quasicategory
    [T.Quasicategory] (g : T ⟶ S)
    (hp : IsCartesianFibration (f ≫ q)) (hq : IsCartesianFibration q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge (f ≫ q) e →
      IsCartesianEdge q (e ≫ f))
    (hFiber : ∀ z : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S))) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl g) := by
  let p' := pullback.snd (f ≫ q) g
  let q' := pullback.snd q g
  let f' := baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl g
  have h : f' ≫ q' = p' := baseChangeMap_snd rfl g
  have hp' : IsCartesianFibration p' := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hq' : IsCartesianFibration q' := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq
  apply categoricalEquivalence_of_locallyCartesianFibration_vertexFibers f' q'
  · rw [h]
    exact hp'.isLocallyCartesianFibration
  · exact hq'.isLocallyCartesianFibration
  · intro e he
    rw [h] at he
    exact (hp.isCartesianEdge_comp_baseChangeMap rfl g hPreserves e
      ((hp'.isLocallyCartesianEdge_iff e).1 he)).isLocallyCartesianEdge
  · intro z
    let v : (Δ[0] : SSet.{u}) ⟶ T := SSet.const z
    exact (categoricalEquivalence_iteratedBaseChange_iff f q g v h).2 (by
      rw [show v ≫ g = SSet.const (g.app (op ⦋0⦌) z) from SSet.const_comp z g]
      exact hFiber _)

/-- A Cartesian-edge-preserving map of Cartesian fibrations that induces categorical equivalences
on all strict vertex fibers is a categorical equivalence over any simplicial base. -/
theorem categoricalEquivalence_of_cartesianFibration_vertexFibers
    (hp : IsCartesianFibration (f ≫ q)) (hq : IsCartesianFibration q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge (f ≫ q) e →
      IsCartesianEdge q (e ≫ f))
    (hFiber : ∀ z : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S))) :
    SimplicialMap.IsCategoricalEquivalence f := by
  apply categoricalEquivalence_of_baseChangeMap_simplex_tests f q
  intro n g
  exact categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers_of_quasicategory
    f q g hp hq hPreserves hFiber

/-- The strict-fiber criterion also gives a categorical equivalence on each actual base change. -/
theorem categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers (g : T ⟶ S)
    (hp : IsCartesianFibration (f ≫ q)) (hq : IsCartesianFibration q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge (f ≫ q) e →
      IsCartesianEdge q (e ≫ f))
    (hFiber : ∀ z : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S))) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl g) := by
  let f' := baseChangeMap (r := f) (q := q) (p := f ≫ q) rfl g
  let q' := pullback.snd q g
  apply categoricalEquivalence_of_baseChangeMap_simplex_tests f' q'
  intro n v
  exact (categoricalEquivalence_iteratedBaseChange_iff f q g v (baseChangeMap_snd rfl g)).2
    (categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers_of_quasicategory
      f q (v ≫ g) hp hq hPreserves hFiber)

end HigherToposTheory
