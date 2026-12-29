module

public import HigherToposTheory.Chapter3.CartesianCylinderStrongHomotopy
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter3.CartesianInversePreservation
import HigherToposTheory.Chapter3.CartesianInverseSimplexTests
import HigherToposTheory.Chapter3.CartesianInverseSkeleton

/-!
# A strong left inverse from equivalences on the strict fibers

The first inverse in the proof of
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
is glued from the prescribed extensions over simplices. Its Cartesian
vertical edges give a strong homotopy after lifting the inverse to the
natural markings. The marked comparison supplies Cartesian-edge preservation.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

private theorem exists_cartesianLeftInverseCylinder_of_vertexFibers
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (hFiber : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf s)) :
    ∃ (r : Y ⟶ X) (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ X),
      r ≫ p = q ∧ H ≫ p = fst _ _ ≫ p ∧ SSet.ι₀ ≫ H = f ≫ r ∧ SSet.ι₁ ≫ H = 𝟙 X ∧
      ∀ x : X _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
  subst p
  let a := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let b := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  let e := 𝟙 (Δ[1] : SSet.{u})
  have extend (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ S)
      (d : CartesianLeftInverseCylinder (q := q) f rfl a b e (Over.mk ((∂Δ[n]).ι ≫ s))) :
      ∃ d' : CartesianLeftInverseCylinder (q := q) f rfl a b e (Over.mk s),
        d'.restrict (Over.homMk (∂Δ[n]).ι rfl) = d := by
    obtain ⟨d', hr, hH, hCart⟩ := exists_sliceLeftInverseCylinder_extension_of_vertexFibers
      hp hq hPreserves (fun z ↦ hFiber (SSet.const z)) s d.val d.property
    let chosen : CartesianLeftInverseCylinder (q := q) f rfl a b e (Over.mk s) := ⟨d', hCart⟩
    refine ⟨chosen, Subtype.ext ((CartesianLeftInverseCylinder.restrict_val chosen _).trans ?_)⟩
    exact d'.restrict_eq_of_maps _ d.val hr hH
  obtain ⟨d⟩ := CartesianLeftInverseCylinder.nonempty_of_boundaryExtensions extend (Over.mk (𝟙 S))
  obtain ⟨r, H, _, _, hr, hBase, h₀, h₁, hCart⟩ :=
    SliceLeftInverseCylinder.exists_cartesianCylinder_of_identityTest e d.val d.property
  exact ⟨r, H, hr, hBase, h₀, h₁, hCart⟩

namespace MarkedSSet

/-- A marked comparison of Cartesian fibrations that is a categorical equivalence on
every strict vertex fiber has a strong left inverse over the original base. -/
theorem exists_strongLeftInverse_of_vertexFibers
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (hFiber : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s)) :
    ∃ r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
      StronglyHomotopic (f ≫ r) (𝟙 _) := by
  let hf : f.left.hom ≫ q = p := congrArg Hom.hom (Over.w f)
  have hEss (s : (Δ[0] : SSet.{u}) ⟶ S) :
      (mapHomotopyCategory (baseChangeMap hf s)).EssSurj := by
    let : (mapHomotopyCategory (baseChangeMap hf s)).IsEquivalence :=
      (hFiber s).isEquivalence_mapHomotopyCategory
    infer_instance
  obtain ⟨r, H, hr, hBase, h₀, h₁, hCart⟩ :=
    exists_cartesianLeftInverseCylinder_of_vertexFibers hp hq hf (fun _ h ↦ f.left.map_mem h) hFiber
  obtain ⟨r', hr'⟩ := exists_markedInverse_of_cartesianLeftInverse hp hq f r hr hEss H h₀ h₁ hCart
  refine ⟨r', stronglyHomotopic_of_cartesianCylinder hp hp (f ≫ r') (𝟙 _) H hBase ?_ h₁ hCart⟩
  change SSet.ι₀ ≫ H = f.left.hom ≫ r'.left.hom
  rw [hr']
  exact h₀

end MarkedSSet

end HigherToposTheory
