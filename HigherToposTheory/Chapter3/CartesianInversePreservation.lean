module

public import HigherToposTheory.Chapter3.MarkedCartesianMaps
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter3.CartesianInverseComparisonTriangles
import HigherToposTheory.Chapter3.CartesianInverseTargetEdge

/-!
# Cartesian-edge preservation of the prescribed inverse

In the converse of [HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174), the chosen left inverse
has a Cartesian cylinder from the first composite to the identity. Together
with essential surjectivity on the strict fibers, this makes the inverse a
map of the naturally marked Cartesian fibrations.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SimplicialSliceCylinder
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A left inverse over the base with a Cartesian cylinder preserves Cartesian
edges if the original map preserves them and is essentially surjective on each
strict vertex fiber. -/
theorem isCartesianEdge_comp_of_cartesianLeftInverse
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p) {r : Y ⟶ X} (hr : r ≫ p = q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (hEss : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, (mapHomotopyCategory (baseChangeMap hf s)).EssSurj)
    (H : X ⊗ Δ[1] ⟶ X) (hZero : SSet.ι₀ ≫ H = f ≫ r) (hOne : SSet.ι₁ ≫ H = 𝟙 X)
    (hVertical : ∀ x : X _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H))
    {g : (Δ[1] : SSet.{u}) ⟶ Y} (hg : IsCartesianEdge q g) :
    IsCartesianEdge p (g ≫ r) := by
  let y := stdSimplex.δ (0 : Fin 2) ≫ g
  let s := y ≫ q
  obtain ⟨x, ε, _, hε, hεsrc, hεtgt, hεbase⟩ :=
    hq.exists_vertical_cartesian_edge_of_fiber_essSurj hf (y := y) rfl (hEss s)
  have hεbase' : ε ≫ q = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ g ≫ q := by
    simpa only [s, y, Category.assoc] using hεbase
  obtain ⟨u, t₁, t₂, hU, _, _, hFirst₁, hLast₁, _, _, hLast₂, hLong₂, hBase₂, hFirst₂, hFirstBase₂⟩ :=
    hp.exists_cartesian_comparison_triangles hq hf hPreserves hg hε hεsrc hεtgt hεbase'
  let : InnerFibration q := hq.innerFibration
  have hOver : r ≫ p = q ≫ 𝟙 S := hr.trans (Category.comp_id _).symm
  -- The first triangle compares a lift from the source with the vertical edge.
  have hεr : IsCartesianEdge p (ε ≫ r) := hp.isCartesianEdge_comp_of_comp_eq_const hOver hε hεbase
  have first₁ : IsCartesianEdge p (stdSimplex.δ 2 ≫ (t₁ ≫ r)) := by
    rw [← Category.assoc, hFirst₁, Category.assoc]
    exact isCartesianEdge_comp_of_cartesianCylinder_to_id hp H hVertical hZero hOne hU
  have last₁ : IsCartesianEdge p (stdSimplex.δ 0 ≫ (t₁ ≫ r)) := by
    rw [← Category.assoc, hLast₁]
    exact hεr
  have long₁ := (hp.isCartesianEdge_first_iff_long (t₁ ≫ r) last₁).1 first₁
  -- Cancel the vertical first edge in the second triangle.
  have first₂ : IsCartesianEdge p (stdSimplex.δ 2 ≫ (t₂ ≫ r)) := by
    rw [← Category.assoc]
    exact hp.isCartesianEdge_comp_of_comp_eq_const hOver hFirst₂ hFirstBase₂
  have long₂ : IsCartesianEdge p (stdSimplex.δ 1 ≫ (t₂ ≫ r)) := by
    rw [← Category.assoc, hLong₂, Category.assoc]
    exact long₁
  have hBase : (t₂ ≫ r) ≫ p = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ (t₂ ≫ r) ≫ p := by
    simpa only [Category.assoc, hr, reassoc_of% hLast₂] using hBase₂
  have last₂ := hp.isCartesianEdge_last_of_vertical_first_of_long (t₂ ≫ r) hBase first₂ long₂
  simpa only [← Category.assoc, hLast₂] using last₂

namespace MarkedSSet

/-- The prescribed ordinary inverse with a Cartesian cylinder lifts to the
natural markings with the original underlying map. -/
theorem exists_markedInverse_of_cartesianLeftInverse
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (r : Y ⟶ X) (hr : r ≫ p = q)
    (hEss : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      (mapHomotopyCategory (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s)).EssSurj)
    (H : X ⊗ Δ[1] ⟶ X) (hZero : SSet.ι₀ ≫ H = f.left.hom ≫ r) (hOne : SSet.ι₁ ≫ H = 𝟙 X)
    (hVertical : ∀ x : X _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)) :
    ∃ r' : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
      r'.left.hom = r := by
  have hPreserves (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCartesianEdge p e) :
      IsCartesianEdge q (e ≫ f.left.hom) := f.left.map_mem he
  have hR (e : (Δ[1] : SSet.{u}) ⟶ Y) (he : IsCartesianEdge q e) :
      IsCartesianEdge p (e ≫ r) :=
    isCartesianEdge_comp_of_cartesianLeftInverse hp hq
      (congrArg Hom.hom (Over.w f)) hr hPreserves hEss H hZero hOne hVertical he
  exact ⟨(naturalOverHomEquiv hq hp).symm ⟨Over.homMk r hr, hR⟩, rfl⟩

end MarkedSSet

end HigherToposTheory
