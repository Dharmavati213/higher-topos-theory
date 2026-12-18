module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

import HigherToposTheory.Chapter2.MinimalInnerFibrations

/-!
# The Cartesian homotopy inverse over the point

The dimension-zero step in the proof of HTT Proposition 3.1.3.5 (printed
p. 157) starts with a categorical equivalence. Its inverse and both
homotopies can be taken over the point, with Cartesian vertical edges.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet SSet.HomotopyCategory
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Over a terminal base, the hypothesis on the actual strict vertex fiber
in HTT Proposition 3.1.3.5 is equivalent to the categorical equivalence of the
original map. Both fiber projections are isomorphisms. -/
theorem isCategoricalEquivalence_strictFiberMap_iff_of_isTerminal {X Y S : SSet.{u}}
    (hS : IsTerminal S) (f : X ⟶ Y) (q : Y ⟶ S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    SimplicialMap.IsCategoricalEquivalence
      (pullback.map (f ≫ q) s q s f (𝟙 _) (𝟙 _) (by simp) (by simp)) ↔
      SimplicialMap.IsCategoricalEquivalence f := by
  let : IsIso s := isIso_of_isTerminal stdSimplex.isTerminalObj₀ hS s
  have hX := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst (f ≫ q) s)
  have hY := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst q s)
  constructor
  · intro h
    apply hX.of_precomp
    simpa only [pullback.map, pullback.lift_fst] using h.comp hY
  · intro h
    apply hY.of_postcomp
    rw [pullback.map, pullback.lift_fst]
    exact hX.comp h

private theorem isCartesianEdge_comp_of_isTerminal {A B S : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (hS : IsTerminal S) (p : A ⟶ S) (q : B ⟶ S)
    (g : A ⟶ B) (e : (Δ[1] : SSet.{u}) ⟶ A) (he : IsCartesianEdge p e) :
    IsCartesianEdge q (e ≫ g) := by
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : IsIso (homMk a) := (isCartesianEdge_iff_isIso_homMk_of_isTerminal p hS a).1
    (by simpa only [a, Edge.mk'_edge, Equiv.symm_apply_apply] using he)
  have hb : IsIso (homMk (a.map g)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso (mapHomotopyCategory g) _
  have h := (isCartesianEdge_iff_isIso_homMk_of_isTerminal q hS (a.map g)).2 hb
  simpa only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, a, Edge.mk'_edge,
    Equiv.symm_apply_apply] using h

private theorem exists_cartesianCylinder_of_naturallyEquivalent {A B S : SSet.{u}}
    [B.Quasicategory] (hS : IsTerminal S) (p : A ⟶ S) (q : B ⟶ S)
    {f g : A ⟶ B} (h : NaturallyEquivalent f g) :
    ∃ H : A ⊗ Δ[1] ⟶ B, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
      H ≫ q = fst _ _ ≫ p ∧
      ∀ a : A _⦋0⦌, IsCartesianEdge q (lift (SSet.const a) (𝟙 _) ≫ H) := by
  obtain ⟨H, h₀, h₁, hEdge⟩ := h
  refine ⟨H, h₀, h₁, hS.hom_ext _ _, fun a ↦ ?_⟩
  have hCart := (isCartesianEdge_iff_isIso_homMk_of_isTerminal q hS
    (Edge.mk' (cylinderEdge H a))).2 ((isIso_homMk_iff_nonempty_invStruct _).2 (hEdge a))
  simpa only [Edge.mk'_edge, cylinderEdge, Equiv.symm_apply_apply] using hCart

/-- The dimension-zero inverse data in the proof of HTT Proposition 3.1.3.5.
The displayed cylinders lie over the fixed base and every vertex cylinder
is Cartesian. The inverse itself preserves Cartesian edges. -/
theorem exists_cartesianHomotopyInverse_of_isTerminal {X Y S : SSet.{u}}
    (hS : IsTerminal S) (f : X ⟶ Y) (q : Y ⟶ S)
    (hX : IsCartesianFibration (f ≫ q)) (hY : IsCartesianFibration q)
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ r : Y ⟶ X, r ≫ f ≫ q = q ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ Y, IsCartesianEdge q e →
        IsCartesianEdge (f ≫ q) (e ≫ r)) ∧
      (∃ HX : X ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ HX = f ≫ r ∧ SSet.ι₁ ≫ HX = 𝟙 X ∧
        HX ≫ f ≫ q = fst _ _ ≫ f ≫ q ∧
        ∀ x : X _⦋0⦌, IsCartesianEdge (f ≫ q) (lift (SSet.const x) (𝟙 _) ≫ HX)) ∧
      (∃ HY : Y ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ HY = r ≫ f ∧ SSet.ι₁ ≫ HY = 𝟙 Y ∧
        HY ≫ q = fst _ _ ≫ q ∧
        ∀ y : Y _⦋0⦌, IsCartesianEdge q (lift (SSet.const y) (𝟙 _) ≫ HY)) := by
  let : X.Quasicategory := (quasicategory_iff_of_isTerminal _ hS).2 hX.innerFibration
  let : Y.Quasicategory := (quasicategory_iff_of_isTerminal _ hS).2 hY.innerFibration
  obtain ⟨r, hrX, hrY⟩ := (categoricalEquivalences_iff_exists_inverse f).1
    hf.categoricalEquivalences
  exact ⟨r, hS.hom_ext _ _, isCartesianEdge_comp_of_isTerminal hS q (f ≫ q) r,
    exists_cartesianCylinder_of_naturallyEquivalent hS (f ≫ q) (f ≫ q)
      (naturallyEquivalent_of_functionSpaceIsoClass_eq hrX),
    exists_cartesianCylinder_of_naturallyEquivalent hS q q
      (naturallyEquivalent_of_functionSpaceIsoClass_eq hrY)⟩

end HigherToposTheory
