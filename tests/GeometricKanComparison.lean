import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory

/-!
Probes for the comparison of geometric weak equivalences with the maps
inverted by Kan replacement. Run with
`lake env lean -DwarningAsError=true tests/GeometricKanComparison.lean`
after building the Book.
-/

open CategoryTheory Limits SSet Opposite MorphismProperty HomotopicalAlgebra
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace GeometricKanComparisonTests
noncomputable section

/-! ### Kan fibrations between Kan complexes -/

-- The cubical boundaries and the simplex boundaries lift against the fibration.
example {K L : SSet.{u}} [K.KanComplex] [L.KanComplex] (q : K ⟶ L) [Fibration q]
    (hq : simplicialGeometricWeakEquivalences q) (d n : ℕ) :
    HasLiftingProperty (simplicialCubeBoundary d).ι q ∧ HasLiftingProperty (boundary n).ι q :=
  ⟨rlp_monomorphisms_of_simplicialGeometricWeakEquivalences q hq _ (monomorphisms.infer_property _),
    rlp_monomorphisms_of_simplicialGeometricWeakEquivalences q hq _ (monomorphisms.infer_property _)⟩

-- Such a fibration is a simplicial homotopy equivalence.
example {K L : SSet.{u}} [K.KanComplex] [L.KanComplex] (q : K ⟶ L) [Fibration q]
    (hq : simplicialGeometricWeakEquivalences q) : HasSimplicialHomotopyInverse q :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms q
    (rlp_monomorphisms_of_simplicialGeometricWeakEquivalences q hq)

/-! ### A non-Kan source -/

/-- The standard 1-simplex is not a Kan complex: its nondegenerate edge has no inverse. -/
theorem not_kanComplex_stdSimplex_one : ¬ (Δ[1] : SSet.{u}).KanComplex := by
  intro h
  let Q := nerve (ULift.{u} (Fin 2))
  have : Q.KanComplex := isFibrant_of_fibration (stdSimplex.isoNerve.{u} 1).inv
  let e := nerve.edgeMk (homOfLE (show (ULift.up 0 : ULift.{u} (Fin 2)) ≤ ULift.up 1 by decide))
  have hm : e.edge ∈ (equivalenceCore Q).obj (op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 Q) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (ULift.up_le.mp (leOfHom (nerve.homEquiv ei.inv)))

/-- The collapse of the 1-simplex. -/
abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

-- Its realization is a weak homotopy equivalence, so it is inverted, though
-- its source is not Kan.
example : ¬ (Δ[1] : SSet.{u}).KanComplex ∧ IsIso (toKanHomotopyCategory.map collapse.{u}) :=
  ⟨not_kanComplex_stdSimplex_one,
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_stdSimplex _)⟩

/-! ### A map that is neither mono nor epi -/

/-- The constant map from the 1-simplex to the initial vertex of the 2-simplex. -/
abbrev constZero : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.const _ _ 0)

private theorem constZero_not_mono : ¬ Mono constZero.{u} := by
  intro _
  have h : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ constZero.{u} =
      stdSimplex.map (SimplexCategory.δ 1) ≫ constZero := by
    simp only [← Functor.map_comp]
    rfl
  have h' := stdSimplex.{u}.map_injective ((cancel_mono _).mp h)
  have := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) h'
  exact absurd this (by decide)

/-- The degeneracy of the 2-simplex collapsing its last edge. -/
private def lastCollapse : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by decide⟩

private theorem constZero_not_epi : ¬ Epi constZero.{u} := by
  intro _
  have h : constZero.{u} ≫ stdSimplex.map (SimplexCategory.const _ ⦋1⦌ 0) =
      constZero ≫ stdSimplex.map lastCollapse := by
    simp only [← Functor.map_comp]
    rfl
  have h' := stdSimplex.{u}.map_injective ((cancel_epi _).mp h)
  have := congrArg (fun f : ⦋2⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 1) h'
  exact absurd this (by decide)

example : ¬ Mono constZero.{u} ∧ ¬ Epi constZero.{u} ∧
    simplicialGeometricWeakEquivalences constZero.{u} ∧
    IsIso (toKanHomotopyCategory.map constZero.{u}) :=
  ⟨constZero_not_mono, constZero_not_epi, simplicialGeometricWeakEquivalences_stdSimplex _,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_stdSimplex _)⟩

/-! ### The equivalence and the localization -/

example {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialGeometricWeakEquivalences f ↔ IsIso (toKanHomotopyCategory.map f) :=
  simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f

example : simplicialGeometricWeakEquivalences.{u} =
    (isomorphisms KanHomotopyCategory.{u}).inverseImage toKanHomotopyCategory :=
  simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms

example : toKanHomotopyCategory.{u}.IsLocalization simplicialGeometricWeakEquivalences :=
  inferInstance

-- Book results stated for an arbitrary geometric localization apply to Kan replacement.
example {X Y : SSet.{u}} (f : X ⟶ Y) (h : IsIso (toKanHomotopyCategory.map f)) :
    Function.Bijective (mapπ₀ f) :=
  bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory f h

end
end GeometricKanComparisonTests
