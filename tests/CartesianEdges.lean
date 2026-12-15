import HigherToposTheory
import LeanFormalizations.Quasicategories.CartesianFibrations
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-! Cartesian edges of HTT Definition 2.4.1.1 through the public import. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CartesianEdgesTests
noncomputable section

-- The arrow comparison holds for an arbitrary restriction and ambient map.
example {A B X S : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    Arrow.mk (simplicialOvercategoryRelativeComparison k p q) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparison k p q) :=
  simplicialOvercategoryRelativeComparisonIsoShared k p q

example {A B X S : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    (simplicialOvercategoryRelativeComparisonIsoShared k p q).hom.left =
        (simplicialOvercategoryIsoShared p).hom ∧
      (simplicialOvercategoryRelativeComparisonIsoShared k p q).hom.right ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (k ≫ p)).hom ∧
      (simplicialOvercategoryRelativeComparisonIsoShared k p q).hom.right ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ (simplicialOvercategoryIsoShared (p ≫ q)).hom :=
  ⟨simplicialOvercategoryRelativeComparisonIsoShared_hom_left k p q,
    simplicialOvercategoryRelativeComparisonIsoShared_hom_right_fst k p q,
    simplicialOvercategoryRelativeComparisonIsoShared_hom_right_snd k p q⟩

-- The Book predicate is boundary lifting for the comparison at `δ 0`.
example {X S : SSet.{u}} (p : X ⟶ S) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p f ↔ ∀ n : ℕ, HasLiftingProperty (boundary n).ι
      (simplicialOvercategoryRelativeComparison (stdSimplex.δ (0 : Fin 2)) f p) :=
  trivialKanFibrations_iff _

-- `δ 0` restricts an edge to its target vertex, so the comparison is at `y`.
example {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm f.edge) = y := by
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.tgt_eq]

-- The source-facing predicate requires an inner fibration.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPCartesianEdge p f ↔ LeanFormalizations.Quasicategories.IsCartesianEdge p f :=
  isPCartesianEdge_iff_shared p f

/-! Every edge is Cartesian along an isomorphism. -/

example {X S : SSet.{u}} (p : X ⟶ S) [IsIso p] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p f :=
  (isCartesianEdge_iff_shared p f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations p
      (rlp_of_isIso _ p) f)

example {X S : SSet.{u}} (p : X ⟶ S) [IsIso p] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    let : InnerFibration p := ⟨innerFibrations.of_isIso p⟩
    IsPCartesianEdge p f :=
  (isCartesianEdge_iff_shared p f).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations p
      (rlp_of_isIso _ p) f)

/-! Cartesian edges of `Δ[1] ⟶ Δ[0]` are the invertible edges. -/

local instance : Quasicategory (Δ[1] : SSet.{u}) := by
  let e := stdSimplex.isoNerve.{u} 1
  constructor
  intro n i f hi hn
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

private abbrev toPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

-- Both degenerate edges are Cartesian.
example (i : Fin 2) :
    IsPCartesianEdge toPoint.{u} (yonedaEquiv.symm (Edge.id (vertex.{u} i)).edge) :=
  (isCartesianEdge_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
      _ stdSimplex.isTerminalObj₀ _).2 ⟨Edge.InvStruct.invStructId _⟩)

private theorem noDescendingEdge {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (ha : a 0 = 1) (hb : b 0 = 0) : False := by
  have hs : e.edge 0 = 1 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.src_eq).trans ha
  have ht : e.edge 1 = 0 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.tgt_eq).trans hb
  have le : e.edge 0 ≤ e.edge 1 := stdSimplex.monotone_apply e.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

-- The nondegenerate edge `0 → 1` is not Cartesian: it has no inverse.
example : ¬ IsPCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf] at h
  obtain ⟨I⟩ := (LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
    _ stdSimplex.isTerminalObj₀ f).1 ((isCartesianEdge_iff_shared _ _).1 h)
  exact noDescendingEdge I.inv rfl rfl

#print axioms simplicialOvercategoryRelativeComparisonIsoShared
#print axioms isCartesianEdge_iff_shared
#print axioms isPCartesianEdge_iff_shared

end

end CartesianEdgesTests
