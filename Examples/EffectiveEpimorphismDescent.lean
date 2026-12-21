module

import HigherToposTheory.Chapter6.EffectiveEpimorphismDescent
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

/-! Descent for a moving cover of the two-object codiscrete groupoid.
The four corners alternate between the two objects, so each side of the
original square has distinct endpoints. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev G : SSet.{0} := nerve (Codiscrete Bool)
private abbrev I : SSet.{0} := Δ[1]
private abbrev vertex (i : Fin 2) : I _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i

private theorem trivialG : trivialKanFibrations (terminal.from G) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact SSet.rlp_terminal_from_nerveCodiscrete Bool

private theorem extendAlongMono {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (q : A ⟶ G) :
    ∃ q' : B ⟶ G, i ≫ q' = q := by
  have hlift := (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialG) i (show Mono i from inferInstance)
  have sq : CommSq q i (terminal.from G) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  let h := hlift.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩

private theorem extends_op {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (q : A ⟶ G.op) :
    ∃ q' : B ⟶ G.op, i ≫ q' = q := by
  let : SSet.opFunctor.{0}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let e := SSet.opFunctorCompOpFunctorIso.app G
  obtain ⟨q', h⟩ := extendAlongMono (SSet.opFunctor.map i) (SSet.opFunctor.map q ≫ e.hom)
  refine ⟨SSet.opFunctor.preimage (q' ≫ e.inv), ?_⟩
  apply SSet.opFunctor.map_injective
  rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, h, Category.assoc, e.hom_inv_id]
  exact Category.comp_id _

private theorem trivialToTerminal {X : SSet.{0}}
    (hext : ∀ {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (q : A ⟶ X), ∃ q', i ≫ q' = q) :
    trivialKanFibrations (terminal.from X) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  refine ⟨fun {q _} _ ↦ ?_⟩
  let : Mono i := hi
  obtain ⟨q', hq'⟩ := hext i q
  exact ⟨⟨{ l := q', fac_left := hq', fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

private theorem allCocones {K X : SSet.{0}} (h : trivialKanFibrations (terminal.from X))
    (q : simplicialRightCone K ⟶ X) : IsColimitDiagram q :=
  (isRelativeColimitDiagram_terminal_iff q).1 (isRelativeColimitDiagram_of_trivialKanFibrations h q)

private theorem allCones {K : SSet.{0}} (q : simplicialLeftCone K ⟶ G) : IsLimitDiagram q :=
  (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (allCocones (trivialToTerminal @extends_op) _)

private abbrev cechIndex := (simplexCategoryNerve.{0}).op

private theorem cechColimits (d : cechIndex ⟶ G) : ∃ c, IsInfinityColimit d c := by
  let K := cechIndex
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{0})) := mono_rightConeInclusion K
  obtain ⟨q, hq⟩ := extendAlongMono (simplicialJoinInl K Δ[0]) d
  let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
  dsimp only [c]
  rw [Equiv.apply_symm_apply]
  exact allCocones trivialG q

private theorem universality : HasUniversalColimitsOfShape cechIndex G := by
  have hp : IsCartesianFibration (arrowEndpoint G 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 (fun d ↦ by
      let : Mono (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})) :=
        (isPullback_simplicialJoinInr_color _ _).mono_fst_of_mono
      obtain ⟨q, hq⟩ := extendAlongMono (simplicialJoinInr Δ[0] _) d
      let c := (simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩
      refine ⟨c, (isInfinityLimit_iff_isLimitDiagram d c).2 ?_⟩
      dsimp only [c]
      rw [Equiv.apply_symm_apply]
      exact allCones q)
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hp cechColimits).2
    (fun α _ _ ↦ allCocones trivialG (α ≫ arrowEndpoint G 0))

private def squareDiagram : I ⊗ I ⟶ G :=
  (SSet.codiscreteNerveHomEquivVertices (I ⊗ I) Bool).symm
    (fun p ↦ ⟨decide (p.1 = p.2)⟩)

private def square : I ⟶ (ihom I).obj G := curry squareDiagram

private abbrev cover := square ≫ arrowEndpoint G 1

private theorem squareCorner (i j : Fin 2) :
    Codiscrete.equivFun ((square ≫ arrowEndpoint G i).app (op ⦋0⦌) (vertex j)) 0 =
      decide (i = j) := by
  have e : square ≫ arrowEndpoint G i = leftCylinderEndpoint i I ≫ squareDiagram :=
    curry_arrowEndpoint i squareDiagram
  rw [e]
  change (SSet.codiscreteNerveHomEquivVertices (I ⊗ I) Bool squareDiagram
    (vertex i, vertex j)).as = _
  rw [squareDiagram, Equiv.apply_symm_apply]
  simp only [Equiv.apply_eq_iff_eq]

private theorem coverEffective : HasEffectiveCechNerve cover := by
  obtain ⟨q, hq⟩ := extendAlongMono cechDegreeZeroInclusion cover
  let V := (augmentedSimplicialObjectConeEquiv G).symm q
  have hV : augmentedSimplicialObjectConeEquiv G V = q :=
    (augmentedSimplicialObjectConeEquiv G).apply_symm_apply q
  refine ⟨V, fun _ ↦ allCones _, ⟨rfl, ?_⟩, ?_⟩
  · rw [hV]
    exact allCocones trivialG q
  · change cechDegreeZeroInclusion ≫ augmentedSimplicialObjectConeEquiv G V = cover
    rwa [hV]

private theorem verticalIsIso (j : Fin 2) :
    IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge (square.app (op ⦋0⦌) (vertex j)))) := by
  let : G.KanComplex := fibration_of_trivialKanFibrations trivialG
  exact (homotopyCategory_isGroupoid_of_kanComplex (X := G)).all_isIso _

example :
    cover.app (op ⦋0⦌) (vertex 0) ≠ cover.app (op ⦋0⦌) (vertex 1) ∧
      (square ≫ arrowEndpoint G 0).app (op ⦋0⦌) (vertex 1) ≠
        cover.app (op ⦋0⦌) (vertex 1) ∧
      IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge (square.app (op ⦋0⦌) (vertex 1)))) := by
  constructor
  · intro h
    have he := congrArg (fun a : G _⦋0⦌ ↦ Codiscrete.equivFun a 0) h
    rw [squareCorner 1 0, squareCorner 1 1] at he
    contradiction
  constructor
  · intro h
    have he := congrArg (fun a : G _⦋0⦌ ↦ Codiscrete.equivFun a 0) h
    rw [squareCorner 0 1, squareCorner 1 1] at he
    contradiction
  · exact isIso_of_effectiveEpimorphism_pullback universality cechColimits square
      (allCones (arrowCoherentSquare square)) coverEffective (verticalIsIso 0)

end

end HigherToposTheory.Examples
