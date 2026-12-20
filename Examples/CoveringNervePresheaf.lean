module

import HigherToposTheory.Chapter7.CoveringNervePresheaf
import Mathlib.Topology.Sets.Opens

/-!
# Worked Examples and Negative Controls for HTT §7.1.3 (`CoveringNervePresheaf`)

Concrete instantiations of the covering nerve simplicial presheaf `N_U`, its projective
cofibrancy, sieve weak equivalence, and evaluation `F(U) = Map_A(N_U, F)` on topological open
posets and finite lattices, together with negative controls illustrating Remarks `7.1.3.3`–`7.1.3.4`
and the lower-set (sieve) hypothesis of Corollary `7.1.3.9`.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples

section TopologicalOpens

/-- The open-set poset of discrete `Bool` is a `SemilatticeInf` (in fact a `CompleteLattice`). -/
private abbrev BoolOpens : Type := Opens Bool

private def openFalse : BoolOpens := ⟨{false}, isOpen_discrete _⟩
private def openTrue : BoolOpens := ⟨{true}, isOpen_discrete _⟩

private def coverTwo (i : Fin 2) : BoolOpens :=
  if i = 0 then openTrue else openFalse

private def coverOne (_ : Fin 1) : BoolOpens := openTrue

private def finOneToTwo : Fin 1 ↪o Fin 2 where
  toFun _ := 0
  inj' := fun a b _ ↦ Subsingleton.elim a b
  map_rel_iff' := by intro a b; simp [Subsingleton.elim a b]

/-- **Example 7.1.3.5**: empty cover over `Opens Bool` yields an initial simplicial presheaf. -/
noncomputable example :
    IsInitial (coveringNervePresheaf (fun a : PEmpty.{1} ↦ (a.elim : BoolOpens))) :=
  coveringNervePresheaf_isInitial_of_isEmpty _

/-- **Example 7.1.3.6**: singleton cover `{openTrue}` over `Opens Bool` is isomorphic to the
representable characteristic presheaf `χ_{openTrue}`. -/
noncomputable example :
    coveringNervePresheaf (fun _ : PUnit.{1} ↦ openTrue) ≅
      representableSimplicialPresheaf openTrue :=
  coveringNervePresheaf_punit_iso openTrue

/-- **Proposition 7.1.3.7**: the inclusion `N_{coverOne} ⟶ N_{coverTwo}` over `Opens Bool` is a
projective cofibration in the Kan–Quillen model structure. -/
example :
    letI := simplicialKanQuillenModel.{0}
    projectiveCofibrations BoolOpensᵒᵖ SSet.{0}
      (coveringNervePresheaf_map (s := coverOne) (s' := coverTwo) finOneToTwo.toOrderHom
        (fun _ ↦ rfl)) :=
  projectiveCofibration_coveringNervePresheaf_map (s := coverOne) (s' := coverTwo) finOneToTwo
    (fun _ ↦ rfl)

/-- **Corollary 7.1.3.8**: `N_{coverTwo}` over `Opens Bool` is projectively cofibrant. -/
example {I : BoolOpensᵒᵖ ⥤ SSet.{0}} (hI : IsInitial I) :
    letI := simplicialKanQuillenModel.{0}
    projectiveCofibrations BoolOpensᵒᵖ SSet.{0} (hI.to (coveringNervePresheaf coverTwo)) :=
  projectiveCofibrant_coveringNervePresheaf coverTwo hI

/-- **Notation 7.1.3.10 & Remark 7.1.3.11**: contravariant restriction `F(coverTwo) ⟶ F(coverOne)`
and singleton evaluation isomorphism `F({openTrue}) ≅ F(openTrue)`. -/
noncomputable example (F : BoolOpensᵒᵖ ⥤ SSet.{0}) :
    coveringNerveEval F coverTwo ⟶ coveringNerveEval F coverOne :=
  coveringNerveEval_map F (s := coverOne) (s' := coverTwo) finOneToTwo.toOrderHom
    (fun _ ↦ rfl)

noncomputable example (F : BoolOpensᵒᵖ ⥤ SSet.{0}) :
    coveringNerveEval F (fun _ : PUnit.{1} ↦ openTrue) ≅ F.obj (op openTrue) :=
  coveringNerveEval_punit_iso F openTrue

end TopologicalOpens

section SieveAndControls

/-- Principal sieve `{0} ⊆ Fin 2`. -/
private def bottomSieve : Set (Fin 2) := Set.Iic (0 : Fin 2)

private theorem isLowerSet_bottomSieve : IsLowerSet bottomSieve :=
  fun _ _ hle hmem ↦ hle.trans hmem

/-- **Corollary 7.1.3.9**: for the sieve `bottomSieve ⊆ Fin 2`, `coveringNerveToSieve` is the
unique morphism `N_𝒮 ⟶ χ_𝒮` and is a pointwise weak equivalence. -/
example :
    letI := simplicialKanQuillenModel.{0}
    diagramWeakEquivalences (Fin 2)ᵒᵖ SSet.{0}
      (coveringNerveToSieve bottomSieve isLowerSet_bottomSieve) :=
  diagramWeakEquivalence_coveringNerveToSieve bottomSieve isLowerSet_bottomSieve

example (f : coveringNervePresheaf (Subtype.val : bottomSieve → Fin 2) ⟶
    sieveSimplicialPresheaf bottomSieve isLowerSet_bottomSieve) :
    f = coveringNerveToSieve bottomSieve isLowerSet_bottomSieve :=
  coveringNerveToSieve_unique bottomSieve isLowerSet_bottomSieve f

/-- **Remarks 7.1.3.3 & 7.1.3.4 (non-monotone `s` and dependence on the linear ordering)**:
`sDec : Fin 2 → Fin 2` reverses the partial order on `B = Fin 2` (`0 ↦ 1, 1 ↦ 0`), witnessing that
the linear order on `U` is independent of the partial order on `B`. At `V = 0`, the unique
nondegenerate 1-simplex `(0, 1)` of `N_{sDec}(0)` has vertices `(sDec 0, sDec 1) = (1, 0)`,
opposite to the identity ordering `sInc = id` where `(sInc 0, sInc 1) = (0, 1)`. -/
private def sDec (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

example : ¬ Monotone sDec := by
  intro h
  have hle : sDec 0 ≤ sDec 1 := h (show (0 : Fin 2) ≤ 1 by decide)
  exact absurd hle (by decide)

example :
    let α : Fin 2 →o { u : Fin 2 // (0 : Fin 2) ≤ sDec u } :=
      ⟨fun i ↦ ⟨i, Fin.zero_le _⟩, fun _ _ h ↦ h⟩
    let x : ((coveringNervePresheaf sDec).obj (op (0 : Fin 2))).obj (op ⦋1⦌) :=
      (orderedSimplexEquiv ⦋1⦌).symm α
    sDec (orderedSimplexEquiv ⦋1⦌
        (((coveringNerveSubConstant sDec).app (op (0 : Fin 2))).app (op ⦋1⦌) x) 0) = 1 ∧
    sDec (orderedSimplexEquiv ⦋1⦌
        (((coveringNerveSubConstant sDec).app (op (0 : Fin 2))).app (op ⦋1⦌) x) 1) = 0 := by
  exact ⟨rfl, rfl⟩

/-- **Negative control on Corollary 7.1.3.9 (sieve / lower-set hypothesis is essential)**:
for the non-sieve `S = {1} ⊆ Fin 2` (which fails `IsLowerSet` because `0 ≤ 1` yet `0 ∉ S`),
the fiber `N_S(0)` is nonempty (containing the vertex `1`), whereas `0 ∉ S` so the indicator
of `S` at `0` is empty; hence `N_S` cannot agree with (or even map to) the indicator of `S`. -/
example :
    let S : Set (Fin 2) := {1}
    ¬ IsLowerSet S ∧
      Nonempty (((coveringNervePresheaf (Subtype.val : S → Fin 2)).obj (op (0 : Fin 2))).obj (op ⦋0⦌)) ∧
      (0 : Fin 2) ∉ S := by
  refine ⟨?_, ?_, by decide⟩
  · intro hLower
    have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) :=
      hLower (show (0 : Fin 2) ≤ 1 by decide) rfl
    exact absurd h0 (by decide)
  · exact ⟨(orderedSimplexEquiv ⦋0⦌).symm
      ⟨fun _ ↦ ⟨⟨1, rfl⟩, Fin.zero_le _⟩, fun _ _ _ ↦ le_rfl⟩⟩

end SieveAndControls

end HigherToposTheory.Examples
