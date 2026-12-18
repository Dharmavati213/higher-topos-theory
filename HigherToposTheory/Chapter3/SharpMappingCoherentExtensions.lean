module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Coherent extensions of marked slice mapping-space edges

For a naturally marked Cartesian target, a sharp mapping-space edge
extends to the walking coherent isomorphism with its forward edge fixed.
Conversely, such a coherent extension factors through the equivalence
core. This supplies the coherent interval in HTT Proposition 3.1.3.5.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- An edge in the flat slice mapping object has a sharp lift exactly when
it extends along the forward edge of the walking coherent isomorphism. -/
theorem exists_sharpMapOverEdge_iff_exists_coherentExtension
    (A : MarkedSSetOver S) {Y : SSet.{u}} {q : Y ⟶ S} (hq : IsCartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ (flatMapOver A (Over.mk (naturalHom q hq)) : SSet.{u})) :
    (∃ e' : (Δ[1] : SSet.{u}) ⟶ (sharpMapOver A (Over.mk (naturalHom q hq)) : SSet.{u}),
      e' ≫ (sharpMapOver A (Over.mk (naturalHom q hq))).ι = e) ↔
    ∃ H : coherentIso.{u} ⟶ (flatMapOver A (Over.mk (naturalHom q hq)) : SSet.{u}),
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ H = e := by
  let B : MarkedSSetOver S := Over.mk (naturalHom q hq)
  let K := sharpMapOver A B
  let forward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
    SSet.yonedaEquiv.symm coherentIso.hom.edge
  have hB : markedAnodyne.rlp B.hom := rlp_markedAnodyne_naturalHom hq
  change (∃ e' : (Δ[1] : SSet.{u}) ⟶ (K : SSet.{u}), e' ≫ K.ι = e) ↔
    ∃ H : coherentIso.{u} ⟶ (flatMapOver A B : SSet.{u}), forward ≫ H = e
  constructor
  · rintro ⟨e', he'⟩
    let : (K : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver A hB).1
    let : HasLiftingProperty forward (terminal.from (K : SSet.{u})) :=
      anodyneExtensions_coherentIso_forwardEdge _ (by
        rw [← HomotopicalAlgebra.fibration_iff]
        infer_instance)
    let sq : CommSq e' forward (terminal.from (K : SSet.{u})) (terminal.from coherentIso) :=
      ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift ≫ K.ι, by rw [← Category.assoc, sq.fac_left, he']⟩
  · rintro ⟨H, hH⟩
    let : coherentIso.{u}.KanComplex :=
      (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
    have hr : Subcomplex.range H ≤ K := by
      change Subcomplex.range H ≤ sharpMapOver A B
      rw [sharpMapOver_eq_equivalenceCore A hB]
      exact range_le_equivalenceCore_of_kanComplex H
    exact ⟨forward ≫ Subcomplex.lift H hr, by
      rw [Category.assoc, Subcomplex.lift_ι, hH]⟩

/-- The coherent extension of a sharp edge also meets both prescribed endpoints
of the corresponding flat edge. -/
theorem exists_coherentExtension_of_sharpMapOverEdge
    (A : MarkedSSetOver S) {Y : SSet.{u}} {q : Y ⟶ S} (hq : IsCartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ (sharpMapOver A (Over.mk (naturalHom q hq)) : SSet.{u})) :
    ∃ H : coherentIso.{u} ⟶ (flatMapOver A (Over.mk (naturalHom q hq)) : SSet.{u}),
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ H =
        e ≫ (sharpMapOver A (Over.mk (naturalHom q hq))).ι ∧
      (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ H =
        stdSimplex.δ (1 : Fin 2) ≫ e ≫ (sharpMapOver A (Over.mk (naturalHom q hq))).ι ∧
      (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ H =
        stdSimplex.δ (0 : Fin 2) ≫ e ≫ (sharpMapOver A (Over.mk (naturalHom q hq))).ι := by
  obtain ⟨H, hH⟩ := (exists_sharpMapOverEdge_iff_exists_coherentExtension A hq _).1 ⟨e, rfl⟩
  refine ⟨H, hH, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_symm_zero, ← coherentIso.hom.src_eq,
      ← stdSimplex.δ_comp_yonedaEquiv_symm, Category.assoc, hH]
  · rw [← SSet.yonedaEquiv_symm_zero, ← coherentIso.hom.tgt_eq,
      ← stdSimplex.δ_comp_yonedaEquiv_symm, Category.assoc, hH]

end HigherToposTheory.MarkedSSet
