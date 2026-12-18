module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Recognizing the Cartesian marking from finite lifting tests

The proof of HTT Proposition 3.1.3.7(1) recovers the natural marking from the three horn
generators and an extra generator that marks equivalences in strict vertex fibers. Here we
isolate the recognition argument with that fiberwise condition as a hypothesis.
[April 9, 2017, printed pp. 158–159](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=176)
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- A marked map to `S♯` lifting against the three horn families of HTT Definition 3.1.1.1
is a Cartesian fibration. If it also marks the images of edges admitting inverse triangles
in the strict vertex fibers, its marked edges are precisely the Cartesian edges. This is the
recognition step in the proof of HTT Proposition 3.1.3.7(1). -/
theorem cartesianConditions_of_horn_lifts_of_marks_fiber_equivalences
    {X : MarkedSSet.{u}} {S : SSet.{u}} (p : X ⟶ sharp.obj S)
    (hinner : ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      HasLiftingProperty (flat.map Λ[n, i].ι) p)
    (hlast : ∀ n : ℕ, HasLiftingProperty (lastHornInclusion n) p)
    (hcomposition : HasLiftingProperty (markSubcomplexToSharp Λ[2, 1]) p)
    (hvertical : ∀ (s : (Δ[0] : SSet.{u}) ⟶ S)
      (e : (Δ[1] : SSet.{u}) ⟶ pullback p.hom s),
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct → e ≫ pullback.fst p.hom s ∈ X.marked) :
    IsCartesianFibration p.hom ∧ CartesianConditions p := by
  have hI := (innerFibration_iff_hasLiftingProperty_innerHorn p).2 hinner
  have hL := (hasLiftingProperty_lastHornInclusion_zero_iff p).1 (hlast 0)
  have hC := (forall_hasLiftingProperty_lastHornInclusion_succ_iff p).1 fun k ↦ hlast (k + 1)
  have hM := (hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p 1).1 hcomposition
  have hp : IsCartesianFibration p.hom := by
    refine ⟨hI, fun e y hy ↦ ?_⟩
    obtain ⟨lift, hmarked, htgt, hbase⟩ := hL y e trivial hy.symm
    exact ⟨lift, htgt, hbase, hC lift hmarked⟩
  refine ⟨hp, ⟨hI, fun e ↦ ⟨fun he ↦ ⟨trivial, hC e he⟩, ?_⟩, hL⟩⟩
  rintro ⟨_, he⟩
  obtain ⟨lift, hmarked, htgt, hbase⟩ :=
    hL (stdSimplex.δ 0 ≫ e) (e ≫ p.hom) trivial (Category.assoc _ _ _).symm
  have hlift := hC lift hmarked
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := exists_triangle_of_isCartesianEdge p.hom hlift htgt hbase
  have hfirst : IsCartesianEdge p.hom (stdSimplex.δ 2 ≫ τ) :=
    (hp.isCartesianEdge_first_iff_long τ (hτ₀ ▸ hlift)).2 (hτ₁ ▸ he)
  let s : (Δ[0] : SSet.{u}) ⟶ S := stdSimplex.δ 1 ≫ e ≫ p.hom
  have hfiber : (stdSimplex.δ 2 ≫ τ) ≫ p.hom = stdSimplex.σ 0 ≫ s := by
    rw [Category.assoc, hτp, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  let f : (Δ[1] : SSet.{u}) ⟶ pullback p.hom s := pullback.lift (stdSimplex.δ 2 ≫ τ)
    (stdSimplex.σ 0) hfiber
  have hproj : f ≫ pullback.fst p.hom s = stdSimplex.δ 2 ≫ τ := pullback.lift_fst _ _ _
  have pb := IsPullback.of_hasPullback p.hom s
  have hq : IsCartesianFibration (pullback.snd p.hom s) := isCartesianFibration_of_isPullback pb hp
  have : (pullback p.hom s).Quasicategory :=
    (quasicategory_iff_of_isTerminal (pullback.snd p.hom s) stdSimplex.isTerminalObj₀).2
      hq.innerFibration
  have hfc : IsCartesianEdge (pullback.snd p.hom s) f :=
    isCartesianEdge_of_isPullback pb f (hproj.symm ▸ hfirst)
  have hfinv : Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct := by
    apply (LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
      (pullback.snd p.hom s) stdSimplex.isTerminalObj₀ _).1
    rw [← isCartesianEdge_iff_shared]
    simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using hfc
  have hfmarked := hvertical s f hfinv
  rw [hproj] at hfmarked
  rw [← hτ₁]
  refine hM τ (fun j hj ↦ ?_) trivial
  fin_cases j
  · exact hτ₀.symm ▸ hmarked
  · exact (hj rfl).elim
  · exact hfmarked

end HigherToposTheory.MarkedSSet
