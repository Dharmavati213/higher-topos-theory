module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.CartesianOvercategories
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Cancelling a Cartesian first edge in a fiber

A Cartesian edge over a vertex is invertible in the actual vertex fiber.
For a triangle over a source-degenerate edge, its inverse triangle and the
degeneracy of the last edge form an inner horn with the original triangle.
The missing face lets ordinary Cartesian composition recover the last edge.
This is used in comparing vertical equivalences and Cartesian lifts in the
inverse construction of [HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem first_vertex :
    (stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide

private theorem coface_degenerate_base_three :
    stdSimplex.δ.{u} (3 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
      stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by decide

private theorem coface_two_first :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by decide

private theorem coface_two_long :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by decide

private theorem coface_two_last :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by decide

private theorem inverse_triangle_of_cartesian_vertical_edge
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {a : (Δ[1] : SSet.{u}) ⟶ X} (hFirst : IsCartesianEdge p a)
    (t : (Δ[0] : SSet.{u}) ⟶ S) (ha : a ≫ p = stdSimplex.σ 0 ≫ t) :
    ∃ (τ : (Δ[2] : SSet.{u}) ⟶ X) (v : (Δ[1] : SSet.{u}) ⟶ X),
      stdSimplex.δ 0 ≫ τ = a ∧ stdSimplex.δ 2 ≫ τ = v ∧
      stdSimplex.δ 1 ≫ τ = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a ∧
      IsCartesianEdge p v ∧ τ ≫ p = stdSimplex.σ 0 ≫ stdSimplex.σ 0 ≫ t := by
  let : InnerFibration p := hp.innerFibration
  let π := pullback.snd p t
  let e := pullback.lift a (stdSimplex.σ 0) ha
  let : (pullback p t).Quasicategory := quasicategory_of_innerFibration π
  let edge := Edge.mk' (SSet.yonedaEquiv e)
  have hE : IsCartesianEdge π (SSet.yonedaEquiv.symm edge.edge) := by
    change IsCartesianEdge (pullback.snd p t) (SSet.yonedaEquiv.symm edge.edge)
    rw [show edge.edge = SSet.yonedaEquiv e from Edge.mk'_edge _, Equiv.symm_apply_apply]
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p t) e
    rwa [show e ≫ pullback.fst p t = a from pullback.lift_fst _ _ _]
  obtain ⟨inv⟩ :=
    (LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
      π stdSimplex.isTerminalObj₀ edge).1 ((isCartesianEdge_iff_shared _ _).1 hE)
  let τ' : (Δ[2] : SSet.{u}) ⟶ pullback p t := SSet.yonedaEquiv.symm inv.invHomId.simplex
  let τ := τ' ≫ pullback.fst p t
  let v' := SSet.yonedaEquiv.symm inv.inv.edge
  let v := v' ≫ pullback.fst p t
  have hτLast : stdSimplex.δ 0 ≫ τ = a := by
    change stdSimplex.δ 0 ≫ (SSet.yonedaEquiv.symm inv.invHomId.simplex ≫ pullback.fst p t) = a
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, inv.invHomId.d₀]
    rw [show edge.edge = SSet.yonedaEquiv e from Edge.mk'_edge _, Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  have hτFirst : stdSimplex.δ 2 ≫ τ = v := by
    change stdSimplex.δ 2 ≫ (SSet.yonedaEquiv.symm inv.invHomId.simplex ≫ pullback.fst p t) = v
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, inv.invHomId.d₂]
  have hτLong : stdSimplex.δ 1 ≫ τ = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a := by
    have h' : stdSimplex.δ 1 ≫ τ' = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e := by
      change stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm inv.invHomId.simplex = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, inv.invHomId.d₁, Edge.id_edge]
      change SSet.yonedaEquiv.symm ((pullback p t).σ 0
        ((pullback p t).δ 0 (SSet.yonedaEquiv e))) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_σ_comp,
        Equiv.symm_apply_apply]
    have he : e ≫ pullback.fst p t = a := pullback.lift_fst _ _ _
    change stdSimplex.δ 1 ≫ τ' ≫ pullback.fst p t = _
    rw [← Category.assoc, h', Category.assoc, Category.assoc, he]
  have hv' : IsCartesianEdge π v' :=
    (isCartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
        π stdSimplex.isTerminalObj₀ inv.inv).2 ⟨inv.invStructInv⟩)
  have hv : IsCartesianEdge p v := by
    apply hp.isCartesianEdge_comp_of_comp_eq_const
      (F := pullback.fst p t) (G := t) (t := 𝟙 (Δ[0] : SSet.{u})) (pullback.condition) hv'
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hτBase : τ ≫ p = stdSimplex.σ 0 ≫ stdSimplex.σ 0 ≫ t := by
    change (τ' ≫ pullback.fst p t) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hPoint : τ' ≫ π = (stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1)) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact congrArg (· ≫ t) hPoint
  exact ⟨τ, v, hτLast, hτFirst, hτLong, hv, hτBase⟩

/-- In a Cartesian fibration, a triangle over the source degeneracy of its
last edge has Cartesian last edge if its first and long edges are Cartesian. -/
theorem IsCartesianFibration.isCartesianEdge_last_of_vertical_first_of_long
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hBase : σ ≫ p = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ σ ≫ p)
    (hFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ σ))
    (hLong : IsCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ 0 ≫ σ) := by
  let : InnerFibration p := hp.innerFibration
  let a := stdSimplex.δ 2 ≫ σ
  let b := stdSimplex.δ 0 ≫ σ
  let t : (Δ[0] : SSet.{u}) ⟶ S := stdSimplex.δ 1 ≫ b ≫ p
  have ha : a ≫ p = stdSimplex.σ 0 ≫ t := by
    change (stdSimplex.δ 2 ≫ σ) ≫ p = _
    rw [Category.assoc, hBase, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero]
    simp only [t, b, Category.assoc]
  obtain ⟨τ, v, hτLast, hτFirst, hτId, hv, hτBase⟩ :=
    inverse_triangle_of_cartesian_vertical_edge hp hFirst t ha
  have hτLong : stdSimplex.δ 1 ≫ τ = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ b := by
    simpa only [a, b, ← Category.assoc, first_vertex] using hτId
  let β := stdSimplex.σ 0 ≫ b
  have h₀₂ : stdSimplex.δ 2 ≫ β = stdSimplex.δ 1 ≫ τ := by
    change stdSimplex.δ 2 ≫ stdSimplex.σ 0 ≫ b = _
    rw [← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc, hτLong]
  have h₂₃ : stdSimplex.δ 0 ≫ σ = stdSimplex.δ 0 ≫ β := by
    change b = stdSimplex.δ 0 ≫ stdSimplex.σ 0 ≫ b
    rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  let top := horn₃₂.desc σ β τ h₀₂ hτLast.symm h₂₃
  let bot : (Δ[3] : SSet.{u}) ⟶ S := stdSimplex.σ 0 ≫ β ≫ p
  have hBot0 : stdSimplex.δ 0 ≫ bot = σ ≫ p := by
    change stdSimplex.δ 0 ≫ stdSimplex.σ 0 ≫ β ≫ p = _
    rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 4) ≫ stdSimplex.σ 0 = 𝟙 _ from by decide,
      Category.id_comp]
    exact hBase.symm
  have hBot1 : stdSimplex.δ 1 ≫ bot = β ≫ p := by
    change stdSimplex.δ 1 ≫ stdSimplex.σ 0 ≫ β ≫ p = _
    rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 4) ≫ stdSimplex.σ 0 = 𝟙 _ from by decide,
      Category.id_comp]
  have hBot3 : stdSimplex.δ 3 ≫ bot = τ ≫ p := by
    change stdSimplex.δ 3 ≫ stdSimplex.σ 0 ≫ β ≫ p = _
    rw [← Category.assoc, coface_degenerate_base_three, Category.assoc]
    change _ ≫ (stdSimplex.δ 2 ≫ stdSimplex.σ 0 ≫ b ≫ p) = _
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero, Category.assoc,
      hτBase]
  have sq : CommSq top (horn 3 (2 : Fin 4)).ι p bot := ⟨by
    apply horn.hom_ext'
    intro i hi
    fin_cases i
    · change horn₃₂.ι₀ ≫ (top ≫ p) = horn₃₂.ι₀ ≫ ((horn 3 2).ι ≫ bot)
      rw [← Category.assoc, show horn₃₂.ι₀ ≫ top = σ from horn₃₂.ι₀_desc ..,
        ← Category.assoc, horn.ι_ι, hBot0]
    · change horn₃₂.ι₁ ≫ (top ≫ p) = horn₃₂.ι₁ ≫ ((horn 3 2).ι ≫ bot)
      rw [← Category.assoc, show horn₃₂.ι₁ ≫ top = β from horn₃₂.ι₁_desc ..,
        ← Category.assoc, horn.ι_ι, hBot1]
    · exact (hi rfl).elim
    · change horn₃₂.ι₃ ≫ (top ≫ p) = horn₃₂.ι₃ ≫ ((horn 3 2).ι ≫ bot)
      rw [← Category.assoc, show horn₃₂.ι₃ ≫ top = τ from horn₃₂.ι₃_desc ..,
        ← Category.assoc, horn.ι_ι, hBot3]⟩
  have liftProperty := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions
    (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < Fin.last 3 by decide))
  obtain ⟨l⟩ := (liftProperty.sq_hasLift sq).exists_lift
  have hl0 : stdSimplex.δ 0 ≫ l.l = σ := by
    rw [← horn.ι_ι_assoc (2 : Fin 4) 0 (by decide), l.fac_left]
    exact horn₃₂.ι₀_desc ..
  have hl1 : stdSimplex.δ 1 ≫ l.l = β := by
    rw [← horn.ι_ι_assoc (2 : Fin 4) 1 (by decide), l.fac_left]
    exact horn₃₂.ι₁_desc ..
  have hl3 : stdSimplex.δ 3 ≫ l.l = τ := by
    rw [← horn.ι_ι_assoc (2 : Fin 4) 3 (by decide), l.fac_left]
    exact horn₃₂.ι₃_desc ..
  let triangle := stdSimplex.δ 2 ≫ l.l
  have hFirst' : stdSimplex.δ 2 ≫ triangle = v := by
    change stdSimplex.δ 2 ≫ stdSimplex.δ 2 ≫ l.l = _
    rw [← Category.assoc, coface_two_first, Category.assoc, hl3, hτFirst]
  have hLast' : stdSimplex.δ 0 ≫ triangle = stdSimplex.δ 1 ≫ σ := by
    change stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ l.l = _
    rw [← Category.assoc, coface_two_last, Category.assoc, hl0]
  have hLong' : stdSimplex.δ 1 ≫ triangle = b := by
    change stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ l.l = _
    rw [← Category.assoc, coface_two_long, Category.assoc, hl1, ← Category.assoc,
      stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  change IsCartesianEdge p b
  rw [← hLong']
  exact (hp.isCartesianEdge_first_iff_long triangle (hLast'.symm ▸ hLong)).1
    (hFirst'.symm ▸ hv)

end HigherToposTheory
