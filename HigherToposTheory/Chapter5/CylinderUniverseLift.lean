module

public import HigherToposTheory.Chapter5.LeftKanExtensionComparison
public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.HomotopyReflection
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.ArrowPullbacks

/-!
# Transformations and the universe lift

A cylinder `H : X × Δ¹ ⟶ Y` is a transformation between functors of ∞-categories. We lift it to a
larger universe, together with its ends and its edges at the objects of `X`
(`exists_liftCylinder`). We also record that a transformation `H` between functors which carry an
edge `e` to equivalences is an equivalence at the source of `e` exactly when it is one at the
target (`isIsoAt_source_iff_target`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

open LeftKanExtensionComparison

set_option backward.isDefEq.respectTransparency false

/-- The universe lift of a cylinder. Its ends and its edges are the lifts of the original ones. -/
theorem exists_liftCylinder {X Y : SSet.{u}} (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    ∃ H' : (SSet.uliftFunctor.{v, u}).obj X ⊗ (Δ[1] : SSet.{max u v}) ⟶
        (SSet.uliftFunctor.{v, u}).obj Y,
      ι₀ ≫ H' = (SSet.uliftFunctor.{v, u}).map (ι₀ ≫ H) ∧
        ι₁ ≫ H' = (SSet.uliftFunctor.{v, u}).map (ι₁ ≫ H) ∧
          ∀ x : X _⦋0⦌, lift (SSet.const (ULift.up x)) (𝟙 (Δ[1] : SSet.{max u v})) ≫ H' =
            uliftStdMapEquiv.{u, v} ⦋1⦌ Y (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := by
  let U := SSet.uliftFunctor.{v, u}
  let c : U.obj X ⊗ (Δ[1] : SSet.{max u v}) ⟶ U.obj (X ⊗ (Δ[1] : SSet.{u})) :=
    (U.obj X ◁ (uliftStdIso.{u, v} ⦋1⦌).inv) ≫ Functor.LaxMonoidal.μ U X (Δ[1] : SSet.{u})
  have hext {T : SSet.{max u v}} {a b : T ⟶ U.obj (X ⊗ (Δ[1] : SSet.{u}))}
      (h₁ : a ≫ U.map (fst _ _) = b ≫ U.map (fst _ _))
      (h₂ : a ≫ U.map (snd _ _) = b ≫ U.map (snd _ _)) : a = b := by
    ext n x
    have h₁' := congrArg ULift.down (ConcreteCategory.congr_hom (congr_app h₁ n) x)
    have h₂' := congrArg ULift.down (ConcreteCategory.congr_hom (congr_app h₂ n) x)
    exact ULift.down_injective (Prod.ext h₁' h₂')
  have hc₁ : c ≫ U.map (fst _ _) = fst _ _ := by
    rw [Category.assoc, Functor.Monoidal.μ_fst, whiskerLeft_fst]
  have hc₂ : c ≫ U.map (snd _ _) = snd _ _ ≫ (uliftStdIso.{u, v} ⦋1⦌).inv := by
    rw [Category.assoc, Functor.Monoidal.μ_snd, whiskerLeft_snd]
  have hι₀ : ι₀ ≫ c = U.map ι₀ := by
    apply hext
    · rw [Category.assoc, hc₁, ← Functor.map_comp]
      simp [SSet.ι₀]
    · rw [Category.assoc, hc₂, ← Functor.map_comp]
      simp only [SSet.ι₀, lift_snd, lift_snd_assoc]
      rfl
  have hι₁ : ι₁ ≫ c = U.map ι₁ := by
    apply hext
    · rw [Category.assoc, hc₁, ← Functor.map_comp]
      simp [SSet.ι₁]
    · rw [Category.assoc, hc₂, ← Functor.map_comp]
      simp only [SSet.ι₁, lift_snd, lift_snd_assoc]
      rfl
  have he (x : X _⦋0⦌) : lift (SSet.const (ULift.up x)) (𝟙 (Δ[1] : SSet.{max u v})) ≫ c =
      (uliftStdIso.{u, v} ⦋1⦌).inv ≫ U.map (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))) := by
    apply hext
    · rw [Category.assoc, hc₁, Category.assoc, ← Functor.map_comp, lift_fst, lift_fst]
      rfl
    · rw [Category.assoc, hc₂, Category.assoc, ← Functor.map_comp, lift_snd, lift_snd_assoc]
      rfl
  refine ⟨c ≫ U.map H, ?_, ?_, fun x ↦ ?_⟩
  · rw [← Category.assoc, hι₀, ← Functor.map_comp]
  · rw [← Category.assoc, hι₁, ← Functor.map_comp]
  · rw [← Category.assoc, he, uliftStdMapEquiv_apply, Functor.map_comp, Category.assoc]

private theorem squareTriangle_face :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ∧
      stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 1 =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ∧
      stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ∧
      stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro j
    fin_cases j <;> rfl

/-- Let `H` be a transformation between functors which both carry the edge `e` to an equivalence.
Then `H` is an equivalence at the source of `e` exactly when it is one at the target. -/
theorem isIsoAt_source_iff_target {X Y : SSet.{u}} [Y.Quasicategory]
    {H : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (h₀ : IsEquivalenceEdge (e ≫ ι₀ ≫ H)) (h₁ : IsEquivalenceEdge (e ≫ ι₁ ≫ H)) :
    IsIsoAt H (edgeSource e) ↔ IsIsoAt H (edgeTarget e) := by
  obtain ⟨sq, hsq⟩ : ∃ sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Y, e ▷ _ ≫ H = sq := ⟨_, rfl⟩
  have hs (x : (Δ[1] : SSet.{u}) _⦋0⦌) : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ sq =
      lift (SSet.const (e.app (op ⦋0⦌) x)) (𝟙 (Δ[1] : SSet.{u})) ≫ H := by
    rw [← hsq, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  have h₀' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq =
      e ≫ ι₀ ≫ H := by
    rw [← hsq, ← Category.assoc, lift_whiskerRight, Category.id_comp, ← Category.assoc]
    congr 1
  have h₁' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq =
      e ≫ ι₁ ≫ H := by
    rw [← hsq, ← Category.assoc, lift_whiskerRight, Category.id_comp, ← Category.assoc]
    congr 1
  obtain ⟨f₁, f₂, f₃, f₄⟩ := squareTriangle_face.{u}
  have t₀ := MonomorphismCriteria.isEquivalenceEdge_two_of_three (squareTriangle.{u} 1 ≫ sq)
  have t₁ := MonomorphismCriteria.isEquivalenceEdge_two_of_three (squareTriangle.{u} 0 ≫ sq)
  have hd : stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 1 ≫ sq =
      stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 0 ≫ sq := by
    rw [← Category.assoc, triangle_diagonal, ← triangle_diagonal 0, Category.assoc]
  rw [hd, ← Category.assoc, f₁, ← Category.assoc (stdSimplex.δ 0), f₂, h₀', hs] at t₀
  rw [← Category.assoc, f₃, ← Category.assoc (stdSimplex.δ 0), f₄, h₁', hs] at t₁
  change IsEquivalenceEdge (lift (SSet.const (edgeSource e)) (𝟙 (Δ[1] : SSet.{u})) ≫ H) ↔
    IsEquivalenceEdge (lift (SSet.const (edgeTarget e)) (𝟙 (Δ[1] : SSet.{u})) ≫ H)
  exact ⟨fun h ↦ t₀.2.2 h₀ (t₁.1 h h₁), fun h ↦ t₁.2.1 h₁ (t₀.1 h₀ h)⟩

end

end HigherToposTheory
