import HigherToposTheory

/-!
Root-import regressions for gluing section spaces of right fibrations (unit G-U1 of hub tracker
#1940). Run with `lake env lean -DwarningAsError=true tests/SectionSpaceGluing.lean` after
building the Book.

* Restriction of sections along the boundary inclusion `∂Δ[n] ⊆ Δ[n]` is a Kan fibration.
* A pushout of shapes gives a pullback of section spaces, in the form with
  `sectionSpaceRestriction` and a cast.
* Sections over a coproduct are the product of the sections over the summands, up to the
  comparison isomorphism with the chosen product.
* A product of restrictions along the cofinal endpoint `{1} ⊆ Δ[1]` has a simplicial homotopy
  inverse.
* Coproducts of cofinal maps are cofinal. In particular two copies of `{1} ⊆ Δ[1]` give a
  cofinal map. Cofinal maps also glue along pushouts and sequential colimits of monomorphisms,
  stated with the Book predicate `IsCofinal`.
-/

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction rightFibrations
  HasSimplicialHomotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SectionSpaceGluingTests
noncomputable section

-- Restriction along `∂Δ[n] ⊆ Δ[n]` is a Kan fibration for a right fibration in the Book sense.
example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : IsRightFibration p) (n : ℕ) (g : Δ[n] ⟶ Y) :
    Fibration (sectionSpaceRestriction (boundary n).ι p g) :=
  fibration_sectionSpaceRestriction ((isRightFibration_iff_rightFibrations p).1 hp) _ g

-- The chosen pushout of a span gives a pullback of section spaces.
example {A B T X Y : SSet.{u}} (a : A ⟶ T) (i : A ⟶ B) (p : X ⟶ Y) (g : pushout a i ⟶ Y) :
    IsPullback (sectionSpaceRestriction (pushout.inl a i) p g)
      (sectionSpaceRestriction (pushout.inr a i) p g)
      (sectionSpaceRestriction a p (pushout.inl a i ≫ g))
      (sectionSpaceRestriction i p (pushout.inr a i ≫ g) ≫
        eqToHom (by rw [pushout.condition_assoc])) :=
  isPullback_sectionSpaceRestriction_of_isPushout (IsPushout.of_hasPushout a i) p g

-- Sections over a coproduct of shapes are the product of the sections over the summands.
example {I : Type u} (T : I → SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) (g : ∐ T ⟶ Y) :
    sectionSpace p g ≅ ∏ᶜ fun i ↦ sectionSpace p (Sigma.ι T i ≫ g) :=
  (isLimitSectionSpaceFan (coproductIsCoproduct T) p g).conePointUniqueUpToIso
    (limit.isLimit _)

-- A product of restrictions along the cofinal endpoint `{1} ⊆ Δ[1]`, over various base
-- diagrams, has a simplicial homotopy inverse.
example {I : Type u} {X Y : SSet.{u}} {p : X ⟶ Y} (hp : rightFibrations p)
    (g : I → ((Δ[1] : SSet.{u}) ⟶ Y)) :
    HasSimplicialHomotopyInverse
      (Limits.Pi.map fun i ↦ sectionSpaceRestriction (stdSimplex.{u}.δ (0 : Fin 2)) p (g i)) :=
  hasSimplicialHomotopyInverse_piMap _ fun i ↦
    ((isCofinal_iff_isRightCofinal _).1
      isCofinal_terminalEndpoint).hasSimplicialHomotopyInverse_restriction hp (g i)

/-- A coproduct of cofinal maps is cofinal. -/
theorem isCofinal_sigmaMap {I : Type u} {A B : I → SSet.{u}} (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, HigherToposTheory.IsCofinal (f i)) :
    HigherToposTheory.IsCofinal (Limits.Sigma.map f) := by
  rw [isCofinal_iff_isRightCofinal]
  exact isRightCofinal_of_isColimit_of_isDiscrete (coproductIsCoproduct B)
    (coproductIsCoproduct A) (Discrete.natTrans fun i ↦ f i.as) (Limits.Sigma.map f)
    (fun i ↦ Sigma.ι_map f i.as) fun i ↦ (isCofinal_iff_isRightCofinal _).1 (hf i.as)

-- Two copies of the terminal endpoint `{1} ⊆ Δ[1]` form a cofinal map.
example : HigherToposTheory.IsCofinal
    (Limits.Sigma.map fun _ : ULift.{u} (Fin 2) ↦ stdSimplex.{u}.δ (0 : Fin 2)) :=
  isCofinal_sigmaMap _ fun _ ↦ isCofinal_terminalEndpoint

-- Cofinal maps glue along pushouts of monomorphisms.
example {A B T T' A' B' S S' : SSet.{u}}
    {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'} {b : B ⟶ T'} (h : IsPushout a i j b) [Mono i]
    {a' : A' ⟶ S} {i' : A' ⟶ B'} {j' : S ⟶ S'} {b' : B' ⟶ S'} (h' : IsPushout a' i' j' b')
    [Mono i'] {αA : A' ⟶ A} {αB : B' ⟶ B} {αT : S ⟶ T} (φ : S' ⟶ T')
    (ha : a' ≫ αT = αA ≫ a) (hi : i' ≫ αB = αA ≫ i) (hj : j' ≫ φ = αT ≫ j)
    (hb : b' ≫ φ = αB ≫ b) (hA : HigherToposTheory.IsCofinal αA)
    (hB : HigherToposTheory.IsCofinal αB) (hT : HigherToposTheory.IsCofinal αT) :
    HigherToposTheory.IsCofinal φ := by
  rw [isCofinal_iff_isRightCofinal] at hA hB hT ⊢
  exact isRightCofinal_of_isPushout h h' φ ha hi hj hb hA hB hT

-- Cofinal maps glue along sequential colimits of monomorphisms.
example {D D' : ℕ ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c) {c' : Cocone D'}
    (hc' : IsColimit c') (hD : ∀ n, Mono (D.map (homOfLE (Nat.le_add_right n 1))))
    (hD' : ∀ n, Mono (D'.map (homOfLE (Nat.le_add_right n 1))))
    (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt) (hφ : ∀ n, c'.ι.app n ≫ φ = α.app n ≫ c.ι.app n)
    (h : ∀ n, HigherToposTheory.IsCofinal (α.app n)) : HigherToposTheory.IsCofinal φ := by
  rw [isCofinal_iff_isRightCofinal]
  exact isRightCofinal_of_isColimit_nat hc hc' hD hD' α φ hφ fun n ↦
    (isCofinal_iff_isRightCofinal _).1 (h n)

end

end SectionSpaceGluingTests
