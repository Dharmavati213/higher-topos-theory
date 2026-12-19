module

import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import Mathlib.Algebra.Category.Grp.CartesianMonoidal

/-!
The Cartesian unit in abelian groups sees only zero. For the one-object
enrichment with hom group ℤ, the identity and zero hom maps give the same
maps on global elements. Enriched naturality still distinguishes them.
-/

open CategoryTheory Category MonoidalCategory HigherToposTheory

namespace HigherToposTheory.EnrichedNaturalityExample

open EnrichedFunctorCategory

noncomputable section

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

private instance : EnrichedCategory AddCommGrpCat Unit where
  Hom _ _ := AddCommGrpCat.of ℤ
  id _ := 0
  comp _ _ _ := AddCommGrpCat.ofHom ((AddMonoidHom.id ℤ).coprod (AddMonoidHom.id ℤ))
  id_comp _ _ := by
    apply AddCommGrpCat.ext
    intro x
    change 0 + x = x
    exact zero_add x
  comp_id _ _ := by
    apply AddCommGrpCat.ext
    intro x
    change x + 0 = x
    exact add_zero x
  assoc _ _ _ _ := by
    apply AddCommGrpCat.ext
    intro x
    change (x.1 + x.2.1) + x.2.2 = x.1 + (x.2.1 + x.2.2)
    exact add_assoc ..

private def idFunctor : EnrichedFunctor AddCommGrpCat Unit Unit :=
  EnrichedFunctor.id _ _

private def zeroFunctor : EnrichedFunctor AddCommGrpCat Unit Unit where
  obj x := x
  map _ _ := 0
  map_id _ := by
    apply AddCommGrpCat.ext
    intro x
    rfl
  map_comp _ _ _ := by
    apply AddCommGrpCat.ext
    intro x
    change (0 : ℤ) = 0 + 0
    simp

private theorem underlying_subsingleton (x y : ForgetEnrichment AddCommGrpCat Unit) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  apply AddCommGrpCat.ext
  intro x
  have hx : x = 0 := (inferInstance : Subsingleton PUnit.{1}).elim _ _
  rw [hx]
  simp

/-- The ordinary naturality condition holds for the sole family of components. -/
example : Nonempty (EnrichedNatTrans idFunctor zeroFunctor) := by
  refine ⟨⟨{ app := fun _ ↦ ForgetEnrichment.homOf _ (0 : 𝟙_ AddCommGrpCat ⟶ _)
             naturality := by
               intro _ _ _
               exact (underlying_subsingleton _ _).elim _ _ }⟩⟩

/-- The enriched naturality condition fails on the element one of the hom group. -/
example : IsEmpty (of idFunctor ⟶ of zeroFunctor) := by
  refine ⟨fun a ↦ ?_⟩
  let g := homEquiv (of idFunctor) (of zeroFunctor) a
  have h := ConcreteCategory.congr_hom (g.naturality () ()) (PUnit.unit, (1 : ℤ))
  change (1 + ((g.app ()) : AddCommGrpCat.of PUnit ⟶ AddCommGrpCat.of ℤ) PUnit.unit : ℤ) =
    ((g.app ()) : AddCommGrpCat.of PUnit ⟶ AddCommGrpCat.of ℤ) PUnit.unit + 0 at h
  omega

/-- One-object enrichment in types with addition as composition. -/
private instance : EnrichedCategory (Type 0) Unit where
  Hom _ _ := ℕ
  id _ := ↾fun _ ↦ 0
  comp _ _ _ := ↾fun p ↦ p.1 + p.2
  id_comp _ _ := by
    ext n
    exact Nat.zero_add n
  comp_id _ _ := by
    ext n
    exact Nat.add_zero n
  assoc _ _ _ _ := by
    ext p
    exact Nat.add_assoc p.1 p.2.1 p.2.2

private def typeFunctor : EnrichedFunctorCategory (Type 0) Unit Unit :=
  of (EnrichedFunctor.id _ _)

private def translation (n : ℕ) : typeFunctor ⟶ typeFunctor :=
  homOfComponents (fun _ ↦ ForgetEnrichment.homOf _ (↾fun _ ↦ n)) (by
    intro X Y
    ext m
    change (show ℕ from m) + n = n + (show ℕ from m)
    exact Nat.add_comm m n)

/-- Composing two nonidentity enriched transformations adds their components. -/
example : (ForgetEnrichment.homTo (Type 0) (app (translation 2 ≫ translation 3) ()))
    PUnit.unit = (5 : ℕ) := by
  simp only [app_comp, translation, app_homOfComponents, ForgetEnrichment.homTo_comp,
    ForgetEnrichment.homTo_homOf]
  rfl

end

end HigherToposTheory.EnrichedNaturalityExample
