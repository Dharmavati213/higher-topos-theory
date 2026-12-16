import HigherToposTheory
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts

/-!
Root-import regressions for HTT Proposition 5.3.2.4 (2) and (3)
(`HigherToposTheory.Chapter5.RightExactInvariance`). Run with
`lake env lean -DwarningAsError=true tests/RightExactInvariance.lean` after building the Book.

* **The general step.** Precomposition with a shared categorical equivalence preserves and
  reflects `κ`-right exactness.
* **(2) beyond isomorphisms.** The source inclusion `Δ⁰ ⟶ J` of the free-living isomorphism
  is a categorical equivalence that is not an isomorphism, so it is right exact.
* **(3) for a non-identity homotopic pair.** The two vertex inclusions `Δ⁰ ⟶ J` are distinct
  but homotopic, so the target inclusion is right exact too.
* **A negative control.** The constant functor `Δ¹ ⟶ Δ¹` at vertex 1 is not right exact by
  Lemma 5.3.2.7, so by (3) it is not homotopic to the identity, and by (2) it is not a
  categorical equivalence.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace RightExactInvarianceTests

-- The general step of the printed proof.
example {A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    {F : A ⟶ B} (hF : categoricalEquivalences F) (G : B ⟶ C) :
    IsKappaRightExact (F ≫ G) κ ↔ IsKappaRightExact G κ :=
  isKappaRightExact_comp_iff_of_categoricalEquivalence hF G

-- Assertion (2) for the shared categorical-equivalence test.
example {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {F : A ⟶ B} (hF : categoricalEquivalences F) : IsKappaRightExact F κ :=
  isKappaRightExact_of_categoricalEquivalence hκ hF

-- Assertion (3), and its symmetric form.
example {A B : SSet.{u}} {κ : Cardinal.{v}} {F F' : A ⟶ B} (hF : IsKappaRightExact F κ)
    (h : functionSpaceIsoClass F = functionSpaceIsoClass F') : IsKappaRightExact F' κ :=
  hF.of_functionSpaceIsoClass_eq h

example {A B : SSet.{u}} {κ : Cardinal.{v}} {F F' : A ⟶ B}
    (h : functionSpaceIsoClass F = functionSpaceIsoClass F') :
    IsKappaRightExact F κ ↔ IsKappaRightExact F' κ :=
  isKappaRightExact_iff_of_functionSpaceIsoClass_eq h

-- A right fibration over an ∞-category is an isofibration.
example {X Y : SSet.{u}} [Y.Quasicategory] {p : X ⟶ Y} (hp : IsRightFibration p) :
    quasicategoryIsofibrations p :=
  quasicategoryIsofibrations_of_isRightFibration hp

-- The comparison of pullbacks along isofibrations, specialized to a change of the first leg.
example {A B C E : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {F : A ⟶ B} (hF : categoricalEquivalences F) (G : B ⟶ C) {p : E ⟶ C}
    (hp : quasicategoryIsofibrations p) :
    categoricalEquivalences
      (pullback.map (F ≫ G) p G p F (𝟙 E) (𝟙 C) (by simp) (by simp)) :=
  categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) hp hp (by simp) (by simp) hF
    (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
    (pullback.lift_fst _ _ _) (by simp)

/-! ### Concrete cases -/

-- The two vertex inclusions of the free-living isomorphism are distinct.
example : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≠
    SSet.const coherentIso.x₁ := fun h ↦
  coherentIso_x₀_ne_x₁ (by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h)

-- The source inclusion is not an isomorphism: both vertices would come from the one point.
example : ¬ IsIso coherentIso.sourceInclusion.{u} := by
  intro _
  let s := coherentIso.sourceInclusion.{u}
  have h (x : coherentIso.{u} _⦋0⦌) : s.app (op ⦋0⦌) ((inv s).app (op ⦋0⦌) x) = x :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) x) (IsIso.inv_hom_id s)
  have e : (inv s).app (op ⦋0⦌) coherentIso.x₀ = (inv s).app (op ⦋0⦌) coherentIso.x₁ :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h₁ := h coherentIso.x₁
  rw [← e] at h₁
  exact coherentIso_x₀_ne_x₁ ((h _).symm.trans h₁)

-- (2): the source inclusion is `κ`-right exact.
theorem isKappaRightExact_sourceInclusion {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaRightExact (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) κ := by
  rw [← coherentIso.sourceInclusion_eq_const]
  exact isKappaRightExact_of_categoricalEquivalence hκ
    coherentIso.categoricalEquivalence_sourceInclusion

-- The two vertex inclusions are homotopic: the projection `Δ⁰ × J ⟶ J` is a coherent cylinder.
theorem functionSpaceIsoClass_vertex_eq :
    functionSpaceIsoClass (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) =
      functionSpaceIsoClass (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :=
  LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder
    (snd _ _) (lift_snd _ _) (lift_snd _ _)

-- (3): the target inclusion is `κ`-right exact.
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaRightExact (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) κ :=
  (isKappaRightExact_sourceInclusion hκ).of_functionSpaceIsoClass_eq
    functionSpaceIsoClass_vertex_eq

/-! ### Negative control -/

/-- The constant endofunctor of `Δ¹` at vertex 1. -/
abbrev constOne : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)

-- It sends the initial vertex 0 to the non-initial vertex 1, so Lemma 5.3.2.7 rules it out.
theorem not_isRightExact_constOne : ¬ IsRightExact constOne.{u} := fun h ↦ by
  have h₀ := h.isHInitial_image isHInitial_stdSimplex_zero
  have e : constOne.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 1 :=
    stdSimplex.obj₀Equiv.injective (by simp [constOne, SSet.const_app])
  rw [e] at h₀
  exact not_isHInitial_stdSimplex_one h₀

-- By (3), it is not homotopic to the identity, which is right exact.
example : functionSpaceIsoClass (𝟙 (Δ[1] : SSet.{u})) ≠ functionSpaceIsoClass constOne.{u} :=
  fun h ↦ not_isRightExact_constOne
    ((isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (𝟙 _)).of_functionSpaceIsoClass_eq h)

-- By (2), it is not a categorical equivalence.
example : ¬ categoricalEquivalences constOne.{u} := fun h ↦
  not_isRightExact_constOne
    (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0 h)

end RightExactInvarianceTests
