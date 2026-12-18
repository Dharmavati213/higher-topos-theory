module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

import LeanFormalizations.Quasicategories.CylinderMappingFiber
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Reduction of relative equivalence-cylinder extension to boundaries

In the proof of HTT Lemma 2.4.6.3 (April 2017, pp. 136–137), the extension
problem reduces from a simplicial monomorphism to the standard boundary
inclusions. The representing map is the source evaluation on equivalence
arrows pulled back at their target along `p : C ⟶ D`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open Opposite SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace EquivalenceCylinderBoundaryReduction

noncomputable section

/-- The cylinder represents an equivalence in the actual functor simplicial set. -/
@[expose]
def IsEquivalenceCylinder {T D : SSet.{u}} (H : T ⊗ Δ[1] ⟶ D) : Prop :=
  IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (curry H))))

private theorem isIso_homMk_mk'_iff {D : SSet.{u}} {x y : D _⦋0⦌} (e : D.Edge x y) :
    IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  have h (s : D _⦋1⦌) {a b : D _⦋0⦌} (ha : D.δ 1 s = a) (hb : D.δ 0 s = b) :
      IsIso (homMk (Edge.mk' s)) ↔ IsIso (homMk (Edge.mk s ha hb)) := by
    subst a
    subst b
    rfl
  exact (h e.edge e.src_eq e.tgt_eq).trans (Iff.of_eq (congrArg (fun q ↦ IsIso (homMk q))
    (Edge.ext rfl : Edge.mk e.edge e.src_eq e.tgt_eq = e)))

/-- Equivalence of an actual cylinder is detected by its edge over every vertex. -/
theorem isEquivalenceCylinder_iff {T D : SSet.{u}} [D.Quasicategory] (H : T ⊗ Δ[1] ⟶ D) :
    IsEquivalenceCylinder H ↔ ∀ t : T _⦋0⦌, IsIso (homMk (Edge.mk' (cylinderEdge H t))) := by
  unfold IsEquivalenceCylinder
  rw [PointwiseIsomorphisms.isIso_homMk_iff]
  refine forall_congr' fun t ↦ ?_
  let k := curry H
  have hEval : k ≫ PointwiseIsomorphisms.evaluation T D t =
      lift (SSet.const t) (𝟙 _) ≫ H := by
    have h := lift_whiskerLeft (SSet.const t : (Δ[1] : SSet.{u}) ⟶ T) (𝟙 _) k
    rw [Category.id_comp] at h
    rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id, ← h, Category.assoc, whiskerLeft_curry_ihom_ev_app]
  have he : (Edge.mk' (SSet.yonedaEquiv k) |>.map
      (PointwiseIsomorphisms.evaluation T D t)).edge = cylinderEdge H t := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEval, cylinderEdge]
  rw [← he, isIso_homMk_mk'_iff]

private abbrev ArrowSpace (D : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj D

private def cylinderArrow {T D : SSet.{u}} (H : T ⊗ Δ[1] ⟶ D) : T ⟶ ArrowSpace D :=
  curry ((β_ (Δ[1] : SSet.{u}) T).hom ≫ H)

private def arrowCylinder {T D : SSet.{u}} (k : T ⟶ ArrowSpace D) : T ⊗ Δ[1] ⟶ D :=
  (β_ (Δ[1] : SSet.{u}) T).inv ≫ uncurry k

private theorem cylinderArrow_arrowCylinder {T D : SSet.{u}} (k : T ⟶ ArrowSpace D) :
    cylinderArrow (arrowCylinder k) = k := by
  simp [cylinderArrow, arrowCylinder]

private theorem arrowCylinder_cylinderArrow {T D : SSet.{u}} (H : T ⊗ Δ[1] ⟶ D) :
    arrowCylinder (cylinderArrow H) = H := by
  simp [cylinderArrow, arrowCylinder]

private theorem arrowCylinder_natural {S T D : SSet.{u}} (i : S ⟶ T) (k : T ⟶ ArrowSpace D) :
    arrowCylinder (i ≫ k) = (i ▷ Δ[1]) ≫ arrowCylinder k := by
  rw [arrowCylinder, uncurry_natural_left, ← Category.assoc,
    ← BraidedCategory.braiding_inv_naturality_left, Category.assoc, arrowCylinder]

private theorem cylinderArrow_source {T D : SSet.{u}} (H : T ⊗ Δ[1] ⟶ D) :
    cylinderArrow H ≫ arrowEndpoint D 0 = ι₀ ≫ H := by
  rw [cylinderArrow, curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint,
    Category.assoc, SymmetricCategory.symmetry_assoc]

private theorem cylinderArrow_target {T D : SSet.{u}} (H : T ⊗ Δ[1] ⟶ D) :
    cylinderArrow H ≫ arrowEndpoint D 1 = ι₁ ≫ H := by
  rw [cylinderArrow, curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint,
    Category.assoc, SymmetricCategory.symmetry_assoc]

private def arrowVertexEdge {D : SSet.{u}} (v : (ArrowSpace D) _⦋0⦌) : D _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫ (ihom.ev _).app D)

private theorem arrowVertexEdge_app {T D : SSet.{u}} (k : T ⟶ ArrowSpace D) (t : T _⦋0⦌) :
    arrowVertexEdge (k.app _ t) = cylinderEdge (arrowCylinder k) t := by
  simp only [arrowVertexEdge, cylinderEdge, arrowCylinder, uncurry_eq, ← Category.assoc,
    lift_braiding_inv, lift_whiskerLeft, SSet.const_comp]

/-- The full simplicial subcomplex of the arrow object spanned by equivalence edges. -/
private def equivalenceArrows (D : SSet.{u}) : (ArrowSpace D).Subcomplex :=
  fullSubcategory (ArrowSpace D) fun x ↦ IsIso (homMk (Edge.mk' (arrowVertexEdge (HomotopyCategory.objEquiv x))))

private theorem range_le_equivalenceArrows_iff {T D : SSet.{u}} [D.Quasicategory]
    (k : T ⟶ ArrowSpace D) :
    Subcomplex.range k ≤ equivalenceArrows D ↔ IsEquivalenceCylinder (arrowCylinder k) := by
  rw [isEquivalenceCylinder_iff]
  constructor
  · intro hk t
    have ht := hk (op ⦋0⦌) (show k.app _ t ∈ (Subcomplex.range k).obj _ from ⟨t, rfl⟩)
    rw [equivalenceArrows, mem_fullSubcategory_obj_zero] at ht
    change IsIso (homMk (Edge.mk' (arrowVertexEdge (k.app _ t)))) at ht
    rwa [arrowVertexEdge_app] at ht
  · intro hk n x hx
    obtain ⟨t, rfl⟩ := hx
    rw [equivalenceArrows, mem_fullSubcategory_obj]
    intro v
    change IsIso (homMk (Edge.mk' (arrowVertexEdge (((ArrowSpace D).map v.op) (k.app _ t)))))
    rw [← k.naturality_apply, arrowVertexEdge_app]
    exact hk _

private abbrev equivalenceCylinderObject {C D : SSet.{u}} (p : C ⟶ D) : SSet.{u} :=
  pullback p ((equivalenceArrows D).ι ≫ arrowEndpoint D 1)

private def liftDiagram {C D : SSet.{u}} (p : C ⟶ D) : equivalenceCylinderObject p ⟶ C :=
  pullback.fst _ _

private def liftArrow {C D : SSet.{u}} (p : C ⟶ D) :
    equivalenceCylinderObject p ⟶ ArrowSpace D :=
  pullback.snd _ _ ≫ (equivalenceArrows D).ι

private def cylinderSource {C D : SSet.{u}} (p : C ⟶ D) : equivalenceCylinderObject p ⟶ D :=
  liftArrow p ≫ arrowEndpoint D 0

private theorem liftArrow_target {C D : SSet.{u}} (p : C ⟶ D) :
    liftArrow p ≫ arrowEndpoint D 1 = liftDiagram p ≫ p := by
  rw [liftArrow, Category.assoc, liftDiagram, pullback.condition]

private theorem liftArrow_range {C D T : SSet.{u}} (p : C ⟶ D)
    (k : T ⟶ equivalenceCylinderObject p) :
    Subcomplex.range (k ≫ liftArrow p) ≤ equivalenceArrows D := by
  rintro n _ ⟨t, rfl⟩
  exact ((pullback.snd p ((equivalenceArrows D).ι ≫ arrowEndpoint D 1)).app n (k.app n t)).2

private theorem cylinderObject_hom_ext {C D T : SSet.{u}} (p : C ⟶ D)
    {k l : T ⟶ equivalenceCylinderObject p} (hf : k ≫ liftDiagram p = l ≫ liftDiagram p)
    (hH : k ≫ liftArrow p = l ≫ liftArrow p) : k = l := by
  apply pullback.hom_ext hf
  apply (cancel_mono (equivalenceArrows D).ι).1
  simpa only [liftArrow, Category.assoc] using hH

private def cylinderObjectLift {C D T : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    (f : T ⟶ C) (H : T ⊗ Δ[1] ⟶ D) (he : IsEquivalenceCylinder H)
    (ht : ι₁ ≫ H = f ≫ p) : T ⟶ equivalenceCylinderObject p :=
  let h := (range_le_equivalenceArrows_iff (cylinderArrow H)).2
    ((arrowCylinder_cylinderArrow H).symm ▸ he)
  pullback.lift f (Subcomplex.lift (cylinderArrow H) h) (by
    rw [← Category.assoc, Subcomplex.lift_ι, cylinderArrow_target, ht])

private theorem cylinderObjectLift_diagram {C D T : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    (f : T ⟶ C) (H : T ⊗ Δ[1] ⟶ D) (he : IsEquivalenceCylinder H)
    (ht : ι₁ ≫ H = f ≫ p) :
    cylinderObjectLift p f H he ht ≫ liftDiagram p = f :=
  pullback.lift_fst _ _ _

private theorem cylinderObjectLift_arrow {C D T : SSet.{u}} [D.Quasicategory] (p : C ⟶ D)
    (f : T ⟶ C) (H : T ⊗ Δ[1] ⟶ D) (he : IsEquivalenceCylinder H)
    (ht : ι₁ ≫ H = f ≫ p) :
    cylinderObjectLift p f H he ht ≫ liftArrow p = cylinderArrow H := by
  rw [liftArrow, ← Category.assoc, cylinderObjectLift, pullback.lift_snd, Subcomplex.lift_ι]

/-- The extension property with both the diagram and the cylinder prescribed on the domain. -/
@[expose]
def HasEquivalenceCylinderExtension {A B C D : SSet.{u}} (p : C ⟶ D) (i : A ⟶ B) : Prop :=
  ∀ (f₀ : A ⟶ C) (g : B ⟶ D) (H₀ : A ⊗ Δ[1] ⟶ D), IsEquivalenceCylinder H₀ →
    ι₀ ≫ H₀ = i ≫ g → ι₁ ≫ H₀ = f₀ ≫ p →
    ∃ (f : B ⟶ C) (H : B ⊗ Δ[1] ⟶ D), IsEquivalenceCylinder H ∧
      ι₀ ≫ H = g ∧ ι₁ ≫ H = f ≫ p ∧ i ≫ f = f₀ ∧ (i ▷ Δ[1]) ≫ H = H₀

private theorem extension_iff_lifting {A B C D : SSet.{u}} [D.Quasicategory]
    (p : C ⟶ D) (i : A ⟶ B) :
    HasEquivalenceCylinderExtension p i ↔ HasLiftingProperty i (cylinderSource p) := by
  constructor
  · intro hext
    constructor
    intro a g sq
    let H₀ := arrowCylinder (a ≫ liftArrow p)
    have hf₀ : IsEquivalenceCylinder H₀ :=
      (range_le_equivalenceArrows_iff _).1 (liftArrow_range p a)
    have hs₀ : ι₀ ≫ H₀ = i ≫ g := by
      dsimp only [H₀]
      rw [← cylinderArrow_source, cylinderArrow_arrowCylinder, Category.assoc]
      exact sq.w
    have ht₀ : ι₁ ≫ H₀ = (a ≫ liftDiagram p) ≫ p := by
      dsimp only [H₀]
      rw [← cylinderArrow_target, cylinderArrow_arrowCylinder, Category.assoc,
        liftArrow_target, Category.assoc]
    obtain ⟨f, H, hH, hs, ht, hf, hi⟩ := hext _ g H₀ hf₀ hs₀ ht₀
    let b := cylinderObjectLift p f H hH ht
    have hArrow : b ≫ liftArrow p = cylinderArrow H := cylinderObjectLift_arrow p f H hH ht
    refine ⟨⟨{ l := b, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply cylinderObject_hom_ext p
      · rw [Category.assoc, cylinderObjectLift_diagram, hf]
      · apply_fun arrowCylinder
        · rw [Category.assoc, hArrow, arrowCylinder_natural, arrowCylinder_cylinderArrow]
          exact hi
        · intro k l h
          simpa only [cylinderArrow_arrowCylinder] using congrArg cylinderArrow h
    · rw [cylinderSource, ← Category.assoc, hArrow, cylinderArrow_source, hs]
  · intro hlift f₀ g H₀ hH₀ hs₀ ht₀
    let a := cylinderObjectLift p f₀ H₀ hH₀ ht₀
    have hArrow₀ : a ≫ liftArrow p = cylinderArrow H₀ :=
      cylinderObjectLift_arrow p f₀ H₀ hH₀ ht₀
    have sq : CommSq a i (cylinderSource p) g := ⟨by
      rw [cylinderSource, ← Category.assoc, hArrow₀, cylinderArrow_source, hs₀]⟩
    let b := sq.lift
    let H := arrowCylinder (b ≫ liftArrow p)
    refine ⟨b ≫ liftDiagram p, H, (range_le_equivalenceArrows_iff _).1 (liftArrow_range p b),
      ?_, ?_, ?_, ?_⟩
    · dsimp only [H]
      rw [← cylinderArrow_source, cylinderArrow_arrowCylinder, Category.assoc]
      exact sq.fac_right
    · dsimp only [H]
      rw [← cylinderArrow_target, cylinderArrow_arrowCylinder, Category.assoc,
        liftArrow_target, Category.assoc]
    · rw [← Category.assoc, show i ≫ b = a from sq.fac_left, cylinderObjectLift_diagram]
    · dsimp only [H]
      rw [← arrowCylinder_natural, ← Category.assoc, show i ≫ b = a from sq.fac_left,
        hArrow₀, arrowCylinder_cylinderArrow]

/-- HTT 2.4.6.3 reduces to the standard boundary inclusions, with equality on
both the original diagram and the original cylinder. -/
theorem hasEquivalenceCylinderExtension_of_boundaries {A B C D : SSet.{u}} [D.Quasicategory]
    (p : C ⟶ D) (i : A ⟶ B) [Mono i]
    (h : ∀ n : ℕ, HasEquivalenceCylinderExtension p (boundary.{u} n).ι) :
    HasEquivalenceCylinderExtension p i := by
  apply (extension_iff_lifting p i).2
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp (cylinderSource p) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (extension_iff_lifting p _).1 (h n)
  exact hr i inferInstance

end

end EquivalenceCylinderBoundaryReduction

end HigherToposTheory
