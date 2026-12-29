module

public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter3.MarkedOpposite
public import Mathlib.CategoryTheory.Adjunction.Limits

import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Reversing marked families over a simplex

The opposite of a family `A♭ × Δ[n]♯` identifies with the family with
parameter `A.op` over the reversed base. The same reversal identifies
actual simplex pullbacks, including the initial and final fibers. These
comparisons are used to dualize the marked family extension in
[HTT Proposition 3.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=202).
The markings use the self-duality of marked simplicial sets in
[HTT Remark 3.1.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=165).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The opposite of a minimally marked simplicial set has the minimal marking. -/
@[simps]
def flatOppositeIso (X : SSet.{u}) : oppositeFunctor.obj (flat.obj X) ≅ flat.obj X.op where
  hom := ⟨𝟙 _, fun {e} he ↦ by
    obtain ⟨x, hx⟩ := (mem_op_marked_iff (flat.obj X) e).1 he
    let edge : (Δ[1] : SSet.{u}) ⟶ X.op := e
    refine ⟨opObjEquiv.symm x, ?_⟩
    change SSet.const (opObjEquiv.symm x) = edge ≫ 𝟙 X.op
    rw [Category.comp_id]
    apply unopEdge_injective
    change SSet.const x = unopEdge edge at hx
    simpa only [unopEdge_const, Equiv.apply_symm_apply] using hx⟩
  inv := ⟨𝟙 _, fun {e} he ↦ by
    obtain ⟨x, hx⟩ := (mem_flat_marked_iff _ _).1 he
    let edge : (Δ[1] : SSet.{u}) ⟶ X.op := e
    change SSet.const x = edge at hx
    change unopEdge (edge ≫ 𝟙 X.op) ∈ (flat.obj X).marked
    rw [Category.comp_id, ← hx, unopEdge_const]
    exact ⟨opObjEquiv x, rfl⟩⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

/-- The opposite of a maximally marked simplicial set has the maximal marking. -/
@[simps]
def sharpOppositeIso (X : SSet.{u}) : oppositeFunctor.obj (sharp.obj X) ≅ sharp.obj X.op where
  hom := ⟨𝟙 _, fun _ ↦ trivial⟩
  inv := ⟨𝟙 _, fun _ ↦ trivial⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

/-- Identify the opposite of a fully marked standard simplex by reversing its vertices. -/
def sharpSimplexOppositeIso (d : SimplexCategory) :
    oppositeFunctor.obj (sharp.obj (stdSimplex.{u}.obj d)) ≅ sharp.obj (stdSimplex.obj d) :=
  sharpOppositeIso _ ≪≫ sharp.mapIso (stdSimplex.opIso d)

@[simp]
theorem sharpSimplexOppositeIso_hom_hom (d : SimplexCategory) :
    (sharpSimplexOppositeIso.{u} d).hom.hom = (stdSimplex.opIso d).hom :=
  Category.id_comp _

private theorem simplexOpIso_hom_naturality {d e : SimplexCategory} (g : d ⟶ e) :
    SSet.opFunctor.map (stdSimplex.{u}.map g) ≫ (stdSimplex.opIso e).hom =
      (stdSimplex.opIso d).hom ≫ stdSimplex.map (SimplexCategory.rev.map g) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.rev.map g)
  rw [SimplexCategory.rev_map_rev_map] at h
  change stdSimplex.map (SimplexCategory.rev.map g) ≫ (stdSimplex.opIso e).inv =
    (stdSimplex.opIso d).inv ≫ SSet.opFunctor.map (stdSimplex.map g) at h
  calc
    SSet.opFunctor.map (stdSimplex.{u}.map g) ≫ (stdSimplex.opIso e).hom =
        (stdSimplex.opIso d).hom ≫ ((stdSimplex.opIso d).inv ≫
          SSet.opFunctor.map (stdSimplex.map g)) ≫ (stdSimplex.opIso e).hom := by
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = (stdSimplex.opIso d).hom ≫ stdSimplex.map (SimplexCategory.rev.map g) := by
      rw [← h]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A represented vertex is sent to the reversed vertex by reversal of simplex operators. -/
theorem rev_map_simplexVertex {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev := by
  apply SimplexCategory.Hom.ext_zero_left
  rw [SimplexCategory.rev_map_apply]
  rfl

/-- The opposite of the marked parameter product over a simplex, identified using
its two canonical product projections. -/
noncomputable def oppositeMarkedFamilyIso (A : SSet.{u}) (n : ℕ) :
    oppositeFunctor.obj (flat.obj A ⊗ sharp.obj Δ[n]) ≅ flat.obj A.op ⊗ sharp.obj Δ[n] := by
  letI : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  exact prodComparisonIso oppositeFunctor (flat.obj A) (sharp.obj Δ[n]) ≪≫
    tensorIso (flatOppositeIso A) (sharpSimplexOppositeIso ⦋n⦌)

@[simp]
theorem oppositeMarkedFamilyIso_hom (A : SSet.{u}) (n : ℕ) :
    (oppositeMarkedFamilyIso A n).hom =
      CartesianMonoidalCategory.prodComparison oppositeFunctor (flat.obj A) (sharp.obj Δ[n]) ≫
        ((flatOppositeIso A).hom ⊗ₘ (sharpSimplexOppositeIso ⦋n⦌).hom) :=
  rfl

/-- The comparison on the parameter is the opposite of the first projection. -/
@[reassoc (attr := simp)]
theorem oppositeMarkedFamilyIso_hom_fst (A : SSet.{u}) (n : ℕ) :
    (oppositeMarkedFamilyIso A n).hom ≫ fst _ _ =
      oppositeFunctor.map (fst (flat.obj A) (sharp.obj Δ[n])) ≫ (flatOppositeIso A).hom := by
  rw [oppositeMarkedFamilyIso_hom, Category.assoc, tensorHom_fst,
    CartesianMonoidalCategory.prodComparison_fst_assoc]

/-- The comparison on the base is the opposite of the second projection followed by reversal. -/
@[reassoc (attr := simp)]
theorem oppositeMarkedFamilyIso_hom_snd (A : SSet.{u}) (n : ℕ) :
    (oppositeMarkedFamilyIso A n).hom ≫ snd _ _ =
      oppositeFunctor.map (snd (flat.obj A) (sharp.obj Δ[n])) ≫ (sharpSimplexOppositeIso ⦋n⦌).hom := by
  rw [oppositeMarkedFamilyIso_hom, Category.assoc, tensorHom_snd,
    CartesianMonoidalCategory.prodComparison_snd_assoc]

/-- Opposite families transport both parameter maps and base changes, with the latter
read along the reversed simplex operator. -/
theorem oppositeMarkedFamilyIso_naturality {A B : SSet.{u}} (a : A ⟶ B) {m n : ℕ}
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    oppositeFunctor.map (flat.map a ⊗ₘ sharp.map (stdSimplex.map g)) ≫
        (oppositeMarkedFamilyIso B n).hom =
      (oppositeMarkedFamilyIso A m).hom ≫
        (flat.map (SSet.opFunctor.map a) ⊗ₘ sharp.map (stdSimplex.map (SimplexCategory.rev.map g))) := by
  have ha : oppositeFunctor.map (flat.map a) ≫ (flatOppositeIso B).hom =
      (flatOppositeIso A).hom ≫ flat.map (SSet.opFunctor.map a) := by
    apply MarkedSSet.hom_ext
    change SSet.opFunctor.map a ≫ 𝟙 B.op = 𝟙 A.op ≫ SSet.opFunctor.map a
    rw [Category.comp_id, Category.id_comp]
  have hg : oppositeFunctor.map (sharp.map (stdSimplex.map g)) ≫
      (sharpSimplexOppositeIso.{u} ⦋n⦌).hom =
        (sharpSimplexOppositeIso ⦋m⦌).hom ≫ sharp.map (stdSimplex.map (SimplexCategory.rev.map g)) := by
    apply MarkedSSet.hom_ext
    simp only [comp_hom, sharpSimplexOppositeIso_hom_hom]
    exact simplexOpIso_hom_naturality g
  rw [oppositeMarkedFamilyIso_hom, oppositeMarkedFamilyIso_hom, Category.assoc,
    CartesianMonoidalCategory.prodComparison_natural_assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, ha, hg]

end HigherToposTheory.MarkedSSet

namespace HigherToposTheory

/-- The opposite of the strict pullback square is the pullback square for the reversed operator. -/
theorem isPullback_oppositeSimplexPullback {X : SSet.{u}} {m n : ℕ}
    (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    IsPullback (SSet.opFunctor.map (pullback.fst p (stdSimplex.map g)))
      (SSet.opFunctor.map (pullback.snd p (stdSimplex.map g)) ≫ (stdSimplex.opIso ⦋m⦌).hom)
      (SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom)
      (stdSimplex.map (SimplexCategory.rev.map g)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.rev.map g)
  rw [SimplexCategory.rev_map_rev_map] at h
  exact ((IsPullback.of_hasPullback p (stdSimplex.map g)).map SSet.opFunctor).of_iso'
    (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋m⦌).symm (stdSimplex.opIso ⦋n⦌).symm
    (by simp) (by simp) (by simp) h.symm

/-- The opposite of the strict pullback over a simplex operator is the strict
pullback over the reversed operator, using the standard-simplex identifications. -/
noncomputable def oppositeSimplexPullbackIso {X : SSet.{u}} {m n : ℕ}
    (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (pullback p (stdSimplex.map g)).op ≅
      pullback (SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom)
        (stdSimplex.map (SimplexCategory.rev.map g)) :=
  (isPullback_oppositeSimplexPullback p g).isoPullback

/-- The opposite pullback comparison commutes with the projection to the total space. -/
@[reassoc (attr := simp)]
theorem oppositeSimplexPullbackIso_hom_fst {X : SSet.{u}} {m n : ℕ}
    (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (oppositeSimplexPullbackIso p g).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst p (stdSimplex.map g)) :=
  (isPullback_oppositeSimplexPullback p g).isoPullback_hom_fst

/-- The opposite pullback comparison commutes with the projection to the reversed simplex. -/
@[reassoc (attr := simp)]
theorem oppositeSimplexPullbackIso_hom_snd {X : SSet.{u}} {m n : ℕ}
    (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (oppositeSimplexPullbackIso p g).hom ≫ pullback.snd _ _ =
      SSet.opFunctor.map (pullback.snd p (stdSimplex.map g)) ≫ (stdSimplex.opIso ⦋m⦌).hom :=
  (isPullback_oppositeSimplexPullback p g).isoPullback_hom_snd

end HigherToposTheory
