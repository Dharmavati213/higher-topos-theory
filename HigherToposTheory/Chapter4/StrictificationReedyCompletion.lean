module

public import HigherToposTheory.Chapter4.OrdinaryReedyFibrantReplacement
public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictification
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Strictification by splitting indexing idempotents

The actual strict comparison extends along the canonical Karoubi inclusion.
A Reedy factorization of the extended comparison restricts to a strict
factorization in the original index and target.
-/

public section

open CategoryTheory CategoryTheory.Idempotents Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OriginalOrdinaryStrictModelComparison HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe u v w

namespace ReedyCategory

/-- A Reedy structure on the Karoubi envelope yields strict componentwise
trivial-cofibration and fibration factorizations on the original index. -/
theorem exists_pointwiseFactorization_of_karoubi {I : Type u} [SmallCategory I]
    {A : Type v} [Category.{w} A] [ModelCategory A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory (Karoubi I)} (hR : R.HasTrivialEndomorphisms)
    {X Y : I ⥤ A} (f : X ⟶ Y) :
    ∃ (Q : I ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = f ∧ ∀ j, trivialCofibrations A (i.app j) ∧ Fibration (p.app j) := by
  let : IsIdempotentComplete A :=
    (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent A).2
      (fun _ _ _ ↦ inferInstance)
  let restrict := (Functor.whiskeringLeft I (Karoubi I) A).obj (toKaroubi I)
  let E := restrict.asEquivalence.symm
  obtain ⟨Q, a, b, fac, h⟩ := exists_pointwiseFactorization hR (E.functor.map f)
  let i := (E.unitIso.app X).hom ≫ E.inverse.map a
  let p := E.inverse.map b ≫ (E.unitIso.app Y).inv
  refine ⟨E.inverse.obj Q, i, p, ?_, fun j ↦ ?_⟩
  · calc
      i ≫ p = (E.unitIso.app X).hom ≫ E.inverse.map (a ≫ b) ≫ (E.unitIso.app Y).inv := by
        simp [i, p, Category.assoc]
      _ = f := by
        have hn := E.unitIso.hom.naturality f
        change f ≫ (E.unitIso.app Y).hom = (E.unitIso.app X).hom ≫ E.inverse.map
          (E.functor.map f) at hn
        rw [fac, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · have hj := h ((toKaroubi I).obj j)
    change trivialCofibrations A ((E.unitIso.app X).hom.app j ≫ a.app ((toKaroubi I).obj j)) ∧
      Fibration (b.app ((toKaroubi I).obj j) ≫ (E.unitIso.app Y).inv.app j)
    exact ⟨(trivialCofibrations A).comp_mem _ _ ((trivialCofibrations A).of_isIso _) hj.1,
      (fibration_iff _).2 ((fibrations A).comp_mem _ _ ((fibration_iff _).1 hj.2)
        ((fibrations A).of_isIso _))⟩

end ReedyCategory

namespace OriginalOrdinaryStrictification

/-- For an ordinary index with a Reedy Karoubi envelope, factor the actual
weighted comparison to its chosen weak fibrant replacement and strictify
in the original bifibrant nerve. -/
theorem exists_strict_of_karoubi_reedy {I : Type u} [SmallCategory I]
    {A : Type v} [Category.{w} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory (Karoubi I)} (hR : R.HasTrivialEndomorphisms)
    (hA : IsSimplicialModelCategory.{u} A)
    (f : (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (Q : I ⥤ A) (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j)),
      AreHomotopic f (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let g := cofibrantStrictification hA f
  let r := weakFibrantDiagramReplacement hA g.strict
  obtain ⟨Q, i, p, fac, h⟩ := ReedyCategory.exists_pointwiseFactorization_of_karoubi hR r.η
  have hFib (j : I) : IsFibrant (Q.obj j) := by
    let := r.fibrant j
    let := (h j).2
    exact isFibrant_of_fibration (p.app j)
  exact exists_strict_of_compatibleReplacement hA f ⟨Q, i, hFib, fun j ↦ (h j).1⟩

end OriginalOrdinaryStrictification

end HigherToposTheory
