import HigherToposTheory

/-!
Root-import regressions for the second assertion of HTT Proposition 4.2.3.4
(`HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration`). Run with
`lake env lean -DwarningAsError=true tests/DiagramDecompositionTrivialFibration.lean` after
building the Book.

* **Terminal index category.** For `K` over itself, indexed by the terminal category, `K_F` is the
  right cone `K^▷`. A colimit diagram `q' : K^▷ → C`, read on `K_F`, gives a trivial Kan fibration
  from its undercategory onto the undercategory of its restriction to `K`.
* **The case `m = 0`.** Every map `[0] → [0]` is surjective, so the splice of a vertex `X_I` with
  the vertex of `Δ[0]` lies outside `K′_{X₀}`.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

universe u

namespace DiagramDecompositionTrivialFibrationTests

noncomputable section

/-! ### Terminal index category -/

/-- For `K` over itself, indexed by the terminal category, `π′` is the comparison `K^▷ → K_F`. -/
theorem coneMap_pointDiagram (K : SSet.{u}) :
    coneMap (pointDiagram K) ⟨⟨⟩⟩ = coneComparison K := by
  have e : (pointHom (pointDiagram K) ⟨⟨⟩⟩).map = 𝟙 (decompositionSSet (pointDiagram K)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly _ => rfl
    | rightOnly _ =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (pointDiagram K)) _ hs)
        (Functor.punit_ext' _ _)
    | mixed _ _ =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (pointDiagram K)) _ hs)
        (MixedData.ext_of_heq _ (Functor.punit_ext' _ _) HEq.rfl)
  change coneComparison K ≫ _ = _
  rw [e]
  exact Category.comp_id _

/-- On `K ⊆ K_F ≅ K^▷` the inverse comparison is the inclusion of `K` into `K^▷`. -/
theorem prefixInclusion_inv_coneComparison (K : SSet.{u}) :
    prefixInclusion (pointDiagram K) ≫ inv (coneComparison K) = simplicialRightConeDiagram.app K :=
  (IsIso.comp_inv_eq _).2 (simplicialJoinInl_coneComparison K).symm

example {K C : SSet.{u}} (q' : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram q') :
    trivialKanFibrations (simplicialUndercategoryChange (r := simplicialRightConeDiagram.app K ≫ q')
      (inv (coneComparison K) ≫ q') (prefixInclusion (pointDiagram K)) (𝟙 C) (by
        rw [Category.comp_id]
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ q') (prefixInclusion_inv_coneComparison K)))) :=
  trivialKanFibrations_decompositionRestrict _ _ _ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ q') (prefixInclusion_inv_coneComparison K))) fun ⟨⟨⟩⟩ ↦
      (congrArg IsColimitDiagram ((congrArg
        (fun f : simplicialRightCone K ⟶ decompositionSSet (pointDiagram K) ↦
          f ≫ inv (coneComparison K) ≫ q') (coneMap_pointDiagram K)).trans
        (IsIso.hom_inv_id_assoc _ _))).mpr hc

/-! ### The case `m = 0` -/

example {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K) (i : I)
    (y : Fin 1 →o Fin 1) :
    splice (m := 0) (vertex F i) y ∉
      (decompositionSubcomplex (joinDiagram 0 F) (joinBoundary I 0)).obj (op ⦋0 + 0 + 1⦌) := by
  intro h
  rcases (splice_mem_joinBoundary_iff (vertex F i) y).1 h with h | h
  · cases h
  · exact h fun _ ↦ ⟨0, @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _⟩

end

end DiagramDecompositionTrivialFibrationTests
