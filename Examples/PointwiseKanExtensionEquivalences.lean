module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceIsoClass_eq_of_coherentCylinder)
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.EquivalenceExamples

noncomputable section

private abbrev Point := (Δ[0] : SSet.{3})
private abbrev Interval := coherentIso.{3}
private abbrev Total := Interval ⊗ Interval
private abbrev x : Interval _⦋0⦌ := coherentIso.x₀
private abbrev y : Interval _⦋0⦌ := coherentIso.x₁

private abbrev g : Point ⟶ Interval := coherentIso.sourceInclusion
private def allVertices : ObjectProperty Point.HomotopyCategory := fun _ ↦ True
private def sourceOnly : ObjectProperty Interval.HomotopyCategory :=
  fun c ↦ c = HomotopyCategory.mk x

private abbrev A := (fullSubcategory Point allVertices : SSet.{3})
private abbrev A' := (fullSubcategory Interval sourceOnly : SSet.{3})

private def g₀ : A ⟶ A' := SSet.Subcomplex.lift ((fullSubcategory Point allVertices).ι ≫ g) (by
  rintro n _ ⟨a, rfl⟩
  rw [mem_fullSubcategory_obj]
  intro v
  let z := (fullSubcategory Point allVertices).ι.app n a
  have h := ConcreteCategory.congr_hom (g.naturality v.op) z
  change g.app (op ⦋0⦌) (Point.map v.op z) = Interval.map v.op (g.app n z) at h
  change HomotopyCategory.mk (Interval.map v.op (g.app n z)) = HomotopyCategory.mk x
  rw [← h, show g = SSet.const x from coherentIso.sourceInclusion_eq_const]
  rfl)

private theorem square :
    (fullSubcategory Point allVertices).ι ≫ g = g₀ ≫ (fullSubcategory Interval sourceOnly).ι :=
  (SSet.Subcomplex.lift_ι _ _).symm

private def g₀Inverse : A' ⟶ A :=
  SSet.const (⟨stdSimplex.obj₀Equiv.symm 0, (mem_fullSubcategory_obj_zero allVertices _).2 trivial⟩ :
    A _⦋0⦌)

private def fullSourceIso : A ≅ A' where
  hom := g₀
  inv := g₀Inverse
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory Point allVertices).ι).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory Interval sourceOnly).ι).1
    rw [Category.assoc, ← square, Category.id_comp,
      show g = SSet.const x from coherentIso.sourceInclusion_eq_const]
    simp only [SSet.comp_const]
    apply (coherentIso.homEquivVertices _).injective
    funext v
    have hv : v.val = x := HomotopyCategory.objEquiv.symm.injective
      ((mem_fullSubcategory_obj_zero sourceOnly v.val).1 v.property)
    change x.obj 0 = v.val.obj 0
    rw [hv]

private theorem target_not_hit (z : Point _⦋0⦌) : g.app (op ⦋0⦌) z ≠ y := by
  intro h
  rw [show g = SSet.const x from coherentIso.sourceInclusion_eq_const] at h
  change x = y at h
  have hl := congrArg (fun v : Interval _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h
  cases hl

private abbrev projection : Total ⟶ Interval := fst _ _
private abbrev diagonal : Interval ⟶ Total := lift (𝟙 _) (𝟙 _)
private abbrev alternate : Interval ⟶ Total := lift (SSet.const x) (𝟙 _)

private instance : InnerFibration projection :=
  ⟨fun _ _ k hk ↦ coherentIso.rlp_cylinder_fst Interval k
    (innerHornInclusions_le_monomorphisms k hk)⟩

private instance : Total.Quasicategory := quasicategory_of_innerFibration projection

private theorem diagonal_iso_alternate :
    Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv Interval Total diagonal) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv Interval Total alternate)) := by
  let H : Interval ⊗ Interval ⟶ Total := lift coherentIso.sourceContraction (fst _ _)
  have h₀ : lift (𝟙 _) (SSet.const x) ≫ H = alternate := by
    dsimp only [H]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, coherentIso.sourceContraction_equations.1, lift_fst]
    · simp only [Category.assoc, lift_snd, lift_fst]
  have h₁ : lift (𝟙 _) (SSet.const y) ≫ H = diagonal := by
    dsimp only [H]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, coherentIso.sourceContraction_equations.2.1, lift_fst]
    · simp only [Category.assoc, lift_snd, lift_fst]
  exact Quotient.exact (functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁).symm

private abbrev kanOnPoint : Prop :=
  IsPointwiseRelativeLeftKanExtension allVertices
    ((fullSubcategory Point allVertices).ι ≫ (g ≫ diagonal)) projection
    ((g ≫ diagonal) ≫ projection) (g ≫ diagonal)

private abbrev kanOnInterval (F : Interval ⟶ Total) : Prop :=
  IsPointwiseRelativeLeftKanExtension sourceOnly
    ((fullSubcategory Interval sourceOnly).ι ≫ F) projection (F ≫ projection) F

-- The ambient equivalence misses y strictly. The image of the full inclusion
-- contains only x, so transferring the pointwise property to y uses equivalence
-- of vertices. The two equivalent interval diagrams have different base maps.
example : kanOnPoint ∧ kanOnInterval diagonal ∧ kanOnInterval alternate ∧
    (∀ z : Point _⦋0⦌, g.app (op ⦋0⦌) z ≠ y) ∧
    diagonal ≫ projection = 𝟙 Interval ∧ alternate ≫ projection = SSet.const x := by
  have hp : kanOnPoint :=
    ⟨rfl, rfl, fun z ↦ isRelativeColimitDiagram_inducedCommaCone_of_included
      (P := allVertices) (p := projection) (g ≫ diagonal) z trivial⟩
  have h₀ : SSet.categoricalEquivalences g₀ := categoricalEquivalences.of_isIso fullSourceIso.hom
  have h₁ := isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
    (F := g ≫ diagonal) (F' := diagonal) (d := 𝟙 Total) (e := 𝟙 Interval)
    (p := projection) (p' := projection) square (Category.comp_id _) (by simp)
    h₀ coherentIso.categoricalEquivalence_sourceInclusion
    (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.id_mem _)
  obtain ⟨e⟩ := diagonal_iso_alternate
  have h₂ := isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso sourceOnly projection e
  have ha := h₂.1 (h₁.1 hp)
  have hd := h₂.2 ha
  exact ⟨h₁.2 hd, hd, ha, target_not_hit, lift_fst _ _, lift_fst _ _⟩

end

end HigherToposTheory.PointwiseKanExtension.EquivalenceExamples
