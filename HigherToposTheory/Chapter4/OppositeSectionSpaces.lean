module

public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Simplicial opposite of sections

Reversing simplices carries a section family over a diagram to the
corresponding family over the opposite diagram. This is an isomorphism on
the actual section spaces and intertwines both restriction of the probe
and postcomposition over the base.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev O := SSet.opFunctor.{u}

private abbrev opFF : (O.{u}).FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor

private abbrev opProduct (B T : SSet.{u}) := Functor.Monoidal.μIso O B T

private theorem opProduct_fst (B T : SSet.{u}) :
    (opProduct B T).hom ≫ O.map (fst B T) = fst B.op T.op := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b, t⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
private def sectionFamilyOpEquiv {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (T : SSet.{u}) :
    {f : B ⊗ T ⟶ E // f ≫ p = fst B T ≫ b} ≃
      {f : B.op ⊗ T.op ⟶ E.op // f ≫ O.map p = fst B.op T.op ≫ O.map b} :=
  ((opFF.homEquiv : (B ⊗ T ⟶ E) ≃ ((B ⊗ T).op ⟶ E.op)).trans
    (Iso.homCongr (opProduct B T).symm (Iso.refl E.op))).subtypeEquiv (fun f ↦ by
    change f ≫ p = fst B T ≫ b ↔
      (((opProduct B T).hom ≫ O.map f) ≫ 𝟙 E.op) ≫ O.map p = fst B.op T.op ≫ O.map b
    rw [Category.comp_id, Category.assoc, ← O.map_comp, ← opProduct_fst B T,
      Category.assoc, ← O.map_comp, cancel_epi]
    exact ⟨congrArg O.map, opFF.map_injective⟩)

private def sectionOpTests {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (T : SSet.{u}) :
    (T ⟶ sectionSpace p b) ≃ (T.op ⟶ sectionSpace (O.map p) (O.map b)) :=
  (sectionSpaceHomEquiv p b T).trans <|
    (sectionFamilyOpEquiv p b T).trans (sectionSpaceHomEquiv (O.map p) (O.map b) T.op).symm

private theorem sectionOpTests_val {E S B T : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (f : T ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv (O.map p) (O.map b) T.op (sectionOpTests p b T f)).val =
      (opProduct B T).hom ≫ O.map (sectionSpaceHomEquiv p b T f).val := by
  simp only [sectionOpTests, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ((opProduct B T).hom ≫ O.map _) ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem sectionOpTests_parameter {E S B T U : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (k : T ⟶ U) (f : U ⟶ sectionSpace p b) :
    sectionOpTests p b T (k ≫ f) = O.map k ≫ sectionOpTests p b U f := by
  apply (sectionSpaceHomEquiv (O.map p) (O.map b) T.op).injective
  apply Subtype.ext
  rw [sectionOpTests_val, sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter,
    sectionOpTests_val, O.map_comp]
  simp only [opProduct, Functor.Monoidal.μIso_hom]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc]

private def sectionSpaceOpHom {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) :
    (sectionSpace p b).op ⟶ sectionSpace (O.map p) (O.map b) :=
  sectionOpTests p b _ (𝟙 (sectionSpace p b))

private theorem sectionSpaceOpHom_probe {E S B T : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (f : T ⟶ sectionSpace p b) :
    O.map f ≫ sectionSpaceOpHom p b = sectionOpTests p b T f := by
  rw [sectionSpaceOpHom, ← sectionOpTests_parameter, Category.comp_id]

private theorem sectionSpaceOpHom_isIso {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) :
    IsIso (sectionSpaceOpHom p b) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := SSet.opFunctorCompOpFunctorIso.app T
  let L : (T.op ⟶ sectionSpace p b) ≃ (T ⟶ (sectionSpace p b).op) :=
    opFF.homEquiv.trans (Iso.homCongr e (Iso.refl _))
  let R : (T.op ⟶ sectionSpace p b) ≃ (T ⟶ sectionSpace (O.map p) (O.map b)) :=
    (sectionOpTests p b T.op).trans (Iso.homCongr e (Iso.refl _))
  have h (f : T ⟶ (sectionSpace p b).op) : R (L.symm f) = f ≫ sectionSpaceOpHom p b := by
    let f' := L.symm f
    have hf : L f' = f := L.apply_symm_apply f
    rw [← hf]
    change (e.inv ≫ sectionOpTests p b T.op f' ≫ 𝟙 _) =
      (e.inv ≫ O.map f' ≫ 𝟙 _) ≫ sectionSpaceOpHom p b
    rw [Category.comp_id, Category.comp_id, Category.assoc, sectionSpaceOpHom_probe]
  have he := (L.symm.trans R).bijective
  change Function.Bijective (fun f ↦ R (L.symm f)) at he
  exact (funext h) ▸ he

/-- The opposite of a section space is the section space of the reversed
map over the reversed diagram. -/
def sectionSpaceOpIso {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) :
    (sectionSpace p b).op ≅ sectionSpace (SSet.opFunctor.map p) (SSet.opFunctor.map b) :=
  @asIso _ _ _ _ (sectionSpaceOpHom p b) (sectionSpaceOpHom_isIso p b)

private theorem sectionOpTests_restriction {E S A B T : SSet.{u}} (p : E ⟶ S)
    (b : B ⟶ S) (i : A ⟶ B) (f : T ⟶ sectionSpace p b) :
    sectionOpTests p (i ≫ b) T (f ≫ sectionSpaceRestriction i p b) =
      sectionOpTests p b T f ≫ sectionSpaceRestrictTo (O.map p) (O.map i) (O.map_comp i b).symm := by
  apply (sectionSpaceHomEquiv (O.map p) (O.map (i ≫ b)) T.op).injective
  apply Subtype.ext
  rw [sectionOpTests_val, sectionSpaceHomEquiv_comp_restriction,
    sectionSpaceHomEquiv_restrictTo, sectionOpTests_val, O.map_comp]
  simp only [opProduct, Functor.Monoidal.μIso_hom]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc]

/-- The comparison with opposite sections commutes with the actual
restriction along a change of diagram. -/
theorem sectionSpaceOpIso_restriction {E S A B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B) :
    SSet.opFunctor.map (sectionSpaceRestriction i p b) ≫ (sectionSpaceOpIso p (i ≫ b)).hom =
      (sectionSpaceOpIso p b).hom ≫ sectionSpaceRestrictTo (SSet.opFunctor.map p) (SSet.opFunctor.map i)
        (SSet.opFunctor.map_comp i b).symm := by
  change O.map (sectionSpaceRestriction i p b) ≫ sectionSpaceOpHom p (i ≫ b) =
    sectionOpTests p b _ (𝟙 _) ≫ _
  rw [sectionSpaceOpHom_probe, ← Category.id_comp (sectionSpaceRestriction i p b)]
  exact sectionOpTests_restriction p b i (𝟙 _)

private theorem sectionOpTests_postcompose {E E' S B T : SSet.{u}} (p : E ⟶ S)
    (p' : E' ⟶ S) (g : E ⟶ E') (hg : g ≫ p' = p) (b : B ⟶ S)
    (f : T ⟶ sectionSpace p b) :
    sectionOpTests p' b T (f ≫ sectionSpacePostcompose p p' g hg b) =
      sectionOpTests p b T f ≫ sectionSpacePostcompose (O.map p) (O.map p') (O.map g)
        (by rw [← O.map_comp, hg]) (O.map b) := by
  apply (sectionSpaceHomEquiv (O.map p') (O.map b) T.op).injective
  apply Subtype.ext
  rw [sectionOpTests_val, sectionSpaceHomEquiv_comp_postcompose,
    sectionSpaceHomEquiv_comp_postcompose, sectionOpTests_val, O.map_comp, Category.assoc]

/-- The comparison with opposite sections commutes with postcomposition
by a map over the original base. -/
theorem sectionSpaceOpIso_postcompose {E E' S B : SSet.{u}} (p : E ⟶ S)
    (p' : E' ⟶ S) (g : E ⟶ E') (hg : g ≫ p' = p) (b : B ⟶ S) :
    SSet.opFunctor.map (sectionSpacePostcompose p p' g hg b) ≫ (sectionSpaceOpIso p' b).hom =
      (sectionSpaceOpIso p b).hom ≫ sectionSpacePostcompose (SSet.opFunctor.map p) (SSet.opFunctor.map p') (SSet.opFunctor.map g)
        (by rw [← SSet.opFunctor.map_comp, hg]) (SSet.opFunctor.map b) := by
  change O.map (sectionSpacePostcompose p p' g hg b) ≫ sectionSpaceOpHom p' b =
    sectionOpTests p b _ (𝟙 _) ≫ _
  rw [sectionSpaceOpHom_probe, ← Category.id_comp (sectionSpacePostcompose p p' g hg b)]
  exact sectionOpTests_postcompose p p' g hg b (𝟙 _)

/-- Simplicial reversal preserves and reflects the geometric test on
section restriction. -/
theorem geometric_sectionSpaceRestriction_iff_op {E S A B : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (SSet.opFunctor.map i) (SSet.opFunctor.map p) (SSet.opFunctor.map b)) := by
  rw [← simplicialGeometricWeakEquivalences_opFunctor_map_iff,
    ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (sectionSpaceOpIso p (i ≫ b)).hom, sectionSpaceOpIso_restriction,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso, sectionSpaceRestrictTo_eq,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

end

end HigherToposTheory
