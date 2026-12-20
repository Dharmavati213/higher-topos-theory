module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
public import HigherToposTheory.Chapter2.CovariantModelCategory
public import Mathlib.CategoryTheory.Comma.Over.Pullback

import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HigherToposTheory.Chapter2.CovariantPerfectness
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# The simplicial structure of the covariant model category

The tensors and cotensors of the slice use the original product projection
and the pullback of the exponentiated structure map.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter leftAnodyneExtensions
    leftAnodyneExtensions_cartesianPushoutProduct leftAnodyneExtensions_initialVertex leftFibrations)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

/-- The tensor of a slice object with a simplicial set uses the structure
map carried by the first projection of the original product. -/
abbrev sliceSimplicialTensor (S K : SSet.{u}) : Over S ⥤ Over S :=
  Over.post (tensorRight K) ⋙ Over.map (fst S K)

/-- Right product by a simplicial set is adjoint to its internal hom. -/
@[expose]
def sliceSimplicialProductAdjunction (K : SSet.{u}) :
    tensorRight K ⊣ ihom K :=
  (ihom.adjunction K).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight K)

/-- The cotensor in the slice first pulls back along the first projection
and then along the unit of the product–internal-hom adjunction. -/
abbrev sliceSimplicialCotensor (S K : SSet.{u}) : Over S ⥤ Over S :=
  Over.pullback (fst S K) ⋙ Over.post (ihom K) ⋙
    Over.pullback ((sliceSimplicialProductAdjunction K).unit.app S)

/-- The ordinary adjunction between the actual slice tensor and cotensor. -/
def sliceSimplicialTensorCotensorAdjunction (S K : SSet.{u}) :
    sliceSimplicialTensor S K ⊣ sliceSimplicialCotensor S K :=
  (Over.postAdjunctionLeft (sliceSimplicialProductAdjunction K)).comp (Over.mapPullbackAdj (fst S K))

/-- Maps out of the tensor are the Book's parameterized maps over the
unchanged base, with the literal product as their domain. -/
def sliceSimplicialTensorHomEquiv (A B : Over S) (K : SSet.{u}) :
    ((sliceSimplicialTensor S K).obj A ⟶ B) ≃ SliceParameterizedMap A B K where
  toFun f := ⟨f.left, f.w⟩
  invFun f := Over.homMk f.val f.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

/-- The section space of the structure map identifies with the simplicial Hom
object of the existing enrichment, acting by the actual parameterized map. -/
def sliceSimplicialSectionIso (A B : Over S) :
    sectionSpace B.hom A.hom ≅ sliceEnrichedMapping A B :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    (SSet.yonedaEquiv.symm.trans (sectionSpaceHomEquiv B.hom A.hom (SSet.stdSimplex.obj d.unop))))
    (by
      intro d e r
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      change (sectionSpaceHomEquiv B.hom A.hom _
        (SSet.yonedaEquiv.symm ((sectionSpace B.hom A.hom).map r x))).val =
        A.left ◁ SSet.stdSimplex.map r.unop ≫
          (sectionSpaceHomEquiv B.hom A.hom _ (SSet.yonedaEquiv.symm x)).val
      have hr : SSet.stdSimplex.map r.unop ≫ SSet.yonedaEquiv.symm x =
          SSet.yonedaEquiv.symm ((sectionSpace B.hom A.hom).map r x) := by
        simpa only [Quiver.Hom.op_unop] using
          SSet.yonedaEquiv_symm_naturality_left (X := sectionSpace B.hom A.hom) r.unop x
      rw [← hr]
      exact sectionSpaceHomEquiv_comp_parameter B.hom A.hom _ _)

/-- The actual slice Hom simplicial set represents the tensor parameter. -/
def sliceSimplicialMappingHomEquiv (A B : Over S) (K : SSet.{u}) :
    (K ⟶ sliceEnrichedMapping A B) ≃ ((sliceSimplicialTensor S K).obj A ⟶ B) :=
  ((Iso.refl K).homCongr (sliceSimplicialSectionIso A B).symm).trans
    ((sectionSpaceHomEquiv B.hom A.hom K).trans (sliceSimplicialTensorHomEquiv A B K).symm)

/-- The actual map of slice tensors takes the product of the original two maps. -/
abbrev sliceSimplicialTensorMap {A B : Over S} {K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L) :
    (sliceSimplicialTensor S K).obj A ⟶ (sliceSimplicialTensor S L).obj B :=
  Over.homMk (f.left ⊗ₘ g) (by
    change (f.left ⊗ₘ g) ≫ fst B.left L ≫ B.hom = fst A.left K ≫ A.hom
    rw [CartesianMonoidalCategory.tensorHom_fst_assoc, Over.w])

private theorem leftAnodyneExtensions_tensorParameter (X : SSet.{u}) {K L : SSet.{u}}
    {g : K ⟶ L} (hg : leftAnodyneExtensions g) : leftAnodyneExtensions (X ◁ g) := by
  let : (tensorRight K).IsLeftAdjoint := (sliceSimplicialProductAdjunction K).isLeftAdjoint
  let : (tensorRight L).IsLeftAdjoint := (sliceSimplicialProductAdjunction L).isLeftAdjoint
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) ((curriedTensor SSet).flip.obj K) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorRight K))
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) ((curriedTensor SSet).flip.obj L) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorRight L))
  exact leftAnodyneExtensions_cartesianPushoutProduct hg
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet) (initial.to X) g initialIsInitial)

/-- Projection off the simplex factor is the original slice map of
HTT Proposition 2.1.4.8. Its section is given by the initial vertex. -/
theorem covariantHEquivalences_tensorStdSimplexProjection (A : Over S) (n : ℕ) :
    covariantHEquivalences S (Over.homMk (fst A.left (Δ[n] : SSet.{u})) rfl :
      (sliceSimplicialTensor S (Δ[n] : SSet.{u})).obj A ⟶ A) := by
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let P : (sliceSimplicialTensor S (Δ[n] : SSet.{u})).obj A ⟶ A := Over.homMk (fst _ _) rfl
  let e : A ⟶ (sliceSimplicialTensor S (Δ[0] : SSet.{u})).obj A :=
    Over.homMk (CartesianMonoidalCategory.lift (𝟙 A.left) (SSet.stdSimplex.isTerminalObj₀.from _))
      (by simp)
  have he : IsIso e.left := by
    refine ⟨fst _ _, ?_, ?_⟩
    · exact CartesianMonoidalCategory.lift_fst _ _
    · apply CartesianMonoidalCategory.hom_ext <;> simp [e]
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let hPerfect := isPerfectMorphismClass_covariantHEquivalences S
  let : (covariantHEquivalences S).HasTwoOutOfThreeProperty := hPerfect.twoOutOfThree
  have hl := leftAnodyneExtensions_tensorParameter A.left (leftAnodyneExtensions_initialVertex n)
  have hw : covariantHEquivalences S (e ≫ sliceSimplicialTensorMap (𝟙 A) j) := by
    apply covariantHEquivalences_of_isLeftAnodyne
    apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    change leftAnodyneExtensions (e.left ≫ (𝟙 A.left ⊗ₘ j))
    rw [id_tensorHom]
    change leftFibrations.llp (e.left ≫ A.left ◁ j)
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) hl
  apply (covariantHEquivalences S).of_precomp _ _ hw
  have h : (e ≫ sliceSimplicialTensorMap (𝟙 A) j) ≫ P = 𝟙 A := by
    apply Over.OverMorphism.ext
    change e.left ≫ (𝟙 A.left ⊗ₘ j) ≫ fst A.left Δ[n] = 𝟙 A.left
    rw [CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
    exact CartesianMonoidalCategory.lift_fst _ _
  rw [h]
  exact hPerfect.containsIsomorphisms _ inferInstance

end

end HigherToposTheory
