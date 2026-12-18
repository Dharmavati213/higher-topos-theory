module

import HigherToposTheory.Chapter3.CartesianStrongLeftInverse
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter3.StrongInverseStrictFibers
import LeanFormalizations.Quasicategories.CoherentCylinder
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace CartesianStrongInverseExamples

noncomputable section

private abbrev base := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev source := base ⊗ walk
private abbrev projection : source ⟶ base := fst _ _

private theorem projection_right : IsRightFibration projection := by
  intro n i hi
  exact coherentIso.rlp_cylinder_fst base _ (monomorphisms.infer_property _)

private theorem projection_cartesian : IsCartesianFibration projection :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 projection_right).1

private theorem identity_cartesian : IsCartesianFibration (𝟙 base) := isCartesianFibration_of_isIso _

private theorem allCartesian (e : base ⟶ source) : IsCartesianEdge projection e :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 projection_right).2 e

private abbrev A := MarkedSSetOver.mk (natural projection projection_cartesian) projection
private abbrev B := MarkedSSetOver.mk (natural (𝟙 base) identity_cartesian) (𝟙 base)

private def sectionMap (v : walk _⦋0⦌) : base ⟶ source := lift (𝟙 base) (SSet.const v)

private def f : A ⟶ B := (naturalOverHomEquiv projection_cartesian identity_cartesian).symm
  ⟨Over.homMk projection (Category.comp_id _), fun _ _ ↦ isCartesianEdge_of_isIso (𝟙 base) _⟩

private def r : B ⟶ A := (naturalOverHomEquiv identity_cartesian projection_cartesian).symm
  ⟨Over.homMk (sectionMap coherentIso.x₀) (lift_fst _ _), fun _ _ ↦ allCartesian _⟩

private def contractionParameter : walk ⊗ source ⟶ walk ⊗ walk :=
  lift (snd _ _ ≫ snd _ _) (fst _ _)

private def prism : walk ⊗ source ⟶ source :=
  lift (snd _ _ ≫ projection) (contractionParameter ≫ coherentIso.sourceContraction)

private def markedPrism : flat.obj walk ⊗ A.left ⟶ A.left where
  hom := prism
  map_mem _ := allCartesian _

private def family : walk ⟶ (flatMapOver A A : SSet.{0}) :=
  (flatMapOverEquiv walk A A).symm ⟨markedPrism, hom_ext (lift_fst _ _)⟩

private theorem family_transpose : (flatMapOverEquiv walk A A family).1 = markedPrism := by
  unfold family
  rw [Equiv.apply_symm_apply]

private theorem contractionParameter_vertex (v : walk _⦋0⦌) :
    ((SSet.const v : point ⟶ walk) ▷ source) ≫ contractionParameter =
      (snd point source ≫ snd base walk) ≫ lift (𝟙 walk) (SSet.const v) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [contractionParameter, Category.assoc, SSet.comp_const]

private theorem strong_left : StronglyHomotopic (f ≫ r) (𝟙 A) := by
  apply (stronglyHomotopic_iff_coherentIso _ _).2
  refine ⟨family, ?_, ?_⟩
  · apply (flatMapOverEquiv point A A).injective
    apply Subtype.ext
    rw [flatMapOverEquiv_comp_parameter, flatMapOverEquiv_vertex, family_transpose]
    apply MarkedSSet.hom_ext
    change ((SSet.const coherentIso.x₀ : point ⟶ walk) ▷ source) ≫ prism =
      snd point source ≫ projection ≫ sectionMap coherentIso.x₀
    apply CartesianMonoidalCategory.hom_ext
    · simp [prism, sectionMap, Category.assoc]
    · simp only [prism, Category.assoc, lift_snd]
      rw [← Category.assoc, contractionParameter_vertex, Category.assoc,
        coherentIso.sourceContraction_equations.1]
      simp [sectionMap, SSet.comp_const]
  · apply (flatMapOverEquiv point A A).injective
    apply Subtype.ext
    rw [flatMapOverEquiv_comp_parameter, flatMapOverEquiv_vertex, family_transpose]
    apply MarkedSSet.hom_ext
    change ((SSet.const coherentIso.x₁ : point ⟶ walk) ▷ source) ≫ prism = snd point source ≫ 𝟙 source
    rw [Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp [prism, Category.assoc]
    · simp only [prism, Category.assoc, lift_snd]
      rw [← Category.assoc, contractionParameter_vertex, Category.assoc,
        coherentIso.sourceContraction_equations.2.1, Category.comp_id]

private theorem strong_right : StronglyHomotopic (r ≫ f) (𝟙 B) := by
  have h : r ≫ f = 𝟙 B := Over.OverMorphism.ext (hom_ext (lift_fst _ _))
  rw [h]
  let : (flatMapOver B B : SSet.{0}).Quasicategory := quasicategory_flatMapOver_natural B identity_cartesian
  exact (stronglyHomotopic_iff_isomorphic_vertices _ _).2 ⟨Iso.refl _⟩

private theorem projection_vertexFibers (vertex : point ⟶ base) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w f)) vertex) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms
  exact (monomorphisms SSet.{0}).rlp.of_isPullback
    (isPullback_baseChangeMap (r := f.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w f)) vertex)
    (coherentIso.rlp_cylinder_fst base)

-- The actual strict fiber maps of the projection over the interval suffice
-- for the global Cartesian equivalence and the two strong homotopies.
example : IsCartesianEquivalence f ∧
    ∃ s : B ⟶ A, StronglyHomotopic (f ≫ s) (𝟙 A) ∧ StronglyHomotopic (s ≫ f) (𝟙 B) := by
  have h := cartesianEquivalence_tfae projection_cartesian identity_cartesian f
  exact ⟨(h.out 3 1).1 projection_vertexFibers, (h.out 3 2).1 projection_vertexFibers⟩

-- The marked projection over the interval is a Cartesian equivalence and admits a strong inverse.
example : IsCartesianEquivalence f ∧
    ∃ s : B ⟶ A, StronglyHomotopic (f ≫ s) (𝟙 A) ∧ StronglyHomotopic (s ≫ f) (𝟙 B) := by
  have criterion := isCartesianEquivalence_iff_exists_strongInverse projection_cartesian identity_cartesian f
  have h := criterion.2 ⟨r, strong_left, strong_right⟩
  exact ⟨h, criterion.1 h⟩

-- The section followed by the projection has a strong left homotopy.
-- Applying the composition argument gives the nonstrict homotopy on the total space.
example : StronglyHomotopic (f ≫ r) (𝟙 A) := by
  let : (flatMapOver A A : SSet.{0}).Quasicategory :=
    quasicategory_flatMapOver_natural A projection_cartesian
  exact stronglyHomotopic_right_of_successive_leftInverses strong_right strong_left

-- The chosen section gives a genuinely homotopic composite in the source fiber.
example : f ≫ r ≠ 𝟙 A := by
  intro h
  have hh := congrArg (fun k : A ⟶ A ↦ sectionMap coherentIso.x₁ ≫ k.left.hom ≫ snd base walk) h
  change sectionMap coherentIso.x₁ ≫ (projection ≫ sectionMap coherentIso.x₀) ≫ snd base walk =
    sectionMap coherentIso.x₁ ≫ 𝟙 source ≫ snd base walk at hh
  simp only [sectionMap, Category.assoc, lift_fst_assoc, Category.id_comp, lift_snd] at hh
  have hv := congrArg (fun k : base ⟶ walk ↦
    WalkingIso.equivBool ((k.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)) hh
  exact Bool.false_ne_true hv

-- On the strict fiber over the first vertex, a chosen section is a
-- categorical equivalence by the contraction of its composite with the projection.
example :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := r.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w r))
        (stdSimplex.δ (1 : Fin 2) : point ⟶ base)) := by
  let vertex : point ⟶ base := stdSimplex.δ (1 : Fin 2)
  have hForward := isCategoricalEquivalence_vertexFiber_of_strongInverse
    vertex f r strong_left strong_right
  exact isCategoricalEquivalence_inverseVertexFiber_of_strongLeftInverse
    vertex f r strong_left hForward

end

-- Cancel the marked projection from the section's composite over the interval.
example : IsCartesianEquivalence r := by
  let W := cartesianEquivalences base
  have hProjection : W f :=
    (isCartesianEquivalence_iff_exists_strongInverse projection_cartesian identity_cartesian f).2
      ⟨r, strong_left, strong_right⟩
  have hComp : r ≫ f = 𝟙 B := Over.OverMorphism.ext (hom_ext (lift_fst _ _))
  have hComposite : W (r ≫ f) := hComp.symm ▸ W.id_mem B
  exact W.of_postcomp r f hProjection hComposite

end CartesianStrongInverseExamples
