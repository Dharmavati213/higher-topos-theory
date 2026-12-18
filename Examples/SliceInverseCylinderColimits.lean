module

import HigherToposTheory.Chapter3.SliceInverseCylinderColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import Mathlib.CategoryTheory.Limits.Over

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace SliceInverseCylinderColimitExamples

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev parameter := coherentIso.{0}
private abbrev endOfLeft : point ⟶ interval := stdSimplex.δ (0 : Fin 2)
private abbrev startOfRight : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
private noncomputable abbrev diagram := span endOfLeft startOfRight
private noncomputable abbrev base := pushout endOfLeft startOfRight
private noncomputable abbrev baseCocone := colimit.toOver diagram
private noncomputable abbrev total := base ⊗ parameter
private noncomputable abbrev p : total ⟶ base := fst _ _
private noncomputable abbrev sectionMap : base ⟶ total := lift (𝟙 _) (SSet.const coherentIso.x₀)
private theorem comm : p ≫ 𝟙 base = p := Category.comp_id _

private noncomputable abbrev dataOn (T : Over base) :
    SliceLeftInverseCylinder p comm coherentIso.x₀ coherentIso.x₁ T where
  inverse := pullback.snd T.hom (𝟙 base) ≫ sectionMap
  cylinder := lift (fst _ _ ≫ pullback.snd T.hom p ≫ p)
    (lift (fst _ _ ≫ pullback.snd T.hom p ≫ snd base parameter) (snd _ _) ≫
      coherentIso.sourceContraction)
  inverse_over := by simp
  cylinder_over := CartesianMonoidalCategory.lift_fst _ _
  start := by
    have hTime : lift (𝟙 (pullback T.hom p)) (SSet.const coherentIso.x₀) ≫
        lift (fst _ _ ≫ pullback.snd T.hom p ≫ snd base parameter) (snd _ _) =
        (pullback.snd T.hom p ≫ snd base parameter) ≫
          lift (𝟙 parameter) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc, hTime, Category.assoc, coherentIso.sourceContraction_equations.1]
      simp [SSet.comp_const]
  finish := by
    have hTime : lift (𝟙 (pullback T.hom p)) (SSet.const coherentIso.x₁) ≫
        lift (fst _ _ ≫ pullback.snd T.hom p ≫ snd base parameter) (snd _ _) =
        (pullback.snd T.hom p ≫ snd base parameter) ≫
          lift (𝟙 parameter) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc, hTime, Category.assoc, coherentIso.sourceContraction_equations.2.1,
        Category.comp_id]

private theorem projection_naturality {Z : SSet.{0}} (t : Z ⟶ base) {T U : Over base}
    (k : T ⟶ U) :
    ((Over.pullback t).map k).left ≫ pullback.snd U.hom t = pullback.snd T.hom t :=
  pullback.lift_snd _ _ _

private theorem inverse_compatible {T U : Over base} (k : T ⟶ U) :
    ((Over.pullback (𝟙 base)).map k).left ≫ (dataOn U).inverse = (dataOn T).inverse := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ sectionMap) (projection_naturality (𝟙 base) k))

private theorem cylinder_compatible {T U : Over base} (k : T ⟶ U) :
    (((Over.pullback p).map k).left ▷ parameter) ≫ (dataOn U).cylinder =
      (dataOn T).cylinder := by
  let m : pullback T.hom p ⟶ pullback U.hom p := ((Over.pullback p).map k).left
  have hp : m ≫ pullback.snd U.hom p = pullback.snd T.hom p := projection_naturality p k
  have hTime : (m ▷ parameter) ≫
      lift (fst _ _ ≫ pullback.snd U.hom p ≫ snd base parameter) (snd _ _) =
      lift (fst _ _ ≫ pullback.snd T.hom p ≫ snd base parameter) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hp]
    · simp
  change (m ▷ parameter) ≫ (dataOn U).cylinder = (dataOn T).cylinder
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hp]
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
    rw [← Category.assoc, hTime]

private theorem local_endpoints_ne (T : Over base) (u : point ⟶ T.left) :
    lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ (dataOn T).cylinder ≠
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ (dataOn T).cylinder := by
  let y : point ⟶ total := lift (u ≫ T.hom) (SSet.const coherentIso.x₁)
  let x := pullback.lift u y (show u ≫ T.hom = y ≫ p by simp [y])
  have hx : x ≫ pullback.snd T.hom p = y := pullback.lift_snd _ _ _
  intro h
  rw [(dataOn T).start, (dataOn T).finish] at h
  have hEval := congrArg (fun k ↦ x ≫ k ≫ snd base parameter) h
  have h₀ : x ≫ ((simplicialPullbackComparisonNatTrans p comm).app T ≫ (dataOn T).inverse) ≫
      snd base parameter = SSet.const coherentIso.x₀ := by
    simp [SSet.comp_const]
  have h₁ : x ≫ pullback.snd T.hom p ≫ snd base parameter = SSet.const coherentIso.x₁ := by
    rw [← Category.assoc, hx]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hVertices := congrArg (fun k : point ⟶ parameter ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv k).obj 0)) (h₀.symm.trans (hEval.trans h₁))
  simp only [SSet.yonedaEquiv_const] at hVertices
  exact Bool.false_ne_true hVertices

-- The colimit diagram consists of two standard intervals joined at a vertex.
-- The time-zero map in the glued cylinder collapses the walking-isomorphism
-- coordinate to its source. The time-one map retains that coordinate.
example :
    ∃ glued : SliceLeftInverseCylinder p comm coherentIso.x₀ coherentIso.x₁ baseCocone.pt,
      (∀ i : WalkingSpan, ((Over.pullback (𝟙 base)).map (baseCocone.ι.app i)).left ≫
        glued.inverse = (dataOn _).inverse) ∧
      (∀ i : WalkingSpan, (((Over.pullback p).map (baseCocone.ι.app i)).left ▷ parameter) ≫
        glued.cylinder = (dataOn _).cylinder) ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ glued.cylinder ≠
        lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ glued.cylinder := by
  obtain ⟨glued, hR, hH⟩ := SliceLeftInverseCylinder.exists_of_isColimit
    (colimit.isColimitToOver diagram) (fun _ ↦ dataOn _)
    (fun {_ _} _ ↦ inverse_compatible _) (fun {_ _} _ ↦ cylinder_compatible _)
  refine ⟨glued, hR, hH, fun h ↦ ?_⟩
  let i := WalkingSpan.left
  let T := (colimit.toCostructuredArrow diagram ⋙ CostructuredArrow.toOver diagram base).obj i
  let m : pullback T.hom p ⟶ pullback baseCocone.pt.hom p :=
    ((Over.pullback p).map (baseCocone.ι.app i)).left
  have restrictEndpoint (j : parameter _⦋0⦌) :
      m ≫ (lift (𝟙 _) (SSet.const j) ≫ glued.cylinder) =
        lift (𝟙 _) (SSet.const j) ≫ (dataOn T).cylinder := by
    have hTime : m ≫ lift (𝟙 _) (SSet.const j) =
        lift (𝟙 _) (SSet.const j) ≫ (m ▷ parameter) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hMap : (m ▷ parameter) ≫ glued.cylinder = (dataOn T).cylinder := hH i
    rw [← Category.assoc, hTime, Category.assoc, hMap]
  exact local_endpoints_ne T endOfLeft
    ((restrictEndpoint coherentIso.x₀).symm.trans
      ((congrArg (m ≫ ·) h).trans (restrictEndpoint coherentIso.x₁)))

end SliceInverseCylinderColimitExamples
