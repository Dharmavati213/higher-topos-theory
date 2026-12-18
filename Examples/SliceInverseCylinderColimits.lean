module

import HigherToposTheory.Chapter3.SliceInverseCylinderColimits
import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import Mathlib.CategoryTheory.Limits.Over

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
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

private theorem projection_has_no_strict_leftInverse (r : base ⟶ total) :
    p ≫ r ≠ 𝟙 total := by
  intro h
  let v : point ⟶ base := stdSimplex.δ (1 : Fin 2) ≫ pushout.inl endOfLeft startOfRight
  let sectionAt (x : parameter _⦋0⦌) : point ⟶ total := lift v (SSet.const x)
  have hSection (x : parameter _⦋0⦌) : sectionAt x = v ≫ r := by
    calc
      sectionAt x = sectionAt x ≫ p ≫ r := by rw [h, Category.comp_id]
      _ = v ≫ r := by
        change lift v (SSet.const x) ≫ fst _ _ ≫ r = v ≫ r
        rw [CartesianMonoidalCategory.lift_fst_assoc]
  have hc := congrArg (fun m : point ⟶ total ↦ m ≫ snd base parameter)
    ((hSection coherentIso.x₀).trans (hSection coherentIso.x₁).symm)
  change SSet.const coherentIso.x₀ = SSet.const coherentIso.x₁ at hc
  have hv := congrArg (fun m : point ⟶ parameter ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv m).obj 0)) hc
  simp only [SSet.yonedaEquiv_const] at hv
  exact Bool.false_ne_true hv

-- Over the original pushout of two standard intervals, the inverse is the
-- chosen section and the resulting cylinder has distinct endpoint maps.
example : ∃ (r : base ⟶ total) (H : total ⊗ parameter ⟶ total),
    r = sectionMap ∧ lift (𝟙 total) (SSet.const coherentIso.x₀) ≫ H = p ≫ r ∧
    lift (𝟙 total) (SSet.const coherentIso.x₁) ≫ H = 𝟙 total ∧
    lift (𝟙 total) (SSet.const coherentIso.x₀) ≫ H ≠
      lift (𝟙 total) (SSet.const coherentIso.x₁) ≫ H := by
  have right : IsRightFibration p := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst base _ (monomorphisms.infer_property _)
  have allCartesian := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 right).2
  let e : (Δ[1] : SSet.{0}) ⟶ parameter := SSet.yonedaEquiv.symm coherentIso.hom.edge
  obtain ⟨r, H, hR, _, _, _, h₀, h₁, _⟩ :=
    SliceLeftInverseCylinder.exists_cartesianCylinder_of_identityTest
      e (dataOn (Over.mk (𝟙 base))) (fun _ ↦ allCartesian _)
  have hSection : r = sectionMap := by
    rw [hR]
    change (pullback.lift (𝟙 base) (𝟙 base) _ ≫ pullback.snd (𝟙 base) (𝟙 base)) ≫
      sectionMap = sectionMap
    rw [pullback.lift_snd, Category.id_comp]
  exact ⟨r, H, hSection, h₀, h₁, fun h ↦ projection_has_no_strict_leftInverse r (h₀.symm.trans (h.trans h₁))⟩

end SliceInverseCylinderColimitExamples
