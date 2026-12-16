import HigherToposTheory

/-!
Root-import regressions for the fat undercategory and HTT Proposition 4.2.1.6 (hub issue
#2021). Run with `lake env lean -DwarningAsError=true tests/FatUndercategory.lean` after
building the Book.

* For a vertex `x : Δ⁰ ⟶ C`, the fat undercategory is isomorphic to Keima Akasaka's shared
  fixed-source arrows `LeanFormalizations.Quasicategories.fixedSourceArrows x`, the vertex case
  in the shared library, compatibly with the projections to `C`. The isomorphism comes from
  `fatJoinPointIso` and the shared fat point join adjunction.
* Over a quasicategory, the fibers of `C^{p/} ⟶ C` over a vertex are Kan complexes.
* Proposition 4.2.1.6 needs no ∞-category hypothesis: the identity of any simplicial set is a
  categorical fibration.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (fixedSourceArrows fixedSourceArrowsTarget
  fixedSourceArrowsFunctor pointFatJoinMap pointFatJoinMap_onPoint pointFatJoinMap_onCylinder
  pointFatJoinCylinder pointFatJoinPoint pointFatJoinUnderLeft pointFatJoinUnderAdjunction
  pointFatJoinUnderAdjunction_homEquiv pointFatJoinUnderHomEquiv_onCylinder
  fixedSourceArrowsHomEquiv_target leftCylinderEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatUndercategoryTests

noncomputable section

/-- `Δ⁰ ⋄ T ≅ pointFatJoin T` is natural in `T`. -/
theorem fatJoinPointIso_naturality {Y Z : SSet.{u}} (f : Y ⟶ Z) :
    fatJoin.map (𝟙 Δ[0]) f ≫ (fatJoinPointIso Z).hom =
      (fatJoinPointIso Y).hom ≫ pointFatJoinMap f := by
  apply fatJoin.hom_ext
  · simp [pointFatJoinMap_onPoint]
  · rw [fatJoin.cylinder_map_assoc, fatJoinCylinder_fatJoinPointIso_hom,
      fatJoinCylinder_fatJoinPointIso_hom_assoc, pointFatJoinMap_onCylinder,
      ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [fatJoin.inr_map_assoc, fatJoinInr_fatJoinPointIso_hom,
      fatJoinInr_fatJoinPointIso_hom_assoc, pointFatJoinMap_onCylinder, ← Category.assoc,
      ← Category.assoc]
    congr 1

variable {C : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C)

/-- Fat join extensions of a vertex are maps under the shared fat point join. -/
def pointExtensionEquiv (Y : SSet.{u}) :
    { f : fatJoin Δ[0] Y ⟶ C // fatJoinInl Δ[0] Y ≫ f = p } ≃
      (pointFatJoinUnderLeft.obj Y ⟶ Under.mk p) where
  toFun f := Under.homMk ((fatJoinPointIso Y).inv ≫ f.val) (by
    change pointFatJoinPoint Y ≫ (fatJoinPointIso Y).inv ≫ f.val = p
    rw [← fatJoinInl_fatJoinPointIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    exact f.property)
  invFun g := ⟨(fatJoinPointIso Y).hom ≫ g.right, by
    rw [fatJoinInl_fatJoinPointIso_hom_assoc]
    exact Under.w g⟩
  left_inv f := Subtype.ext (Iso.hom_inv_id_assoc _ _)
  right_inv g := Under.UnderMorphism.ext (Iso.inv_hom_id_assoc _ _)

/-- Maps into the fat undercategory of a vertex are maps into the shared fixed-source arrows. -/
def pointHomEquiv (Y : SSet.{u}) :
    (Y ⟶ fatUndercategory p) ≃ (Y ⟶ fixedSourceArrows (yonedaEquiv p)) :=
  ((fatUndercategoryHomEquiv p Y).trans (pointExtensionEquiv p Y)).trans
    (pointFatJoinUnderAdjunction.homEquiv Y (Under.mk p))

theorem pointHomEquiv_naturality {Y Z : SSet.{u}} (f : Y ⟶ Z) (x : Z ⟶ fatUndercategory p) :
    pointHomEquiv p Y (f ≫ x) = f ≫ pointHomEquiv p Z x := by
  have h : pointExtensionEquiv p Y (fatUndercategoryHomEquiv p Y (f ≫ x)) =
      pointFatJoinUnderLeft.map f ≫ pointExtensionEquiv p Z (fatUndercategoryHomEquiv p Z x) := by
    apply Under.UnderMorphism.ext
    change (fatJoinPointIso Y).inv ≫ (fatUndercategoryHomEquiv p Y (f ≫ x)).val =
      pointFatJoinMap f ≫ (fatJoinPointIso Z).inv ≫ (fatUndercategoryHomEquiv p Z x).val
    rw [fatUndercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, ← fatJoinPointIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  change pointFatJoinUnderAdjunction.homEquiv Y (Under.mk p) _ = _
  rw [Equiv.trans_apply, h, Adjunction.homEquiv_naturality_left]
  rfl

/-- **The vertex case.** For `x : Δ⁰ ⟶ C`, the fat undercategory is the shared simplicial set
of arrows with source `x`. -/
def pointIso : fatUndercategory p ≅ fixedSourceArrows (yonedaEquiv p) :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun Y ↦ (pointHomEquiv p Y.unop).toIso) (fun g ↦ by
      ext x
      exact pointHomEquiv_naturality p g.unop x))

-- Under the isomorphism, the projection is the shared target evaluation.
example : (pointIso p).hom ≫ fixedSourceArrowsTarget (yonedaEquiv p) =
    fatUndercategoryProjection p := by
  change pointHomEquiv p _ (𝟙 _) ≫ _ = _
  rw [← fixedSourceArrowsHomEquiv_target, pointHomEquiv, Equiv.trans_apply,
    pointFatJoinUnderAdjunction_homEquiv]
  refine (congrArg (leftCylinderEndpoint 1 _ ≫ ·)
    (pointFatJoinUnderHomEquiv_onCylinder (X := Under.mk p) _)).trans ?_
  rw [← fatJoinInr_fatJoinPointIso_hom_assoc]
  change fatJoinInr _ _ ≫ (fatJoinPointIso _).hom ≫ (fatJoinPointIso _).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc, ← Category.id_comp (fatUndercategoryProjection p),
    fatUndercategoryProjection_homEquiv]

end

-- Over a quasicategory, the fiber of `C^{p/} ⟶ C` over a vertex is a Kan complex.
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (c : (Δ[0] : SSet.{u}) ⟶ C) :
    (pullback (fatUndercategoryProjection p) c).KanComplex :=
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)) c

-- Proposition 4.2.1.6 needs no ∞-category hypothesis: the identity of `∂Δ²` is a categorical
-- fibration, so restriction along `∂Δ¹ ⊆ Δ¹` gives a left fibration.
example (p : (Δ[1] : SSet.{u}) ⟶ ∂Δ[2]) :
    IsLeftFibration (fatUndercategoryRelativeComparison (boundary.{u} 1).ι p (𝟙 _)) :=
  isLeftFibration_fatUndercategoryRelativeComparison _ p _ (categoricalFibrations.id_mem _)

end FatUndercategoryTests
