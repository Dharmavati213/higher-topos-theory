module

public import HigherToposTheory.Chapter4.OvercategoryFiberSections
public import HigherToposTheory.Chapter5.DiagramSliceConeComparison
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts

/-!
# Fixed-apex fibers of diagram cone comparisons

The comparison over the original apex restricts to the actual change of ambient
category followed by transport along the chosen homotopy of diagrams.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

variable {C D K : SSet.{v}} {p : K ⟶ C} {d : K ⟶ D}
  (F : C ⟶ D) {h : SSet.Homotopy (p ≫ F) d}

/-- Pulling a cone over the original source and then fixing its apex gives the strict
fixed-apex cone fiber at the image of the apex. -/
def coneComparisonTargetFiberIso (x : C _⦋0⦌) :
    pullback (pullback.snd (simplicialOvercategoryProjection d) F) (SSet.const x : Δ[0] ⟶ C) ≅
      simplicialOvercategoryFiber d (SSet.const (F.app (op ⦋0⦌) x)) :=
  pullbackLeftPullbackSndIso (simplicialOvercategoryProjection d) F (SSet.const x) ≪≫
    pullback.congrHom rfl (SSet.const_comp x F)

theorem coneComparisonTargetFiberIso_fst (x : C _⦋0⦌) :
    (coneComparisonTargetFiberIso (d := d) F x).hom ≫
      pullback.fst (simplicialOvercategoryProjection d)
        (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D) =
      pullback.fst _ (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ≫
        pullback.fst (simplicialOvercategoryProjection d) F := by
  have hfst {a b : (Δ[0] : SSet.{v}) ⟶ D} (hab : a = b) :
      (pullback.congrHom (rfl : simplicialOvercategoryProjection d = _) hab).hom ≫
        pullback.fst (simplicialOvercategoryProjection d) b =
          pullback.fst (simplicialOvercategoryProjection d) a := by
    subst b
    simp
  rw [coneComparisonTargetFiberIso, Iso.trans_hom, Category.assoc, hfst,
    pullbackLeftPullbackSndIso_hom_fst]

/-- The fixed-apex fiber of the actual cone comparison applies the functor, then
postcomposes with the cylinder, at the image of the apex. -/
theorem Postcomposition.coneComparison_fiber (t : Postcomposition h) (x : C _⦋0⦌) :
    vertexFiberMap _ _ (t.coneComparison F).left (t.coneComparison F).w (SSet.const x : Δ[0] ⟶ C) ≫
      (coneComparisonTargetFiberIso (d := d) F x).hom =
      overcategoryApexFiberChange p x (𝟙 K) F (Category.id_comp (p ≫ F)) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (SSet.const (F.app (op ⦋0⦌) x)) := by
  apply pullback.hom_ext
  · rw [Category.assoc, coneComparisonTargetFiberIso_fst]
    change (pullback.lift
      (pullback.fst (simplicialOvercategoryProjection p) (SSet.const x) ≫ (t.coneComparison F).left)
      _ _) ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst_assoc, Category.assoc, t.coneComparison_left_fst]
    conv_rhs => rw [Category.assoc, vertexFiberMap, pullback.lift_fst, ← Category.assoc,
      overcategoryApexFiberChange, fibreMapOfSquare_fst, Category.assoc]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end

end HigherToposTheory.DiagramSliceAdjunction
