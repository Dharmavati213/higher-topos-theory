module

public import HigherToposTheory.Chapter1.CellTreeSaturation
public import HigherToposTheory.Chapter1.CompactUnderAttachments
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Compact cell subtrees

The first step of [HTT Lemma A.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=820)
(April 2017, printed p. 802) asserts that the colimit over a small lower subset
of a κ-good tree is κ-compact in the undercategory of its root. Induct on
vertices, applying closure under small colimits to the strict predecessors
and then compactness of a single cell attachment.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A]
  {S : MorphismProperty C} {X : C} {T : CellTree S X A} {κ : Cardinal.{w}}
  [Fact κ.IsRegular]

/-- The κ-good conditions on the actual cell data, as in HTT printed p. 800. -/
structure IsKappaGood (T : CellTree S X A) (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop where
  cellSource (a : A) : IsCardinalPresentable (T.cellSource a) κ
  cellTarget (a : A) : IsCardinalPresentable (T.cellTarget a) κ
  predecessors (a : A) : HasCardinalLT (Set.Iio a) κ

variable [LocallySmall.{w} C]

/-- Every vertex of a κ-good tree is κ-presentable under its root. -/
theorem IsKappaGood.isCardinalPresentable_obj (hT : T.IsKappaGood κ) (a : A) :
    IsCardinalPresentable (T.diagram.obj a) κ := by
  let : LocallySmall.{w} (Under X) := locallySmall_of_faithful (Under.forget X)
  let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize C
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let (b : Set.Iio a) : IsCardinalPresentable ((restrict T.diagram (Set.Iio a)).obj b) κ :=
      ih b.val b.property
    let : IsCardinalPresentable (colimit (restrict T.diagram (Set.Iio a))) κ :=
      isCardinalPresentable_of_isColimit _ (colimit.isColimit _) κ
        ((hasCardinalLT_arrow_iff_of_isThin _ κ (Fact.out : κ.IsRegular).aleph0_le).2
          (hT.predecessors a))
    let := hT.cellSource a
    let := hT.cellTarget a
    exact isCardinalPresentable_of_under_attachment (T.isPushout a)

/-- The actual colimit over a κ-small set of vertices, in particular over a
κ-small lower subtree, is κ-presentable in the undercategory. -/
theorem IsKappaGood.isCardinalPresentable_restrict (hT : T.IsKappaGood κ) {B : Set A}
    (hB : HasCardinalLT B κ) : IsCardinalPresentable (colimit (restrict T.diagram B)) κ := by
  let : LocallySmall.{w} (Under X) := locallySmall_of_faithful (Under.forget X)
  let (b : B) : IsCardinalPresentable ((restrict T.diagram B).obj b) κ :=
    hT.isCardinalPresentable_obj b.val
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ κ (Fact.out : κ.IsRegular).aleph0_le).2 hB)

end HigherToposTheory.CellTree
