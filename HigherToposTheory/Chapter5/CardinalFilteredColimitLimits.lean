module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Limits.ColimitLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Small ordinary limits of filtered simplicial colimits

The small-limit comparison in types comes from the cone of evaluations
defining the limit functor. Simplicial colimits are computed degree by
degree, so the comparison applies to the actual simplicial colimit functor.
In particular it identifies the colimit of a pointwise product
with the product of the factor colimits along their original colimit legs.

This is the ordinary simplicial comparison toward the filtered colimits
of spaces in [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
-/

public section

open CategoryTheory Limits

universe u v w w'

namespace HigherToposTheory

noncomputable section

variable {J : Type v} [SmallCategory J] {κ : Cardinal.{v}} [Fact κ.IsRegular]
  [IsCardinalFiltered J κ] [HasColimitsOfShape J (Type u)]
variable {K : Type w} [Category.{w'} K] [HasLimitsOfShape K (Type u)]

private def evaluationLimitCone : Cone (evaluation K (Type u)) where
  pt := lim
  π :=
    { app k := lim.π k
      naturality k l f := by
        apply NatTrans.ext
        funext X
        change 𝟙 _ ≫ limit.π X l = limit.π X k ≫ X.map f
        rw [Category.id_comp]
        exact (limit.w X f).symm }

private def isLimit_evaluationLimitConeAt (X : K ⥤ Type u) :
    IsLimit (((evaluation (K ⥤ Type u) (Type u)).obj X).mapCone
      (evaluationLimitCone : Cone (evaluation K (Type u)))) := by
  change IsLimit (limit.cone X)
  exact limit.isLimit X

/-- An ordinary κ-filtered colimit of types preserves limits whose shape
has fewer than κ arrows. The value universe can differ from the cardinal
universe when the requested limits and colimits exist. -/
theorem cardinalFilteredTypeColim_preservesLimitsOfShape (hK : HasCardinalLT (Arrow K) κ) :
    PreservesLimitsOfShape K (colim : (J ⥤ Type u) ⥤ Type u) := by
  apply (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim K J (Type u)).1
  refine ⟨fun {X} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  exact Functor.Accessible.Limits.isColimitMapCocone evaluationLimitCone
    isLimit_evaluationLimitConeAt κ hK c
    (fun k ↦ isColimitOfPreserves ((evaluation K (Type u)).obj k) hc)

/-- The actual simplicial colimit functor for an ordinary κ-filtered index
preserves ordinary limits whose indexing category has fewer than κ arrows. -/
theorem cardinalFilteredSimplicialColim_preservesLimitsOfShape
    (hK : HasCardinalLT (Arrow K) κ) :
    PreservesLimitsOfShape K (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) := by
  let : PreservesLimitsOfShape K (colim : (J ⥤ Type u) ⥤ Type u) :=
    cardinalFilteredTypeColim_preservesLimitsOfShape hK
  change PreservesLimitsOfShape K
    (colim : (J ⥤ SimplexCategoryᵒᵖ ⥤ Type u) ⥤ (SimplexCategoryᵒᵖ ⥤ Type u))
  infer_instance

variable {I : Type u}

/-- The canonical comparison for a κ-small family of diagrams in
simplicial sets. -/
def cardinalFilteredSimplicialColimProductIso (hI : HasCardinalLT I κ)
    (F : I → J ⥤ SSet.{u}) :
    colimit (∏ᶜ F) ≅ ∏ᶜ (fun i ↦ colimit (F i)) := by
  let : PreservesLimitsOfShape (Discrete I) (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) :=
    cardinalFilteredSimplicialColim_preservesLimitsOfShape
      ((hasCardinalLT_arrow_discrete_iff κ).2 hI)
  exact PreservesProduct.iso (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) F

/-- The comparison at each original stage and each projection uses the
actual colimit leg of that coordinate. -/
@[reassoc]
theorem cardinalFilteredSimplicialColimProductIso_ι_π (hI : HasCardinalLT I κ)
    (F : I → J ⥤ SSet.{u}) (j : J) (i : I) :
    colimit.ι (∏ᶜ F) j ≫ (cardinalFilteredSimplicialColimProductIso hI F).hom ≫
      Pi.π (fun k ↦ colimit (F k)) i = (Pi.π F i).app j ≫ colimit.ι (F i) j := by
  change colimit.ι (∏ᶜ F) j ≫ piComparison (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) F ≫
    Pi.π _ i = _
  rw [piComparison_comp_π, colim_map, ι_colimMap]

end

end HigherToposTheory
