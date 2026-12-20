module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter1.CellTreeSaturation
public import Mathlib.CategoryTheory.Presentable.CardinalFilteredPresentation
import all HigherToposTheory.Chapter1.CellTreeSaturation
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Generators from a local filtered-subcolimit condition

The sufficient direction at a fixed cardinal in
[HTT Proposition A.2.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=837)
(April 2017, printed pp. 819–820). The restricted colimits form a diagram
with the actual maps induced by inclusions of index sets.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]

/-- Condition `(2′τ)` of HTT Proposition A.2.6.5 at a fixed regular cardinal `τ`. -/
@[expose]
def ContainsSmallFilteredSubcolimits (P : ObjectProperty C) (κ τ : Cardinal.{w})
    [Fact κ.IsRegular] [Fact τ.IsRegular] : Prop :=
  ∀ (A : Type w) [PartialOrder A] [IsCardinalFiltered A τ] (F : A ⥤ C),
    (∀ a, IsCardinalPresentable (F.obj a) τ) →
    ∀ (c : Cocone F), IsColimit c → P c.pt →
    ∀ (S : Set A), HasCardinalLT S τ →
    ∃ (B : Set A), S ⊆ B ∧ HasCardinalLT B τ ∧ IsCardinalFiltered B κ ∧
      P (colimit (CellTree.restrict F B))

open CellTree

/-- The actual permitted restricted colimits give a `τ`-filtered presentation of the
original colimit by ambient `τ`-presentable objects in `P`. -/
theorem colimitsOfShape_of_containsSmallFilteredSubcolimits [LocallySmall.{w} C]
    {P : ObjectProperty C} {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hP : ContainsSmallFilteredSubcolimits P κ τ)
    {A : Type w} [PartialOrder A] [IsCardinalFiltered A τ] (F : A ⥤ C)
    (hF : ∀ a, IsCardinalPresentable (F.obj a) τ)
    {c : Cocone F} (hc : IsColimit c) (hcP : P c.pt) :
    ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J τ),
      (P ⊓ isCardinalPresentable C τ).colimitsOfShape J c.pt := by
  let J := {B : Set A // HasCardinalLT B τ ∧ IsCardinalFiltered B κ ∧
    P (colimit (restrict F B))}
  have exists_stage (S : Set A) (hS : HasCardinalLT S τ) : ∃ j : J, S ⊆ j.val := by
    obtain ⟨B, hSB, hB, hFiltered, hBP⟩ := hP A F hF c hc hcP S hS
    exact ⟨⟨B, hB, hFiltered, hBP⟩, hSB⟩
  let : IsCardinalFiltered J τ :=
    ⟨fun G hG ↦ by
      obtain ⟨j, hj⟩ := exists_stage (⋃ i, (G.obj i).val)
        (hasCardinalLT_iUnion _ (hasCardinalLT_of_hasCardinalLT_arrow hG)
          fun i ↦ (G.obj i).property.1)
      exact ⟨{pt := j, ι.app := fun i ↦ homOfLE ((Set.subset_iUnion _ i).trans hj)}⟩⟩
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let : IsDirectedOrder J :=
    ⟨fun i j ↦ ⟨IsFiltered.max i j, leOfHom (IsFiltered.leftToMax i j),
      leOfHom (IsFiltered.rightToMax i j)⟩⟩
  let s : J → Set A := Subtype.val
  let hs : Monotone s := fun _ _ h ↦ h
  let π : (Set.univ : Set A) ≃o A :=
    { toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ Set.mem_univ _)
      map_rel_iff' := Iff.rfl }
  let c' : Cocone (restrict F Set.univ) := c.whisker π.equivalence.functor
  have hc' : IsColimit c' :=
    (Functor.Final.isColimitWhiskerEquiv π.equivalence.functor c).symm hc
  let d := stageCocone F s hs (fun _ ↦ Set.subset_univ _)
  have hd : IsColimit d := isColimit_stageCocone F s hs _ (fun a ↦ by
    obtain ⟨j, hj⟩ := exists_stage {a.val} (hasCardinalLT_of_finite _ τ (Fact.out : τ.IsRegular).aleph0_le)
    exact ⟨j, hj rfl⟩)
  let presentation : (P ⊓ isCardinalPresentable C τ).ColimitOfShape J d.pt :=
    { diag := stageDiagram F s hs
      ι := d.ι
      isColimit := hd
      prop_diag_obj := fun j ↦
        ⟨j.property.2.2, by
          let (b : j.val) : IsCardinalPresentable ((restrict F j.val).obj b) τ := hF b.val
          exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) τ
            ((hasCardinalLT_arrow_iff_of_isThin _ τ (Fact.out : τ.IsRegular).aleph0_le).2 j.property.1)⟩ }
  exact ⟨J, inferInstance, inferInstance, ⟨presentation.ofIso
    ((colimit.isColimit _).coconePointUniqueUpToIso hc')⟩⟩

/-- Fixed-cardinal sufficiency in HTT A.2.6.5. Choose a small family of representatives
of the ambient `τ`-presentable objects lying in `P`. -/
theorem isKappaAccessibleSubcategory_of_containsSmallFilteredSubcolimits
    {P : ObjectProperty C} {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    [HasCardinalFilteredGenerator C τ] (hκτ : κ ≤ τ)
    (hClosed : ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ],
      P.IsClosedUnderColimitsOfShape J)
    (hP : ContainsSmallFilteredSubcolimits P κ τ) :
    IsKappaAccessibleSubcategory P τ := by
  classical
  have hSmall : ObjectProperty.EssentiallySmall.{w} (P ⊓ isCardinalPresentable C τ) :=
    ObjectProperty.EssentiallySmall.of_le inf_le_right
  obtain ⟨G, hG, hGP, hC⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w}
    (P ⊓ isCardinalPresentable C τ)
  obtain ⟨Q, _, hQ⟩ := HasCardinalFilteredGenerator.exists_generator C τ
  refine ⟨fun J _ _ ↦ by
    let := IsCardinalFiltered.of_le J hκτ
    exact hClosed J, ⟨G, hG, hGP.trans inf_le_left, fun X hXP ↦ ?_⟩⟩
  obtain ⟨A, _, _, ⟨a⟩⟩ := hQ.exists_colimitsOfShape X
  obtain ⟨I, _, _, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed A τ
  let b := a.reindex e
  obtain ⟨J, _, _, hJ⟩ := colimitsOfShape_of_containsSmallFilteredSubcolimits hP b.diag
    (fun i ↦ hQ.le_isCardinalPresentable _ (b.prop_diag_obj i)) b.isColimit hXP
  exact ⟨J, inferInstance, inferInstance, by
    simpa only [ObjectProperty.colimitsOfShape_isoClosure] using
      ObjectProperty.colimitsOfShape_monotone J hC X hJ⟩

end HigherToposTheory
