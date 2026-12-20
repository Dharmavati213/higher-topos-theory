module

public import HigherToposTheory.Chapter1.CellTreeTransfiniteRetracts
public import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Good cell-tree presentations

[HTT Corollary A.1.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=827),
April 2017, printed p. 809. The transfinite compact pushout sequence of
A.1.5.12 gives a cell tree with its original prefix legs. A.1.5.7 refines
that tree, preserving its colimit in the undercategory of the original root.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory
namespace CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] {S : MorphismProperty C} {X : C}

/-- A κ-good tree with a specified colimit at the original object under its root. -/
structure GoodPresentation (S : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {X : C} (Y : Under X) where
  Vertex : Type w
  [order : PartialOrder Vertex]
  [wellFounded : WellFoundedLT Vertex]
  tree : CellTree (compactArrows S κ) X Vertex
  good : tree.IsKappaGood κ
  cocone : tree.diagram ⟶ (Functor.const Vertex).obj Y
  isColimit : IsColimit (Cocone.mk Y cocone)

attribute [instance] GoodPresentation.order GoodPresentation.wellFounded

/-- The colimit on the full set of vertices has the original target under the root. -/
noncomputable def GoodPresentation.totalIso {Y : Under X} (P : GoodPresentation S κ Y) :
    colimit (restrict P.tree.diagram Set.univ) ≅ Y :=
  let e : (Set.univ : Set P.Vertex) ≃o P.Vertex :=
    { toEquiv := Equiv.Set.univ P.Vertex, map_rel_iff' := Iff.rfl }
  (colimit.isColimit _).coconePointUniqueUpToIso
    (P.isColimit.whiskerEquivalence (OrderIso.equivalence e))

@[reassoc (attr := simp)]
theorem GoodPresentation.ι_totalIso_hom {Y : Under X} (P : GoodPresentation S κ Y)
    (a : (Set.univ : Set P.Vertex)) :
    colimit.ι (restrict P.tree.diagram Set.univ) a ≫ P.totalIso.hom = P.cocone.app a.val := by
  unfold GoodPresentation.totalIso
  exact (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom _ a

private noncomputable def sequenceTree {Y : Under X} (P : CompactPushoutSequence S κ Y) :
    CellTree (compactArrows S κ) X P.Index := by
  classical
  choose U V g a b hg hs using P.step
  let e (i : P.Index) := (colimit.isColimit (restrict P.diagram (Set.Iio i))).coconePointUniqueUpToIso
    (P.prefixIsColimit i)
  refine ⟨P.diagram, U, V, g, hg, fun i ↦ a i ≫ (e i).inv.right, b, fun i ↦ ?_⟩
  let d := (P.prefixIsColimit i).desc
    (P.diagram.mapCocone (Cocone.mk i { app := fun j ↦ homOfLE j.property.le }))
  have hd : (e i).hom ≫ d = latchingMap P.diagram i := by
    apply colimit.hom_ext
    intro j
    rw [ι_latchingMap, ← Category.assoc]
    have hj : colimit.ι (restrict P.diagram (Set.Iio i)) j ≫ (e i).hom =
        (P.prefixCocone i).ι.app j :=
      (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (P.prefixIsColimit i) j
    rw [hj, (P.prefixIsColimit i).fac]
    rfl
  refine ((hs i).flip).of_iso (Iso.refl _) (Iso.refl _)
    ((Under.forget X).mapIso (e i).symm) (Iso.refl _) (by simp) (by simp) (by simp) ?_
  change d.right ≫ 𝟙 _ = (e i).inv.right ≫ (latchingMap P.diagram i).right
  rw [Category.comp_id, ← Under.comp_right, ← hd, Iso.inv_hom_id_assoc]

private noncomputable def goodPresentationOfSequence {Y : Under X}
    (P : CompactPushoutSequence S κ Y) : GoodPresentation S κ Y := by
  let T := sequenceTree P
  let R := T.kappaGoodRefinement κ (fun a ↦ (T.cell_mem a).2.1) (fun a ↦ (T.cell_mem a).2.2)
  let E : (R.vertexEquiv ⁻¹' Set.univ) ≃o R.Vertex :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, Set.mem_univ _⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  letI := R.order
  letI := R.wellFounded
  let legs : R.tree.diagram ⟶ (Functor.const R.Vertex).obj Y :=
    R.comparison ≫ Functor.whiskerLeft R.monotone.functor
      (show T.diagram ⟶ (Functor.const P.Index).obj Y from P.terminalLegs)
  refine ⟨R.Vertex, R.tree, R.good, legs, ?_⟩
  let e := R.lowerIso (B := Set.univ) isLowerSet_univ
  let EP : (Set.univ : Set P.Index) ≃o P.Index :=
    { toEquiv := Equiv.Set.univ P.Index, map_rel_iff' := Iff.rfl }
  apply IsColimit.ofWhiskerEquivalence E.equivalence
  let endIso : colimit (restrict T.diagram Set.univ) ≅ Y :=
    (colimit.isColimit (restrict P.diagram Set.univ)).coconePointUniqueUpToIso
      (P.terminalIsColimit.whiskerEquivalence EP.equivalence)
  apply IsColimit.ofIsoColimit (colimit.isColimit _)
  refine Cocone.ext (e ≪≫ endIso) (fun i ↦ ?_)
  change colimit.ι _ i ≫ (e.hom ≫ endIso.hom) =
    R.comparison.app i.val ≫ P.terminalLegs.app (R.vertexEquiv i.val)
  have he := R.ι_lowerIso_hom (B := Set.univ) isLowerSet_univ i
  have hEnd := (colimit.isColimit (restrict P.diagram Set.univ)).comp_coconePointUniqueUpToIso_hom
    (P.terminalIsColimit.whiskerEquivalence EP.equivalence)
    (⟨R.vertexEquiv i.val, i.property⟩ : (Set.univ : Set P.Index))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ endIso.hom) he).trans ((Category.assoc _ _ _).trans
      (congrArg (R.comparison.app i.val ≫ ·) hEnd)))

/-- HTT Corollary A.1.5.13, given a small generating family of compact arrows. -/
theorem exists_goodCellTree_of_generators [IsCardinalAccessibleCategory.{w} C κ] (hκ : Cardinal.aleph0 < κ)
    (G : MorphismProperty C) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hcompact : G ≤ compactArrows S κ) {Y : C} {f : X ⟶ Y} (hf : S f) :
    Nonempty (GoodPresentation S κ (Under.mk f)) := by
  obtain ⟨P⟩ := exists_compactPushoutSequence hκ G hG hcompact hf
  exact ⟨goodPresentationOfSequence P⟩

/-- HTT Corollary A.1.5.13 with the literal generating class of all compact
arrows in `S`. Smallness is needed only up to isomorphism of arrows. -/
theorem exists_goodCellTree [IsCardinalAccessibleCategory.{w} C κ]
    (hκ : Cardinal.aleph0 < κ) (hS : weakSaturation.{w} (compactArrows S κ) = S)
    {Y : C} {f : X ⟶ Y} (hf : S f) :
    Nonempty (GoodPresentation S κ (Under.mk f)) := by
  have hIso : S.RespectsIso := hS ▸ inferInstanceAs
    ((weakSaturation.{w} (compactArrows S κ)).RespectsIso)
  let P : ObjectProperty (Arrow C) :=
    isCardinalPresentable (Arrow C) κ ⊓ fun a ↦ S a.hom
  have hP (a : Arrow C) : P a ↔ compactArrows S κ a.hom := by
    change (IsCardinalPresentable a κ ∧ S a.hom) ↔ (_ ∧ _ ∧ _)
    constructor
    · rintro ⟨h, hs⟩
      let := h
      exact ⟨hs, inferInstanceAs (IsCardinalPresentable a.left κ),
        inferInstanceAs (IsCardinalPresentable a.right κ)⟩
    · rintro ⟨hs, hL, hR⟩
      let := hL
      let := hR
      cases a
      exact ⟨Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) _, hs⟩
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦ by
    have : IsCardinalPresentable _ κ := h.1
    exact ⟨isCardinalPresentable_of_iso e κ, (S.arrow_iso_iff e).mp h.2⟩⟩
  have : ObjectProperty.EssentiallySmall.{w} P :=
    ObjectProperty.EssentiallySmall.of_le (show P ≤ isCardinalPresentable _ κ from inf_le_left)
  obtain ⟨I, arrows, ha⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} P
  let G := MorphismProperty.ofHoms (fun i : I ↦ (arrows i).hom)
  have hG : G ≤ compactArrows S κ := (ofHoms_le_iff _ _).2 fun i ↦
    (hP _).1 (ha ▸ ObjectProperty.le_isoClosure _ _ ⟨i⟩)
  have hGS : weakSaturation.{w} G = S := by
    rw [← hS]
    refine le_antisymm (weakSaturation_le (hG.trans (le_weakSaturation _))) (weakSaturation_le ?_)
    intro A B g hg
    have hp := (hP (Arrow.mk g)).2 hg
    rw [ha, ObjectProperty.prop_isoClosure_iff] at hp
    obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := hp
    exact ((weakSaturation.{w} G).arrow_iso_iff e.symm).1 (le_weakSaturation G _ ⟨i⟩)
  exact exists_goodCellTree_of_generators hκ G hGS hG hf

end CellTree
end HigherToposTheory
