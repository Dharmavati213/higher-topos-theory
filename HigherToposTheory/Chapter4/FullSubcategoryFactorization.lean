module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.CategoryTheory.Yoneda

/-!
# Full subcategories and fully faithful factorizations

[HTT §1.2.11, printed p. 44](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62),
after Remark 1.2.11.1. The full subcategory inclusion identifies the
right mapping spaces between its vertices. A fully faithful map factors
through the full subcategory on its actual vertex image. It is a
categorical equivalence onto that subcategory.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C D : SSet.{u}}

/-- An inner horn contains every vertex of its simplex, so a filler whose
horn lands in a full subcomplex lands in that subcomplex. -/
theorem innerFibration_fullSubcategory_ι (P : ObjectProperty C.HomotopyCategory) :
    InnerFibration (fullSubcategory C P).ι := by
  apply (innerFibration_iff _).mpr
  rintro _ _ _ ⟨i, _, _⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let F := fullSubcategory C P
  have h : Subcomplex.range b ≤ F := by
    apply range_le_fullSubcategory_of_vertices P b
    intro v
    let v' : (horn _ i : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
    apply (mem_fullSubcategory_obj_zero P _).1
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v'
    change (a.app (op ⦋0⦌) v').val = b.app (op ⦋0⦌) v at hv
    rw [← hv]
    exact (a.app (op ⦋0⦌) v').property
  let l := Subcomplex.lift b h
  have hl : l ≫ F.ι = b := Subcomplex.lift_ι b h
  exact CommSq.HasLift.mk' ⟨l, (cancel_mono F.ι).1 (by rw [Category.assoc, hl, ← sq.w]), hl⟩

instance fullSubcategory_quasicategory (P : ObjectProperty C.HomotopyCategory) [C.Quasicategory] :
    (fullSubcategory C P : SSet.{u}).Quasicategory :=
  letI := innerFibration_fullSubcategory_ι P
  quasicategory_of_innerFibration (fullSubcategory C P).ι

/-- The full subcomplex has the same right mapping simplicial sets between
its vertices, via the map induced by the inclusion. -/
theorem isIso_rightMappingSpaceMap_fullSubcategory_ι (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι x y) := by
  let F := fullSubcategory C P
  let i := F.ι
  let x' := i.app (op ⦋0⦌) x
  let y' := i.app (op ⦋0⦌) y
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x y
  let e' := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x' y'
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y
  have map_val (a : T ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) :
      (e' (a ≫ m)).val = (e a).val ≫ i :=
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv i x y a
  constructor
  · intro a b h
    change a ≫ m = b ≫ m at h
    apply e.injective
    apply Subtype.ext
    apply (cancel_mono i).1
    rw [← map_val a, ← map_val b, h]
  · intro a
    let q := e' a
    have hRange {W : SSet.{u}} (k : W ⟶ (F : SSet.{u})) :
        Subcomplex.range (k ≫ i) ≤ F :=
      (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    have h : Subcomplex.range q.val ≤ F := by
      apply simplicialJoin_range_le_fullSubcategory P q.val
      · change Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInl T Δ[0] ≫
          q.val) ≤ F
        rw [q.property.1, ← SSet.const_comp (X := T) x i]
        exact hRange (SSet.const x)
      · change Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInr T Δ[0] ≫
          q.val) ≤ F
        rw [q.property.2, ← SSet.const_comp (X := (Δ[0] : SSet.{u})) y i]
        exact hRange (SSet.const y)
    let l := Subcomplex.lift q.val h
    have hl : l ≫ i = q.val := Subcomplex.lift_ι _ _
    have hx : LeanFormalizations.Quasicategories.simplicialJoinInl T Δ[0] ≫ l = SSet.const x :=
      (cancel_mono i).1 (by rw [Category.assoc, hl, q.property.1, SSet.const_comp])
    have hy : LeanFormalizations.Quasicategories.simplicialJoinInr T Δ[0] ≫ l = SSet.const y :=
      (cancel_mono i).1 (by rw [Category.assoc, hl, q.property.2, SSet.const_comp])
    refine ⟨e.symm ⟨l, hx, hy⟩, e'.injective (Subtype.ext ?_)⟩
    rw [map_val, Equiv.apply_symm_apply]
    exact hl

/-- A full subcategory inclusion is fully faithful in the Book's sense. -/
theorem isFullyFaithful_fullSubcategory_ι [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) :
    SimplicialMap.IsFullyFaithful (fullSubcategory C P).ι :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
    fun x y ↦ by
      let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
      exact hasSimplicialHomotopyInverse_of_isIso _

/-- The full subcategory on the actual image of a simplicial map on vertices. -/
abbrev fullVertexImage (f : C ⟶ D) : D.Subcomplex :=
  fullSubcategory D (fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌)))

/-- The given map lands in its full vertex image. -/
def toFullVertexImage (f : C ⟶ D) : C ⟶ (fullVertexImage f : SSet.{u}) :=
  Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ f fun x ↦ ⟨x, rfl⟩)

@[reassoc (attr := simp)]
theorem toFullVertexImage_ι (f : C ⟶ D) : toFullVertexImage f ≫ (fullVertexImage f).ι = f :=
  Subcomplex.lift_ι _ _

theorem surjective_toFullVertexImage_vertices (f : C ⟶ D) :
    Function.Surjective ((toFullVertexImage f).app (op ⦋0⦌)) := by
  intro y
  obtain ⟨x, hx⟩ := (mem_fullSubcategory_obj_zero _ y.val).1 y.property
  exact ⟨x, Subtype.ext hx⟩

/-- The factor to the full vertex image is a categorical equivalence if
and only if the original map is fully faithful. -/
theorem isCategoricalEquivalence_toFullVertexImage_iff [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) :
    SimplicialMap.IsCategoricalEquivalence (toFullVertexImage f) ↔ SimplicialMap.IsFullyFaithful f := by
  let F := fullVertexImage f
  let q := toFullVertexImage f
  have hEss : (SSet.mapHomotopyCategory q).EssSurj := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := surjective_toFullVertexImage_vertices f (SSet.HomotopyCategory.objEquiv y)
    exact ⟨SSet.HomotopyCategory.mk x,
      ⟨eqToIso (SSet.HomotopyCategory.objEquiv.injective hx)⟩⟩⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse, and_iff_right hEss,
    SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  refine forall₂_congr fun x y ↦ ?_
  have hMap : LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F.ι
          (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) := by
    change LeanFormalizations.Quasicategories.rightMappingSpaceMap (q ≫ F.ι) x y = _
    exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp q F.ι x y
  let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan,
    ← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan, hMap]
  exact (categoricalEquivalences.cancel_right_of_respectsIso
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap F.ι
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))).symm

/-- The factorization in the literal nerve pullback of HTT §1.2.11. -/
noncomputable def toFullVertexImagePullback (f : C ⟶ D) :
    C ⟶ fullSubcategoryPullback D
      (fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌))) :=
  toFullVertexImage f ≫ (fullSubcategoryPullbackIso _ _).hom

@[reassoc (attr := simp)]
theorem toFullVertexImagePullback_fst (f : C ⟶ D) :
    toFullVertexImagePullback f ≫ pullback.fst _ _ = f := by
  let P : ObjectProperty D.HomotopyCategory :=
    fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌))
  exact (Category.assoc (toFullVertexImage f) (fullSubcategoryPullbackIso D P).hom _).trans
    ((congrArg (toFullVertexImage f ≫ ·) (fullSubcategoryPullbackIso_hom_fst D P)).trans
      (toFullVertexImage_ι f))

/-- A fully faithful functor factors as a categorical equivalence onto its
full image, using the actual pullback presentation. -/
theorem SimplicialMap.IsFullyFaithful.isCategoricalEquivalence_toFullVertexImagePullback
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (h : IsFullyFaithful f) :
    IsCategoricalEquivalence (toFullVertexImagePullback f) :=
  ((isCategoricalEquivalence_toFullVertexImage_iff f).mpr h).comp (.of_isIso _)

end HigherToposTheory
