module

public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.CofinalComposition
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Categorical equivalences and cofinality

HTT Corollary 4.1.1.9 (April 9, 2017, printed p. 227,
[PDF p. 245](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=245)).

A categorical equivalence is cofinal by the monomorphism and trivial Kan
fibration factorization and the categorical lifting property of right
fibrations. To reflect cofinality we first pass to quasicategory replacements.
A right fibration over the original target extends strictly across the inner
anodyne replacement, allowing us to recover cofinality from the replacement.
Between quasicategories we use a categorical inverse and its cylinder.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- A categorical equivalence of simplicial sets is cofinal. -/
theorem isCofinal_of_isCategoricalEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) : IsCofinal f := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations f
  have hp : (monomorphisms SSet.{u}).rlp F.p := by
    rw [SSet.rlp_monomorphisms]
    exact F.hp
  have hComp : SimplicialMap.IsCategoricalEquivalence (F.i ≫ F.p) := by
    rw [F.fac]
    exact hf
  have hi := (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp).of_postcomp hComp
  refine (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations f).2
    ⟨F.Z, F.i, F.p, ?_, F.hp, F.fac⟩
  intro A B q hq
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq).1
  exact hCart.categoricalFibrations_of_arbitrary_base F.i
    ⟨F.hi, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F.i).1 hi⟩

private theorem isCofinal_of_comp_innerAnodyne {X Y Z : SSet.{u}} {p : X ⟶ Y} {i : Y ⟶ Z}
    (hi : innerAnodyneExtensions i) (h : IsCofinal (p ≫ i)) : IsCofinal p := by
  let F := factorizationData rightAnodyneExtensions rightFibrations p
  have hFirst : IsRightAnodyne F.i := (isRightAnodyne_iff_rightAnodyneExtensions F.i).2 F.hi
  obtain ⟨R, r, e, hr, pb⟩ := exists_rightFibration_extension_of_innerAnodyne hi F.hp
  have hrBook : IsRightFibration r := (isRightFibration_iff_rightFibrations r).2 hr
  have hrCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge r).1 hrBook).1
  have he : categoricalEquivalences e := by
    rw [← pb.isoPullback_hom_fst]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_pullback_innerAnodyne_cartesianFibration r hi hrCart)
  have heCof := isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).2 he)
  have hSecond : IsCofinal (F.p ≫ i) := (isCofinal_comp_iff_of_isRightAnodyne hFirst _).1
    (by rw [← Category.assoc, F.fac]; exact h)
  have hrCof : IsCofinal r := (isCofinal_comp_iff heCof r).1 (pb.w ▸ hSecond)
  have hrTriv := (isCofinal_iff_trivialKanFibrations_of_isRightFibration hrBook).1 hrCof
  have hTriv : trivialKanFibrations F.p := trivialKanFibrations.of_isPullback pb hrTriv
  exact (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations p).2
    ⟨F.Z, F.i, F.p, hFirst, hTriv, F.fac⟩

/-- Maps representing isomorphic vertices in the function quasicategory
have equivalent cofinality conditions. -/
theorem isCofinal_iff_of_functionSpaceIsoClass_eq {X Y : SSet.{u}} [Y.Quasicategory]
    {f g : X ⟶ Y} (h : functionSpaceIsoClass f = functionSpaceIsoClass g) :
    IsCofinal f ↔ IsCofinal g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  have endpoint (v : coherentIso.{u} _⦋0⦌) :
      IsCofinal (lift (𝟙 X) (SSet.const v)) :=
    isCofinal_of_isCategoricalEquivalence ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (coherentIso.categoricalEquivalence_cylinder_endpoint X v))
  rw [← h₀, ← h₁]
  exact (isCofinal_comp_iff (endpoint coherentIso.x₀) H).trans
    (isCofinal_comp_iff (endpoint coherentIso.x₁) H).symm

/-- HTT Corollary 4.1.1.9. Postcomposition with a categorical equivalence
preserves and reflects cofinality. -/
theorem isCofinal_comp_iff_of_isCategoricalEquivalence {X Y Z : SSet.{u}}
    (p : X ⟶ Y) {q : Y ⟶ Z} (hq : SimplicialMap.IsCategoricalEquivalence q) :
    IsCofinal (p ≫ q) ↔ IsCofinal p := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp.comp (isCofinal_of_isCategoricalEquivalence hq)⟩
  let j := quasicategoryReplacementUnit.app Y
  let k := quasicategoryReplacementUnit.app Z
  let q' := quasicategoryReplacement.map q
  have hq' := (SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map q).1 hq
  obtain ⟨s, hsY, hsZ⟩ := (categoricalEquivalences_iff_exists_inverse q').1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q').1 hq')
  have hs : SimplicialMap.IsCategoricalEquivalence s :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      ((categoricalEquivalences_iff_exists_inverse s).2 ⟨q', hsZ, hsY⟩)
  have hkCof := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit Z)
  have hn : q ≫ k = j ≫ q' := quasicategoryReplacementUnit.naturality q
  have hcomp : IsCofinal ((p ≫ j) ≫ q') := by
    rw [Category.assoc, ← hn, ← Category.assoc]
    exact h.comp hkCof
  have hCylinder : functionSpaceIsoClass ((p ≫ j) ≫ q' ≫ s) = functionSpaceIsoClass (p ≫ j) := by
    rw [← pre_functionSpaceIsoClass, hsY, pre_functionSpaceIsoClass, Category.comp_id]
  have hComposite : IsCofinal ((p ≫ j) ≫ q' ≫ s) := by
    rw [← Category.assoc]
    exact hcomp.comp (isCofinal_of_isCategoricalEquivalence hs)
  exact isCofinal_of_comp_innerAnodyne (innerAnodyneExtensions_quasicategoryReplacementUnit Y)
    ((isCofinal_iff_of_functionSpaceIsoClass_eq hCylinder).1 hComposite)

end HigherToposTheory
