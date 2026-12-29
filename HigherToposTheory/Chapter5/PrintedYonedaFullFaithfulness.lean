module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.TwoVariableOpposite
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter4.RightMappingComparisonSquare
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# Full faithfulness of the printed Yoneda map

[HTT Proposition 5.1.3.1, printed p. 320](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338).

The realization–singular unit presents the original simplicial set as the
coherent nerve of a locally Kan simplicial category. In that model, adjoin a
source whose bridge to the representing object maps to its original enriched
identity. The extended representable is pointwise left Kan from the added
point. A diagram pulled back by the collage retraction is pointwise right Kan
from the original index.

These two extension properties give geometric equivalences from the collage
right mapping space by restriction and evaluation. A single enriched family
on the collage identifies the original two-variable Hom action with the
closed-unit comparison at the added point. The factorization of the printed
curried map is an equality of simplicial maps on the original index.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair π₁ π₂)
private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev O := NativeCoherentOpposite.O

variable (A : SSet.{u})

private abbrev B := realizationSingularCategory A
private abbrev D := O (B A)

private abbrev RS (a b : B A) := rsKan A a b
private abbrev RSop (a b : D A) := RS A b.unop a.unop

private def oldPresentation : U.obj A.op ⟶ U.obj (N.obj (D A)) :=
  U.map (opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (B A)).hom)

private def representingPresentation : U.obj A ⟶ U.obj (N.obj (O (D A))) :=
  U.map (spaceUnit A ≫ N.map (NativeCoherentOpposite.toOpOpHom (B A)))

set_option backward.isDefEq.respectTransparency false in
/-- The factorization of the actual printed curried map through the coherent
nerve model, with all original simplices and both index maps retained. -/
theorem printedYonedaEmbedding_factor :
    printedYonedaEmbedding A =
      representingPresentation A ≫ coherentCovariantEmbedding (RSop A) ≫
        (pre (oldPresentation A)).app spaces.{u} := by
  apply uncurry_injective
  rw [printedYonedaEmbedding, uncurry_curry, ← Category.assoc, uncurry_pre_app, uncurry_natural_left,
    coherentCovariantEmbedding, uncurry_curry, ← MonoidalCategory.tensorHom_def_assoc]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨q⟩,⟨x⟩⟩
  let F := (opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (B A)).hom).app d q
  let G := (spaceUnit A).app d x
  let e := NativeCoherentOpposite.toOpOpHom (B A)
  change (printedYonedaMap A).app d ((Functor.LaxMonoidal.μ U A.op A).app d (ULift.up q,ULift.up x)) =
    (liftedProductNerveLabel (coherentTwoVariableHom (D A) (RSop A))).app d
      (ULift.up (G ≫ e), ULift.up F)
  rw [liftedProduct_apply, printedYonedaMap_simplex, liftedProductNerveLabel_simplex,
    coherentTwoVariableHom_opSwap (B A) (RS A)]
  rw [← EnrichedFunctor.comp_assoc]
  apply congrArg (fun k : cosimplicialThickening.obj d.unop ⟶
    SimplicialCategoryProduct.obj (D A) (B A) ↦ k.comp SSet.{u} (coherentTwoVariableHom (B A) (RS A)))
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit (D A) (B A))
  · change pair _ _ ≫ π₁ (D A) (B A) = (_ ≫ pair _ _) ≫ π₁ (D A) (B A)
    simp [Category.assoc, F]
  · change pair _ _ ≫ π₂ (D A) (B A) = (_ ≫ pair _ _) ≫ π₂ (D A) (B A)
    have he : e ≫ NativeCoherentOpposite.opOpHom (B A) = 𝟙 _ :=
      (NativeCoherentOpposite.involution.app (B A)).inv_hom_id
    simp [Category.assoc, G, he]

private theorem representingPresentation_isCategoricalEquivalence :
    SSet.categoricalEquivalences (representingPresentation A) := by
  have he : IsIso (NativeCoherentOpposite.toOpOpHom (B A)) :=
    inferInstanceAs (IsIso (NativeCoherentOpposite.involution.app (B A)).inv)
  apply categoricalEquivalences_uliftFunctor_map
  exact SSet.categoricalEquivalences.comp_mem _ _
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
    (MorphismProperty.of_isIso _ _)

private theorem oldPresentation_isCategoricalEquivalence :
    SSet.categoricalEquivalences (oldPresentation A) := by
  apply categoricalEquivalences_uliftFunctor_map
  exact SSet.categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff (spaceUnit A)).2
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences)
    (MorphismProperty.of_isIso _ _)

private theorem fullyFaithful_of_categorical {X Y : SSet.{u+1}} (f : X ⟶ Y)
    (hf : SSet.categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1

private theorem geometric_rightMap_of_categorical {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : SSet.categoricalEquivalences f) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
      (fullyFaithful_of_categorical f hf) x y)

private theorem fullyFaithful_of_rightMap_geometric {X Y : SSet.{u+1}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : ∀ x y, simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y)) :
    SimplicialMap.IsFullyFaithful f := by
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).2
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (h x y))

private theorem fullyFaithful_comp {X Y Z : SSet.{u+1}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := a) (y := b) rfl rfl) := hg a b
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

public section

set_option backward.isDefEq.respectTransparency false in
/-- The actual induced maps of right mapping spaces for the curried
realization–singular Yoneda map are geometric weak equivalences. -/
theorem printedYonedaRightMappingSpaceMap_geometric [A.Quasicategory] (x y : ((SSet.uliftFunctor.{u+1,u}).obj A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap (printedYonedaEmbedding A) x y) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 quasicategory_op
  let : (U.obj (N.obj (D A))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (RSop A))
  let : (U.obj (N.obj (O (D A)))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (fun a b ↦ RSop A b.unop a.unop))
  let i := representingPresentation A
  let j := (pre (oldPresentation A)).app spaces.{u}
  let t := coherentCovariantEmbedding (RSop A)
  let a := i.app (op ⦋0⦌) x
  let b := i.app (op ⦋0⦌) y
  have hj : SSet.categoricalEquivalences j :=
    (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
      (oldPresentation_isCategoricalEquivalence A) spaces.{u}
  have hI := geometric_rightMap_of_categorical i (representingPresentation_isCategoricalEquivalence A) x y
  have hT := coherentCovariantEmbedding_geometric (RSop A) a b
  have hJ := geometric_rightMap_of_categorical j hj (t.app (op ⦋0⦌) a) (t.app (op ⦋0⦌) b)
  have h : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (i ≫ t ≫ j) x y) := by
    rw [rightMappingMap_comp, rightMappingMap_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hI
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hT hJ)
  exact (congrArg (fun k ↦ simplicialGeometricWeakEquivalences (rightMappingSpaceMap k x y))
    (printedYonedaEmbedding_factor A)).mpr h

/-- **HTT Proposition 5.1.3.1.** For any simplicial set, the actual Yoneda map
obtained by currying the two-variable realization–singular Hom is fully faithful. -/
theorem printedYonedaEmbedding_isFullyFaithful :
    SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A) := by
  rw [printedYonedaEmbedding_factor]
  let : (U.obj (N.obj (D A))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (RSop A))
  let : (U.obj (N.obj (O (D A)))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (fun a b ↦ RSop A b.unop a.unop))
  have hj := (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
    (oldPresentation_isCategoricalEquivalence A) spaces.{u}
  exact fullyFaithful_comp _ _
    (fullyFaithful_of_categorical _ (representingPresentation_isCategoricalEquivalence A))
    (fullyFaithful_comp _ _
      (fullyFaithful_of_rightMap_geometric _ (coherentCovariantEmbedding_geometric (RSop A)))
      (fullyFaithful_of_categorical _ hj))

end
end
end HigherToposTheory
