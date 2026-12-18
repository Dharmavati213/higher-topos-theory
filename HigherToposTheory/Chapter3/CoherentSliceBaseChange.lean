module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
public import LeanFormalizations.Quasicategories.CoherentCylinder
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Base change of coherent inverse homotopies

The ordinary simplicial step of (2) ⇒ (3) in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
takes two coherent cylinders over the base and restricts them to the actual
fibers. We construct the restrictions for any parameter, then apply them to
the walking isomorphism over any quasicategory mapping to the base.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialSliceCylinder

variable {S T J : SSet.{u}} {P Q : Over S}

/-- Base change a parameterized map over the base by keeping the parameter and
the pullback's second coordinate. -/
noncomputable def baseChange (t : T ⟶ S) (H : P.left ⊗ J ⟶ Q.left)
    (hH : H ≫ Q.hom = fst _ _ ≫ P.hom) :
    ((Over.pullback t).obj P).left ⊗ J ⟶ ((Over.pullback t).obj Q).left :=
  pullback.lift ((pullback.fst P.hom t ▷ J) ≫ H) (fst _ _ ≫ pullback.snd P.hom t)
    (by
      rw [Category.assoc, hH, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        pullback.condition, Category.assoc]
      rfl)

/-- The first projection evaluates the original family after forgetting the
pullback's second coordinate. -/
@[reassoc (attr := simp)]
theorem baseChange_fst (t : T ⟶ S) (H : P.left ⊗ J ⟶ Q.left)
    (hH : H ≫ Q.hom = fst _ _ ≫ P.hom) :
    baseChange t H hH ≫ pullback.fst Q.hom t = (pullback.fst P.hom t ▷ J) ≫ H :=
  pullback.lift_fst _ _ _

/-- The second projection comes from the source pullback and is constant in
the parameter. -/
@[reassoc (attr := simp)]
theorem baseChange_snd (t : T ⟶ S) (H : P.left ⊗ J ⟶ Q.left)
    (hH : H ≫ Q.hom = fst _ _ ≫ P.hom) :
    baseChange t H hH ≫ pullback.snd Q.hom t = fst _ _ ≫ pullback.snd P.hom t :=
  pullback.lift_snd _ _ _

/-- Evaluating after base change gives the actual pullback map of the original
endpoint, with equality of simplicial maps. -/
theorem baseChange_endpoint (t : T ⟶ S) (H : P.left ⊗ J ⟶ Q.left)
    (hH : H ≫ Q.hom = fst _ _ ≫ P.hom) (j : J _⦋0⦌) (f : P ⟶ Q)
    (hf : lift (𝟙 P.left) (SSet.const j) ≫ H = f.left) :
    lift (𝟙 ((Over.pullback t).obj P).left) (SSet.const j) ≫ baseChange t H hH =
      ((Over.pullback t).map f).left := by
  have hProjection :
      lift (𝟙 ((Over.pullback t).obj P).left) (SSet.const j) ≫ (pullback.fst P.hom t ▷ J) =
        pullback.fst P.hom t ≫ lift (𝟙 P.left) (SSet.const j) := by
    change lift (𝟙 (pullback P.hom t)) (SSet.const j) ≫ (pullback.fst P.hom t ▷ J) = _
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  apply pullback.hom_ext
  · rw [Category.assoc, baseChange_fst, ← Category.assoc, hProjection, Category.assoc,
      hf]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, baseChange_snd]
    change lift (𝟙 (pullback P.hom t)) (SSet.const j) ≫ fst (pullback P.hom t) J ≫
      pullback.snd P.hom t = _
    rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    exact (pullback.lift_snd _ _ _).symm

/-- A comparison of Cartesian fibrations with a coherent inverse over the
base induces a categorical equivalence on its actual pullback to a
quasicategory. -/
theorem isCategoricalEquivalence_pullback_of_coherentInverse [T.Quasicategory]
    (t : T ⟶ S) (hP : IsCartesianFibration P.hom) (hQ : IsCartesianFibration Q.hom)
    (f : P ⟶ Q) (r : Q ⟶ P)
    (HP : P.left ⊗ coherentIso.{u} ⟶ P.left) (HQ : Q.left ⊗ coherentIso.{u} ⟶ Q.left)
    (hHP : HP ≫ P.hom = fst _ _ ≫ P.hom) (hHQ : HQ ≫ Q.hom = fst _ _ ≫ Q.hom)
    (hP₀ : lift (𝟙 P.left) (SSet.const coherentIso.x₀) ≫ HP = (f ≫ r).left)
    (hP₁ : lift (𝟙 P.left) (SSet.const coherentIso.x₁) ≫ HP = 𝟙 P.left)
    (hQ₀ : lift (𝟙 Q.left) (SSet.const coherentIso.x₀) ≫ HQ = (r ≫ f).left)
    (hQ₁ : lift (𝟙 Q.left) (SSet.const coherentIso.x₁) ≫ HQ = 𝟙 Q.left) :
    SimplicialMap.IsCategoricalEquivalence (((Over.pullback t).map f).left) := by
  let : InnerFibration (pullback.snd P.hom t) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback P.hom t) hP).1
  let : InnerFibration (pullback.snd Q.hom t) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Q.hom t) hQ).1
  let : ((Over.pullback t).obj P).left.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd P.hom t)
  let : ((Over.pullback t).obj Q).left.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Q.hom t)
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (categoricalEquivalences_iff_exists_inverse _).2
  refine ⟨((Over.pullback t).map r).left, ?_, ?_⟩
  · apply functionSpaceIsoClass_eq_of_coherentCylinder (baseChange t HP hHP)
    · simpa only [Functor.map_comp, Over.comp_left] using
        baseChange_endpoint t HP hHP coherentIso.x₀ (f ≫ r) hP₀
    · exact (baseChange_endpoint t HP hHP coherentIso.x₁ (𝟙 P) hP₁).trans
        (congrArg Over.Hom.left ((Over.pullback t).map_id P))
  · apply functionSpaceIsoClass_eq_of_coherentCylinder (baseChange t HQ hHQ)
    · simpa only [Functor.map_comp, Over.comp_left] using
        baseChange_endpoint t HQ hHQ coherentIso.x₀ (r ≫ f) hQ₀
    · exact (baseChange_endpoint t HQ hHQ coherentIso.x₁ (𝟙 Q) hQ₁).trans
        (congrArg Over.Hom.left ((Over.pullback t).map_id Q))

/-- In particular the actual comparison on each strict vertex fiber is a
categorical equivalence. -/
theorem isCategoricalEquivalence_vertexFiber_of_coherentInverse
    (t : (Δ[0] : SSet.{u}) ⟶ S) (hP : IsCartesianFibration P.hom) (hQ : IsCartesianFibration Q.hom)
    (f : P ⟶ Q) (r : Q ⟶ P)
    (HP : P.left ⊗ coherentIso.{u} ⟶ P.left) (HQ : Q.left ⊗ coherentIso.{u} ⟶ Q.left)
    (hHP : HP ≫ P.hom = fst _ _ ≫ P.hom) (hHQ : HQ ≫ Q.hom = fst _ _ ≫ Q.hom)
    (hP₀ : lift (𝟙 P.left) (SSet.const coherentIso.x₀) ≫ HP = (f ≫ r).left)
    (hP₁ : lift (𝟙 P.left) (SSet.const coherentIso.x₁) ≫ HP = 𝟙 P.left)
    (hQ₀ : lift (𝟙 Q.left) (SSet.const coherentIso.x₀) ≫ HQ = (r ≫ f).left)
    (hQ₁ : lift (𝟙 Q.left) (SSet.const coherentIso.x₁) ≫ HQ = 𝟙 Q.left) :
    SimplicialMap.IsCategoricalEquivalence (((Over.pullback t).map f).left) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact isCategoricalEquivalence_pullback_of_coherentInverse t hP hQ f r HP HQ
    hHP hHQ hP₀ hP₁ hQ₀ hQ₁

end HigherToposTheory.SimplicialSliceCylinder
