module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter3.CoherentRealizationCobaseChange
import HigherToposTheory.Chapter1.SimplicialNerveFibrations

/-!
# Strict models of coherent diagrams

[HTT Corollary 4.2.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276),
April 2017, pp. 258–259. The pushout of the coherent counit along the
realization of a monomorphism preserves its geometric equivalence.
For an arbitrary diagram, a Joyal trivial fibration over the original
target lets us compare its two restrictions on a coherent interval.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet

universe u

namespace HigherToposTheory

/-- For a monomorphic diagram, the strict functor can be chosen to agree
with the original diagram after the change of target. -/
theorem exists_strictCoherentDiagram_of_mono (I : SmallSimplicialCategory.{u})
    [∀ a b : I, (a ⟶[SSet.{u}] b).KanComplex]
    {S : SSet.{u}} (p : simplicialNerveFunctor.obj I ⟶ S) [Mono p] :
    ∃ (C : SmallSimplicialCategory.{u}) (_ : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
      (P : I ⟶ C) (j : S ⟶ simplicialNerveFunctor.obj C),
      SimplicialMap.IsCategoricalEquivalence j ∧ p ≫ j = simplicialNerveFunctor.map P := by
  let R := coherentRealization.{u}
  let N := simplicialNerveFunctor.{u}
  let adj := coherentRealizationAdjunction.{u}
  let ε := adj.counit.app I
  let D := pushout (R.map p) ε
  let k : R.obj S ⟶ D := pushout.inl (R.map p) ε
  let l : I ⟶ D := pushout.inr (R.map p) ε
  have hk : SimplicialFunctor.IsGeometricEquivalence k :=
    CoherentRealizationCobaseChange.isGeometricEquivalence_of_realizedMonoCobaseChange p
      IsPushout.of_id_snd (IsPushout.of_hasPushout (R.map p) ε)
      (coherentNerveCounit_isGeometricEquivalence I)
  let C := JoyalBergner.bergnerKanReplacement.obj D
  let m : D ⟶ C := cgEnrichmentAdjunction.unit.app D
  let j := adj.unit.app S ≫ N.map (k ≫ m)
  have hj : SimplicialMap.IsCategoricalEquivalence j := by
    let := joyalModelCategory.{u}
    apply (joyalModelCategory_weakEquivalences_iff j).1
    exact JoyalBergner.derivedUnit_weakEquivalence (k ≫ m)
      (JoyalBergner.bergnerWeakEquivalences.comp_mem _ _
        ((JoyalBergner.bergnerWeakEquivalences_iff _).2 hk)
        (JoyalBergner.bergnerKanReplacement_unit_weakEquivalence D))
  refine ⟨C, inferInstance, l ≫ m, j, hj, ?_⟩
  change p ≫ adj.unit.app S ≫ N.map (k ≫ m) = N.map (l ≫ m)
  have hunit : p ≫ adj.unit.app S = adj.unit.app (N.obj I) ≫ N.map (R.map p) :=
    adj.unit.naturality p
  rw [← Category.assoc, hunit, Category.assoc, ← N.map_comp, ← Category.assoc (R.map p),
    show R.map p ≫ k = ε ≫ l from pushout.condition, Category.assoc, N.map_comp,
    ← Category.assoc, show adj.unit.app (N.obj I) ≫ N.map ε = 𝟙 _ from
      adj.right_triangle_components I]
  exact Category.id_comp _

/-- HTT Corollary 4.2.4.7. A map out of the coherent nerve of a locally
Kan simplicial category is equivalent to a strict enriched diagram after
a categorical equivalence from its original target. -/
theorem exists_strictCoherentDiagram (I : SmallSimplicialCategory.{u})
    [∀ a b : I, (a ⟶[SSet.{u}] b).KanComplex]
    {S : SSet.{u}} (p : simplicialNerveFunctor.obj I ⟶ S) :
    ∃ (C : SmallSimplicialCategory.{u}) (_ : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
      (P : I ⟶ C) (j : S ⟶ simplicialNerveFunctor.obj C),
      SimplicialMap.IsCategoricalEquivalence j ∧ AreHomotopic (p ≫ j) (simplicialNerveFunctor.map P) := by
  let := joyalModelCategory.{u}
  let fac := factorizationData (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) p
  have hi : Mono fac.i := by
    exact (congrArg (fun W : MorphismProperty SSet.{u} ↦ W fac.i)
      joyalModelCategory_classes.{u}.1).mp fac.hi
  have hp : (monomorphisms SSet.{u}).rlp fac.p := by
    rw [← joyalModelCategory_classes.{u}.1, cofibrations_rlp]
    exact fac.hp
  have := hp (initial.to S) (monomorphisms.infer_property _)
  let sq : CommSq (initial.to fac.Z) (initial.to S) fac.p (𝟙 S) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ fac.p = 𝟙 S := sq.fac_right
  obtain ⟨C, hC, P, j, hj, hP⟩ := exists_strictCoherentDiagram_of_mono I fac.i
  have hsection : SimplicialMap.IsCategoricalEquivalence s :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalences.of_postcomp s fac.p
        (SSet.categoricalEquivalence_of_rlp_monomorphisms hp)
        (by rw [hs]; exact SSet.categoricalEquivalences.id_mem _))
  refine ⟨C, hC, P, s ≫ j, hsection.comp hj, ?_⟩
  have : (simplicialNerveFunctor.obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _ hC
  let K := simplicialNerveFunctor.obj I
  let cylinder := coherentIsoCylinder K
  let i := coprod.desc cylinder.i₀ cylinder.i₁
  have : Mono i := cylinder.mono_desc
  have := hp i (monomorphisms.infer_property i)
  have h₀ : (p ≫ s) ≫ fac.p = p := by rw [Category.assoc, hs, Category.comp_id]
  have h₁ : fac.i ≫ fac.p = p := fac.fac
  let comparison : CommSq (coprod.desc (p ≫ s) fac.i) i fac.p (cylinder.r ≫ p) := by
    constructor
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, h₀, ← Category.assoc,
        cylinder.i₀_comp_r, Category.id_comp]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, h₁, ← Category.assoc,
        cylinder.i₁_comp_r, Category.id_comp]
  apply (areHomotopic_iff_areLeftHomotopic _ _).2
  apply (areLeftHomotopic_iff_coprod_desc _ _).2
  refine ⟨cylinder, comparison.lift ≫ j, ?_⟩
  rw [← Category.assoc, comparison.fac_left]
  apply coprod.hom_ext
  · simp only [coprod.inl_desc_assoc, coprod.inl_desc, Category.assoc]
  · simp only [coprod.inr_desc_assoc, coprod.inr_desc, hP]

end HigherToposTheory
