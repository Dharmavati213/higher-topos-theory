module

public import HigherToposTheory.Chapter3.SquareZeroCofibrancyModel
public import HigherToposTheory.Chapter3.EnrichedModel.SquareZeroTensor
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# The first four excellent model category axioms do not force all objects to be cofibrant

This is the Set–coslice specialization of
[Harpaz's square-zero example](https://mathoverflow.net/a/243418).
For each universe the product of sets with sets under two points has the
componentwise injection-surjection model structure. Its square-zero closed
symmetric tensor satisfies the pushout-product axiom. The initial map to the
point in the coslice which identifies the two points fails to be injective.

This gives a counterexample to the cofibrancy inference in HTT Remark A.3.2.17
even with the first four axioms of Definition A.3.2.16.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty

universe u

namespace HigherToposTheory.SquareZeroCofibrancy

noncomputable section

scoped instance squareZeroMonoidal : MonoidalCategory Counterexample.{u} :=
  SquareZero.monoidal

scoped instance squareZeroSymmetric : SymmetricCategory Counterexample.{u} :=
  SquareZero.symmetric

scoped instance squareZeroClosed : MonoidalClosed Counterexample.{u} :=
  SquareZero.closed

private theorem all_weakEquivalence {X Y : Counterexample.{u}} (f : X ⟶ Y) :
    WeakEquivalence f := by
  rw [weakEquivalence_iff, product_weakEquivalences]
  trivial

private theorem squareZero_weakEquivalences_filtered :
    (weakEquivalences Counterexample.{u}).IsStableUnderFilteredColimits.{u,u} := by
  rw [product_weakEquivalences]
  exact ⟨fun _ ↦ ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩⟩

private theorem squareZero_unit_cofibrant : IsCofibrant (𝟙_ (Counterexample.{u})) := by
  rw [SquareZero.tensorUnit_eq_unit]
  let z : baseZero.{u} ⟶ ⊥_ Base.{u} := Under.mkIdInitial.to _
  have : IsIso z := isIso_of_isInitial Under.mkIdInitial initialIsInitial z
  have : IsIso z.right := show IsIso ((Under.forget Two).map z) from inferInstance
  let i : productZero.{u} ⟶ SquareZero.unit := (typeGenerator, z)
  apply (isCofibrant_iff_of_isInitial i productZeroIsInitial).2
  exact (product_cofibration_iff i).2
    ⟨fun {x} ↦ PEmpty.elim x, (mono_iff_injective z.right).1 inferInstance⟩

/-- The literal comparison for any pushout-product of two cofibrations is a trivial
cofibration in the square-zero model. -/
theorem squareZero_pushoutProduct {X X' Y Y' : Counterexample.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') [Cofibration f] [Cofibration g]
    (P : (curriedTensor Counterexample.{u}).PushoutObjObj f g) :
    Cofibration P.ι ∧ WeakEquivalence P.ι := by
  refine ⟨?_, all_weakEquivalence P.ι⟩
  apply (product_cofibration_iff_llp P.ι).2
  intro A B p hp
  rw [← fibration_iff] at hp
  obtain ⟨hf₀, hf₁⟩ := (product_cofibration_iff f).1 inferInstance
  obtain ⟨hg₀, hg₁⟩ := (product_cofibration_iff g).1 inferInstance
  obtain ⟨hp₀, hp₁⟩ := (product_fibration_iff p).1 hp
  let := type_lifting g.1 p.1 ((mono_iff_injective _).2 hg₀) ((epi_iff_surjective _).2 hp₀)
  let := under_hasLiftingProperty f.2 p.2 hf₁ hp₁
  let := under_hasLiftingProperty g.2 p.2 hg₁ hp₁
  exact SquareZero.pushoutProduct_hasLiftingProperty f g p P hf₀ hg₀

/-- The specified square-zero model and tensor satisfy (A1)–(A4) of HTT Definition A.3.2.16.
The fold object is a witness against the claimed all-object cofibrancy of Remark A.3.2.17. -/
theorem satisfiesAxioms_without_allObjectsCofibrant :
    Nonempty (SymmetricCategory Counterexample.{u}) ∧
    (IsLocallyFinitelyPresentable.{u} Counterexample.{u} ∧
      ∃ (G : MorphismProperty Counterexample.{u}) (_ : IsSmall.{u} G),
        cofibrations Counterexample.{u} = weakSaturation.{u} G ∧
        trivialCofibrations Counterexample.{u} = weakSaturation.{u} G) ∧
    ((∀ {X Y : Counterexample.{u}} (f : X ⟶ Y), Mono f → Cofibration f) ∧
      (∀ {I : Type u} {X Y : I → Counterexample.{u}} (f : ∀ i, X i ⟶ Y i),
        (∀ i, Cofibration (f i)) → Cofibration (Limits.Pi.map f))) ∧
    (weakEquivalences Counterexample.{u}).IsStableUnderFilteredColimits.{u,u} ∧
    ((∀ X : Counterexample.{u}, (tensorLeft X).IsLeftAdjoint ∧ (tensorRight X).IsLeftAdjoint) ∧
      IsCofibrant (𝟙_ (Counterexample.{u})) ∧
      (∀ {X X' Y Y' : Counterexample.{u}}
        (f : X ⟶ X') (g : Y ⟶ Y') [Cofibration f] [Cofibration g]
        (P : (curriedTensor Counterexample.{u}).PushoutObjObj f g),
        Cofibration P.ι ∧ WeakEquivalence P.ι)) ∧
    ¬ IsCofibrant foldObject.{u} := by
  refine ⟨⟨squareZeroSymmetric⟩, product_combinatorial,
    ⟨fun f hf ↦ (cofibration_iff_mono f).2 hf, ?_⟩,
    squareZero_weakEquivalences_filtered, ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    squareZero_unit_cofibrant, ?_⟩, fold_not_cofibrant⟩
  · intro I X Y f hf
    have (i : I) : Cofibration (f i) := hf i
    exact cofibration_pi_map f
  · intro X X' Y Y' f g _ _ P
    exact squareZero_pushoutProduct f g P

end

end HigherToposTheory.SquareZeroCofibrancy
