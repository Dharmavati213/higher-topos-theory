module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Pushouts of weak equivalences between cofibrant objects

[HTT Lemma A.2.4.3, pp. 814–815](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=832).
In an arbitrary model category, pushing a weak equivalence between cofibrant objects across a
cofibration gives a weak equivalence. The proof uses the source's homotopy extension argument
for maps into fibrant objects, then applies it in the slice over the pushout.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

private theorem exists_rightHomotopic_pushout_extension {A B A' B' Z : C}
    {i : A ⟶ B} {j : A ⟶ A'} {j' : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : IsPushout i j j' i') [IsCofibrant A] [IsCofibrant A'] [Cofibration i]
    [WeakEquivalence j] [IsFibrant Z] (f : B ⟶ Z) :
    ∃ r : B' ⟶ Z, RightHomotopyRel f (j' ≫ r) := by
  let L := (weakEquivalences C).Q
  have : IsIso (L.map j) :=
    Localization.inverts L (weakEquivalences C) j ((weakEquivalence_iff j).mp inferInstance)
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L A' Z (inv (L.map j) ≫ L.map (i ≫ f))
  have hj : RightHomotopyRel (i ≫ f) (j ≫ g) := by
    apply (RightHomotopyRel.iff_map_eq L A Z).mpr
    rw [L.map_comp j g, hg, IsIso.hom_inv_id_assoc]
  obtain ⟨P, hP, ⟨H⟩⟩ := hj.exists_good_pathObject
  obtain ⟨f', H', hH'⟩ := H.homotopy_extension i f rfl
  have h : i ≫ f' = j ≫ g := by
    calc
      i ≫ f' = (i ≫ H'.h) ≫ P.p₁ := by rw [Category.assoc, H'.h₁]
      _ = j ≫ g := by rw [hH', H.h₁]
  refine ⟨sq.desc f' g h, ?_⟩
  rw [sq.inl_desc]
  exact H'.rightHomotopyRel

private theorem isCofibrant_over_mk {X S : C} (x : X ⟶ S) [IsCofibrant X] :
    IsCofibrant (Over.mk x) := by
  let initialOver : IsInitial (Over.mk (initial.to S)) :=
    IsInitial.ofUniqueHom
      (fun Y ↦ Over.homMk (initial.to Y.left) (initialIsInitial.hom_ext _ _))
      (fun _ f ↦ Over.OverMorphism.ext (initialIsInitial.hom_ext _ _))
  let u : Over.mk (initial.to S) ⟶ Over.mk x :=
    Over.homMk (initial.to X) (initialIsInitial.hom_ext _ _)
  exact (isCofibrant_iff_of_isInitial u initialOver).mpr
    ((cofibrations_over_iff S u).mpr (show IsCofibrant X from inferInstance))

/-- **HTT Lemma A.2.4.3.** In a pushout of a weak equivalence between cofibrant objects
along a cofibration, the induced map is a weak equivalence. -/
theorem weakEquivalence_of_isPushout_of_cofibrant {A B A' B' : C}
    {i : A ⟶ B} {j : A ⟶ A'} {j' : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : IsPushout i j j' i') [IsCofibrant A] [IsCofibrant A'] [Cofibration i]
    [WeakEquivalence j] : WeakEquivalence j' := by
  let overI : Over.mk (i ≫ j') ⟶ Over.mk j' := Over.homMk i rfl
  let overJ : Over.mk (i ≫ j') ⟶ Over.mk i' := Over.homMk j sq.w.symm
  let overJ' : Over.mk j' ⟶ Over.mk (𝟙 B') := Over.homMk j' (Category.comp_id _)
  let overI' : Over.mk i' ⟶ Over.mk (𝟙 B') := Over.homMk i' (Category.comp_id _)
  have overSq : IsPushout overI overJ overJ' overI' :=
    IsPushout.of_map_of_faithful (Over.forget B') sq
  have : IsCofibrant (Over.mk (i ≫ j')) := isCofibrant_over_mk _
  have : IsCofibrant (Over.mk i') := isCofibrant_over_mk _
  have : Cofibration overI := (cofibrations_over_iff B' overI).mpr
    (show Cofibration i from inferInstance)
  have : WeakEquivalence overJ := (weakEquivalences_over_iff B' overJ).mpr
    (show WeakEquivalence j from inferInstance)
  -- Apply homotopy extension in the slice to a fibrant replacement of the source arrow.
  let factor := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) j'
  let overFactor : Over.mk j' ⟶ Over.mk factor.p := Over.homMk factor.i factor.fac
  let overP : Over.mk factor.p ⟶ Over.mk (𝟙 B') :=
    Over.homMk factor.p (Category.comp_id _)
  have : IsFibrant (Over.mk factor.p) :=
    (isFibrant_iff_of_isTerminal overP Over.mkIdTerminal).mpr
      ((fibrations_over_iff B' overP).mpr ((fibration_iff factor.p).mpr factor.hp))
  have hFactor : WeakEquivalence overFactor := (weakEquivalences_over_iff B' overFactor).mpr
    ((weakEquivalence_iff factor.i).mpr factor.hi.2)
  obtain ⟨s, _, ⟨H⟩⟩ := exists_rightHomotopic_pushout_extension overSq overFactor
  have hExtension : WeakEquivalence (j' ≫ s.left) :=
    (weakEquivalences_over_iff B' (overJ' ≫ s)).mp (H.weakEquivalence_iff.mp hFactor)
  -- The section in the slice makes the original map a retract of the equivalent composite.
  have hs : s.left ≫ factor.p = 𝟙 B' := Over.w s
  let r : RetractArrow j' (j' ≫ s.left) :=
    { i := Arrow.homMk (𝟙 B) s.left (Category.id_comp _)
      r := Arrow.homMk (𝟙 B) factor.p (by simp [Category.assoc, hs])
      retract := by ext <;> simp [hs] }
  exact (weakEquivalence_iff j').mpr
    (MorphismProperty.of_retract r ((weakEquivalence_iff _).mp hExtension))

end HigherToposTheory
