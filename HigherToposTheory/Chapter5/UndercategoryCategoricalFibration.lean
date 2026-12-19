module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.JoinRealizationEquivalence
import all HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

/-!
# Undercategory maps of categorical fibrations

[HTT Lemma 5.4.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=454) (April 9, 2017,
printed p. 436). For a categorical fibration `p : X ⟶ Y` and a diagram `f : K ⟶ X`,
postcomposition with `p` sends `X_{f/}` to `Y_{pf/}`, and this map is again a categorical
fibration.

A map `A ⟶ X_{f/}` is a map `K ⋆ A ⟶ X` that restricts to `f` on `K`. Hence a lifting problem
for `j : A ⟶ B` against the undercategory map is a lifting problem for `K ⋆ j` against `p`
(`hasLiftingProperty_simplicialUndercategoryPostcomp`). If `j` is a monomorphism and a
categorical equivalence, then so is `K ⋆ j`, by HTT Corollary 4.2.1.3.

The source assumes that `X` and `Y` are ∞-categories. The argument does not use this, so both
forms below hold for arbitrary simplicial sets:

- `categoricalFibrations_simplicialUndercategoryPostcomp` uses the shared class
  `SSet.categoricalFibrations`;
- `isCategoricalFibration_simplicialUndercategoryPostcomp` uses the Book test
  `SimplicialMap.IsCategoricalFibration`, which is stated with the categorical equivalences of
  HTT Definition 1.1.5.14.
-/

public section

open CategoryTheory MorphismProperty SSet
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-- If `K ⋆ j` lifts against `p`, then `j` lifts against postcomposition `X_{f/} ⟶ Y_{pf/}`. A
square for `j` corresponds to a square for `K ⋆ j` whose top map restricts to `f` on `K`. A
diagonal filler of the latter restricts to `f` again, so it defines the required filler. -/
theorem hasLiftingProperty_simplicialUndercategoryPostcomp {A B K X Y : SSet.{u}} (j : A ⟶ B)
    (f : K ⟶ X) (p : X ⟶ Y) (h : HasLiftingProperty (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) p) :
    HasLiftingProperty j (simplicialUndercategoryPostcomp f p) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let a' := simplicialUndercategoryHomEquiv f A a
  let b' := simplicialUndercategoryHomEquiv (f ≫ p) B b
  have w : a'.val ≫ p = i ≫ b'.val := by
    have hw := congrArg (fun g ↦ (simplicialUndercategoryHomEquiv (f ≫ p) A g).val) sq.w
    rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_naturality] at hw
    exact hw
  obtain ⟨l⟩ := (h.sq_hasLift ⟨w⟩).exists_lift
  have hl : simplicialJoinInl K B ≫ l.l = f := by
    have hi : simplicialJoinInl K A ≫ i = simplicialJoinInl K B := by
      simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 K) j
    calc
      simplicialJoinInl K B ≫ l.l = (simplicialJoinInl K A ≫ i) ≫ l.l := by rw [hi]
      _ = f := by rw [Category.assoc, l.fac_left]; exact a'.property
  let m := (simplicialUndercategoryHomEquiv f B).symm ⟨l.l, hl⟩
  have hm : (simplicialUndercategoryHomEquiv f B m).val = l.l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv f A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hm]
    exact l.fac_left
  · apply (simplicialUndercategoryHomEquiv (f ≫ p) B).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, hm]
    exact l.fac_right

/-- **HTT Lemma 5.4.5.3**, for the shared categorical fibrations and arbitrary simplicial sets.
For a categorical fibration `p : X ⟶ Y` and any diagram `f : K ⟶ X`, the induced map
`X_{f/} ⟶ Y_{pf/}` is a categorical fibration. -/
theorem categoricalFibrations_simplicialUndercategoryPostcomp {K X Y : SSet.{u}} (f : K ⟶ X)
    {p : X ⟶ Y} (hp : categoricalFibrations p) :
    categoricalFibrations (simplicialUndercategoryPostcomp f p) := by
  rintro A B j ⟨hj, he⟩
  let : Mono j := hj
  exact hasLiftingProperty_simplicialUndercategoryPostcomp j f p
    (hp _ ⟨simplicialJoin_map_mono (𝟙 K) j,
      categoricalEquivalences_simplicialJoin_map (categoricalEquivalences.of_isIso (𝟙 K)) he⟩)

/-- **HTT Lemma 5.4.5.3**, for the Book categorical-fibration test and arbitrary simplicial
sets. The joined map is a categorical equivalence by HTT Corollary 4.2.1.3. -/
theorem isCategoricalFibration_simplicialUndercategoryPostcomp {K X Y : SSet.{u}} (f : K ⟶ X)
    {p : X ⟶ Y} (hp : SimplicialMap.IsCategoricalFibration p) :
    SimplicialMap.IsCategoricalFibration (simplicialUndercategoryPostcomp f p) :=
  fun j _ hj ↦
    have : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) := simplicialJoin_map_mono (𝟙 K) j
    hasLiftingProperty_simplicialUndercategoryPostcomp j f p
      (hp _ (isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.id K) hj))

end HigherToposTheory
