module

public import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter3.CartesianEquivalences
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Applications of the comparison with Definition 1.1.5.14

`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences` shows that every map in the
shared `SSet.categoricalEquivalences` is a categorical equivalence in the sense of
[HTT Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43), and
`SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms` does the same for maps with the
right lifting property against all monomorphisms. Several Book results were proved only for the
shared test. This module restates them with the printed notion (hub issue #1961).

* [HTT Proposition 2.3.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=121), part (4):
  `isCategoricalEquivalence_minimalModel_pullback`, and all four parts for one witness in
  `exists_minimalModel_isCategoricalEquivalence`.
* [HTT Remark 2.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=126): if any two
  objects of a category are joined by exactly one morphism, its nerve and `Δ⁰` are categorically
  equivalent in both directions (`isCategoricalEquivalence_nerve_of_unique`). With the nerve `J` of
  the walking isomorphism, which is such a nerve, categorical equivalences do not preserve the
  property of being an `n`-category for any `n ≤ 0`
  (`exists_isCategoricalEquivalence_not_isNCategory`). Every integer `n` is treated, with another
  witness, in `HigherToposTheory.Chapter2.NCategoryNoninvariance`
  (`exists_categoricalEquivalence_point_not_isNCategory`).
* [HTT Remark 3.1.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=173), its
  conclusion: a map over `S` that is marked anodyne is a Cartesian equivalence
  (`MarkedSSet.isCartesianEquivalence_of_markedAnodyne`). Cartesian equivalences are
  `MarkedSSet.IsCartesianEquivalence` of `HigherToposTheory.Chapter3.CartesianEquivalences`,
  defined through condition (1) of Proposition 3.1.3.3. The equivalence of conditions (1) and (2) of that proposition is proved in
  `HigherToposTheory.Chapter3.MarkedMappingCoreCriterion`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-! ### HTT Proposition 2.3.3.8, part (4) -/

section MinimalModels

variable {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]

/-- **HTT Proposition 2.3.3.8, part (4).** For an inner fibration `p : X ⟶ S` with minimal model
`X′` and any map `g : T ⟶ S`, the inclusion `X′ ×_S T ⟶ X ×_S T` is a categorical equivalence in
the sense of HTT Definition 1.1.5.14. It passes the shared test
(`categoricalEquivalences_minimalModel_pullback`), which implies the printed notion. -/
theorem isCategoricalEquivalence_minimalModel_pullback {T : SSet.{u}} (g : T ⟶ S) :
    SimplicialMap.IsCategoricalEquivalence (pullback.map ((minimalModel p).ι ≫ p) g p g
      (minimalModel p).ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_minimalModel_pullback p g)

/-- **HTT Proposition 2.3.3.8.** An inner fibration `p : X ⟶ S` admits a retraction `r` onto a
simplicial subset `X′` such that `p|X′` is a minimal inner fibration, `p ∘ r = p`, `r` is homotopic
over `S` to the identity of `X` relative to `X′`, and for every `g : T ⟶ S` the inclusion
`X′ ×_S T ⟶ X ×_S T` is a categorical equivalence in the sense of HTT Definition 1.1.5.14. This is
`exists_minimalModel` with part (4) for the printed notion. -/
theorem exists_minimalModel_isCategoricalEquivalence :
    ∃ (X' : X.Subcomplex) (r : X ⟶ X'), X'.ι ≫ r = 𝟙 _ ∧
      IsMinimalInnerFibration (X'.ι ≫ p) ∧ r ≫ X'.ι ≫ p = p ∧
      IsHomotopicRelOver p X'.ι X'.ι p (𝟙 X) (r ≫ X'.ι) ∧
      ∀ {T : SSet.{u}} (g : T ⟶ S), SimplicialMap.IsCategoricalEquivalence
        (pullback.map (X'.ι ≫ p) g p g X'.ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  ⟨minimalModel p, minimalModelRetraction p, ι_minimalModelRetraction p,
    isMinimalInnerFibration_minimalModel p, minimalModelRetraction_comp p,
    isHomotopicRelOver_minimalModelRetraction p,
    fun g ↦ isCategoricalEquivalence_minimalModel_pullback p g⟩

end MinimalModels

/-! ### HTT Remark 2.3.4.6 -/

/-- **HTT Remark 2.3.4.6, the example.** If any two objects of `E` are joined by exactly one
morphism, then for any object `x` both `N(E) ⟶ Δ⁰` and the inclusion `Δ⁰ ⟶ N(E)` at `x` are
categorical equivalences in the sense of HTT Definition 1.1.5.14. Both pass the shared test
(`categoricalEquivalences_nerve_of_unique`). -/
theorem isCategoricalEquivalence_nerve_of_unique {E : Type u} [Category.{v} E]
    [∀ a b : E, Unique (a ⟶ b)] (x : E) :
    SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (nerve E)) ∧
      SimplicialMap.IsCategoricalEquivalence
        (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E) :=
  ⟨.of_categoricalEquivalences _ (categoricalEquivalences_nerve_of_unique x).1,
    .of_categoricalEquivalences _ (categoricalEquivalences_nerve_of_unique x).2⟩

/-- **HTT Remark 2.3.4.6, failure of invariance for `n ≤ 0`.** For every integer `n ≤ 0` there is
a categorical equivalence `C ⟶ D` of ∞-categories, in the sense of HTT Definition 1.1.5.14, such
that `D` is an `n`-category and `C` is not. The witness is `J ⟶ Δ⁰` for the nerve `J` of the
walking isomorphism, whose two objects are joined by exactly one morphism each way. `J` is not a
`0`-category (`not_isNCategory_zero_coherentIso`), hence not an `n`-category for any `n ≤ 0`,
while `Δ⁰` is an `n`-category for every `n`. -/
theorem exists_isCategoricalEquivalence_not_isNCategory {n : ℤ} (hn : n ≤ 0) :
    ∃ (C D : SSet.{u}) (f : C ⟶ D), C.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence f ∧
      IsNCategory n D ∧ ¬ IsNCategory n C :=
  ⟨coherentIso.{u}, Δ[0], stdSimplex.isTerminalObj₀.from _, inferInstance,
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).1,
    isNCategory_stdSimplex_zero n, fun h ↦ not_isNCategory_zero_coherentIso (h.of_le hn)⟩

/-! ### HTT Remark 3.1.3.4 -/

namespace MarkedSSet

variable {S : SSet.{u}}

/-- **HTT Remark 3.1.3.4.** A map over `S` whose underlying map of marked simplicial sets is marked
anodyne is a Cartesian equivalence. For every Cartesian fibration `Z ⟶ S`, precomposition with
`f` lifts against every monomorphism, being a trivial Kan fibration
(`trivialKanFibrations_flatMapOverPrecomp_natural`). Hence it is a categorical equivalence in the
sense of HTT Definition 1.1.5.14. -/
theorem isCartesianEquivalence_of_markedAnodyne {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (hf : markedAnodyne f.left) : IsCartesianEquivalence f := fun _ _ hp ↦
  .of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_flatMapOverPrecomp_natural f hf hp)

end MarkedSSet

end HigherToposTheory
