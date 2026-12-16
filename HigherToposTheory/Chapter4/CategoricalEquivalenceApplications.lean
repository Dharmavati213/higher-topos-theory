module

public import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter3.MarkedMappingSpaces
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
  (`exists_isCategoricalEquivalence_not_isNCategory`). The case `n ≥ 1` is not treated here.
* [HTT §3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=173), the definition after
  Proposition 3.1.3.3: `MarkedSSet.IsCartesianEquivalence`, through condition (1) of that
  proposition. Remark 3.1.3.4, its conclusion: a map over `S` that is marked anodyne is a
  Cartesian equivalence (`MarkedSSet.isCartesianEquivalence_of_markedAnodyne`). The equivalence of
  conditions (1) and (2) of Proposition 3.1.3.3 is not proved.
* [HTT Remark 1.1.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43), an example
  separating the two notions: `Δ¹ ⟶ Δ⁰` is a weak homotopy equivalence
  (`simplicialGeometricWeakEquivalences_stdSimplex`) but not a categorical equivalence
  (`SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint`).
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

/-! ### HTT §3.1.3: Cartesian equivalences and Remark 3.1.3.4 -/

namespace MarkedSSet

variable {S : SSet.{u}}

/-- **HTT §3.1.3, the definition after Proposition 3.1.3.3.** A map `f : X ⟶ Y` of marked
simplicial sets over `S` is a *Cartesian equivalence* when, for every Cartesian fibration
`p : Z ⟶ S` with `Z` in the universe of `S`, precomposition with `f`, from `Map♭_S(Y, Z♮)` to
`Map♭_S(X, Z♮)`, is a categorical equivalence in the sense of HTT Definition 1.1.5.14. Both
sides are ∞-categories (Remark 3.1.3.1), and the source uses "equivalence of ∞-categories" for a
categorical equivalence between ∞-categories.

This is condition (1) of Proposition 3.1.3.3. The source defines Cartesian equivalences by the
equivalent conditions of that proposition; condition (2), on the largest Kan complexes
`Map♯_S`, and the equivalence of the two conditions are not formalized here. -/
def IsCartesianEquivalence {X Y : MarkedSSetOver S} (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
    SimplicialMap.IsCategoricalEquivalence
      (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p))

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

/-! ### HTT Remark 1.1.5.16: an example -/

namespace SimplicialMap

/-- Every arrow of the homotopy category of `Δ[n]` goes up in the vertex order. This repeats
`CategoricalEquivalenceClosureTests.le_of_hom` of `tests/CategoricalEquivalenceClosure.lean`. -/
private theorem le_of_homotopyCategory_hom {n : ℕ} {a b : (Δ[n] : SSet.{u}).HomotopyCategory}
    (φ : a ⟶ b) : HomotopyCategory.objEquiv a 0 ≤ HomotopyCategory.objEquiv b 0 := by
  induction φ using HomotopyCategory.hom_rec with
  | @homMk x y e =>
    have h₀ : (Δ[n] : SSet.{u}).δ 1 e.edge 0 = e.edge 0 := rfl
    have h₁ : (Δ[n] : SSet.{u}).δ 0 e.edge 0 = e.edge 1 := rfl
    rw [e.src_eq] at h₀
    rw [e.tgt_eq] at h₁
    change x 0 ≤ y 0
    rw [h₀, h₁]
    exact stdSimplex.monotone_apply e.edge (Fin.zero_le 1)
  | comp _ _ hf hg => exact hf.trans hg

/-- **An example for HTT Remark 1.1.5.16.** `Δ¹ ⟶ Δ⁰` is not a categorical equivalence in the
sense of HTT Definition 1.1.5.14, although it is a weak homotopy equivalence
(`simplicialGeometricWeakEquivalences_stdSimplex`). Otherwise, by two-out-of-three, so would be
the inclusion of the vertex `0`, which composes with it to the identity of `Δ⁰`. In the homotopy
category of `Δ¹` every arrow goes up in the vertex order, so the vertex `1` is not isomorphic to
`0` and lies outside the essential image of that inclusion. -/
theorem not_isCategoricalEquivalence_stdSimplex_one_toPoint :
    ¬ IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  intro h
  have h₀ : IsCategoricalEquivalence (stdSimplex.{u}.δ (1 : Fin 2)) :=
    h.of_postcomp (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ _) (𝟙 _)]
      exact .id _)
  have := h₀.isEquivalence_mapHomotopyCategory
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (mapHomotopyCategory (stdSimplex.{u}.δ (1 : Fin 2)))
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1))
  induction a using HomotopyCategory.rec with
  | mk x =>
    obtain rfl : x = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact absurd (le_of_homotopyCategory_hom e.inv) (by decide)

end SimplicialMap

end HigherToposTheory
