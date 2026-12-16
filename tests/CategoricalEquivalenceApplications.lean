import HigherToposTheory

/-!
Root-import regressions for `HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`, the
uses of the comparison of the shared categorical-equivalence test with HTT Definition 1.1.5.14.
Run with `lake env lean -DwarningAsError=true tests/CategoricalEquivalenceApplications.lean` after
building the Book.

* **Proposition 2.3.3.8 (4).** For the nerve `B` of the codiscrete category on `Bool` over `Δ⁰`,
  the inclusion of the minimal model, pulled back along `Δ¹ ⟶ Δ⁰`, is a categorical equivalence.
* **Remark 2.3.4.6.** The nerve of the codiscrete category on `Bool` is categorically equivalent
  to `Δ⁰` in both directions and is not a `(−1)`-category. Categorical equivalences do not preserve
  being an `n`-category for `n = 0` and `n = -1`.
* **Negative control for 2.3.4.6, and an illustration of Remark 1.1.5.16.** `Δ¹` is the nerve
  of the order `0 < 1`, which has no arrow from `1` to `0`. Its map to `Δ⁰` is a weak homotopy
  equivalence but not a categorical equivalence. Remark 1.1.5.16 prints no example.
* **Remark 3.1.3.4.** The marked anodyne inclusion `(Λ²₁)♭ ⊆ (Δ²)♭` over `Δ⁰` is a Cartesian
  equivalence. Unfolding the definition, for every ∞-category `Q` the precomposition map
  `Map♭_{Δ⁰}((Δ²)♭, Q♮) ⟶ Map♭_{Δ⁰}((Λ²₁)♭, Q♮)`, identified with `Fun(Δ², Q) ⟶ Fun(Λ²₁, Q)`,
  is a categorical equivalence. Negative control: `∅♭ ⊆ (Δ⁰)♭` over `Δ⁰` is not a Cartesian
  equivalence, as the test against `Z = ∅` fails.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace CategoricalEquivalenceApplicationsTests
noncomputable section

/-! ### Proposition 2.3.3.8 -/

example {X S T : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (g : T ⟶ S) :
    SimplicialMap.IsCategoricalEquivalence (pullback.map ((minimalModel p).ι ≫ p) g p g
      (minimalModel p).ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  isCategoricalEquivalence_minimalModel_pullback p g

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    ∃ (X' : X.Subcomplex) (r : X ⟶ X'), X'.ι ≫ r = 𝟙 _ ∧
      IsMinimalInnerFibration (X'.ι ≫ p) ∧ r ≫ X'.ι ≫ p = p ∧
      IsHomotopicRelOver p X'.ι X'.ι p (𝟙 X) (r ≫ X'.ι) ∧
      ∀ {T : SSet.{u}} (g : T ⟶ S), SimplicialMap.IsCategoricalEquivalence
        (pullback.map (X'.ι ≫ p) g p g X'.ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  exists_minimalModel_isCategoricalEquivalence p

/-- The nerve of the codiscrete category on `Bool`. -/
abbrev B : SSet.{0} := nerve (Codiscrete Bool)

/-- Its projection to `Δ⁰`. -/
abbrev q : B ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from B

instance : InnerFibration q :=
  (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance

-- The minimal model of `B` over `Δ⁰`, pulled back along `Δ¹ ⟶ Δ⁰`.
example : SimplicialMap.IsCategoricalEquivalence
    (pullback.map ((minimalModel q).ι ≫ q) (stdSimplex.isTerminalObj₀.from Δ[1]) q
      (stdSimplex.isTerminalObj₀.from Δ[1]) (minimalModel q).ι (𝟙 _) (𝟙 _) (by simp)
      (by simp)) :=
  isCategoricalEquivalence_minimalModel_pullback q _

/-! ### Remark 2.3.4.6 -/

example {E : Type u} [SmallCategory E] [∀ a b : E, Unique (a ⟶ b)] (x : E) :
    SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (nerve E)) ∧
      SimplicialMap.IsCategoricalEquivalence (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E) :=
  isCategoricalEquivalence_nerve_of_unique x

-- The codiscrete category on `Bool` has two uniquely isomorphic objects: its nerve is
-- categorically equivalent to `Δ⁰`, both ways, but it is not a `(−1)`-category.
example : SimplicialMap.IsCategoricalEquivalence
    (stdSimplex.isTerminalObj₀.from (nerve (Codiscrete (ULift.{u} Bool)))) :=
  (isCategoricalEquivalence_nerve_of_unique ⟨ULift.up true⟩).1

example : SimplicialMap.IsCategoricalEquivalence
    (SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} false))) :
      Δ[0] ⟶ nerve (Codiscrete (ULift.{u} Bool))) :=
  (isCategoricalEquivalence_nerve_of_unique _).2

example : ¬ IsNCategory (-1) (nerve (Codiscrete Bool)) :=
  not_isNCategory_neg_one_nerve (x := ⟨true⟩) (y := ⟨false⟩) (by simp)

-- Categorical equivalences do not preserve being a `0`-category or a `(−1)`-category.
example : ∃ (C D : SSet.{u}) (f : C ⟶ D), C.Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence f ∧ IsNCategory 0 D ∧ ¬ IsNCategory 0 C :=
  exists_isCategoricalEquivalence_not_isNCategory le_rfl

example : ∃ (C D : SSet.{u}) (f : C ⟶ D), C.Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence f ∧ IsNCategory (-1) D ∧ ¬ IsNCategory (-1) C :=
  exists_isCategoricalEquivalence_not_isNCategory (by norm_num)

/-! ### Negative control, and an illustration of Remark 1.1.5.16 -/

-- `Δ¹ ⟶ Δ⁰` is a weak homotopy equivalence but not a categorical equivalence.
example : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  simplicialGeometricWeakEquivalences_stdSimplex _

example : ¬ SimplicialMap.IsCategoricalEquivalence
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint

-- So the hypothesis of `isCategoricalEquivalence_nerve_of_unique` cannot be dropped: `Δ¹` is the
-- nerve of `Fin 2`, which has no arrow from `1` to `0`.
example : ¬ SimplicialMap.IsCategoricalEquivalence
    (stdSimplex.isTerminalObj₀.from (nerve (ULift.{u} (Fin 2)))) := by
  intro h
  refine SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint.{u} ?_
  have e : (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) :=
    stdSimplex.isoNerve.{u} 1
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (e.hom ≫ stdSimplex.isTerminalObj₀.from _)]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom).comp h

/-! ### Remark 3.1.3.4 -/

/-- `K♭` over `Δ⁰`. -/
abbrev flatOverPoint (K : SSet.{u}) : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (flat.obj K) (stdSimplex.isTerminalObj₀.from K)

/-- The inclusion `(Λ²₁)♭ ⊆ (Δ²)♭` over `Δ⁰`. -/
def hornOverPoint :
    flatOverPoint (Λ[2, 1] : SSet.{u}) ⟶ flatOverPoint (Δ[2] : SSet.{u}) :=
  Over.homMk (flat.map Λ[2, 1].ι) (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem isCartesianEquivalence_hornOverPoint : IsCartesianEquivalence hornOverPoint.{u} :=
  isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_flat_map_horn_ι (by decide) (by decide))

-- For every ∞-category `Q`, precomposition `Map♭_{Δ⁰}((Δ²)♭, Q♮) ⟶ Map♭_{Δ⁰}((Λ²₁)♭, Q♮)`,
-- identified with `Fun(Δ², Q) ⟶ Fun(Λ²₁, Q)`, is a categorical equivalence.
example (Q : SSet.{u}) [Q.Quasicategory] : SimplicialMap.IsCategoricalEquivalence
    (flatMapOverPrecomp hornOverPoint (MarkedSSetOver.mk
      (natural _ (isCartesianFibration_toPoint Q)) (stdSimplex.isTerminalObj₀.from Q))) :=
  isCartesianEquivalence_hornOverPoint _ (isCartesianFibration_toPoint Q)

-- Negative control: the definition is not vacuous. `∅♭ ⊆ (Δ⁰)♭` over `Δ⁰` is not a Cartesian
-- equivalence: for `Z = ∅`, `Map♭_{Δ⁰}((Δ⁰)♭, ∅♮)` has no vertex but `Map♭_{Δ⁰}(∅♭, ∅♮)` has one.

/-- The empty simplicial set, as the nerve of the empty category. -/
abbrev emptyNerve : SSet.{u} := nerve (Discrete PEmpty.{u + 1})

/-- The inclusion `∅♭ ⊆ (Δ⁰)♭` over `Δ⁰`. -/
def emptyOverPoint : flatOverPoint emptyNerve.{u} ⟶ flatOverPoint (Δ[0] : SSet.{u}) :=
  Over.homMk (flat.map (stdSimplex.isTerminalObj₀.from _))
    (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

example : ¬ IsCartesianEquivalence emptyOverPoint.{u} := fun h ↦ by
  have hE := isCartesianFibration_toPoint emptyNerve.{u}
  let Z := MarkedSSetOver.mk (natural _ hE) (stdSimplex.isTerminalObj₀.from emptyNerve)
  have := (h _ hE).isEquivalence_mapHomotopyCategory
  let v := (flatMapOverEquiv Δ[0] (flatOverPoint emptyNerve) Z).symm
    ⟨CartesianMonoidalCategory.snd _ _ ≫ (flatHomEquiv emptyNerve (natural _ hE)).symm (𝟙 _),
      hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage
    (mapHomotopyCategory (flatMapOverPrecomp emptyOverPoint Z))
    (SSet.HomotopyCategory.mk (yonedaEquiv v))
  induction a using SSet.HomotopyCategory.rec with
  | mk x =>
    let φ : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ emptyNerve :=
      (flatMapOverEquiv Δ[0] (flatOverPoint Δ[0]) Z (yonedaEquiv.symm x)).1.hom
    exact (yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ φ)).obj 0 |>.as.elim

-- The definition, unfolded.
example {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
      SimplicialMap.IsCategoricalEquivalence
        (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  Iff.rfl

end

end CategoricalEquivalenceApplicationsTests
