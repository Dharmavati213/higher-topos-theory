module

public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.SingularWeakEquivalences

/-!
# Low truncation of Kan complexes

HTT Example 2.3.4.17, April 2017 edition, printed p. 112. The zeroth
truncation is detected by the actual map to the constant simplicial set
of components. A nonempty `(-1)`-truncated Kan complex is contractible.
-/

public section

open CategoryTheory Limits LeanFormalizations.Quasicategories Opposite SSet Simplicial
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory

noncomputable section

private theorem subsingleton_discrete_homotopyGroup {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (x : D) (d : ℕ) : Subsingleton (π_ (d + 1) D x) := by
  let z : I^(Fin (d + 1)) := fun _ ↦ 0
  have hz : z ∈ Cube.boundary (Fin (d + 1)) := ⟨0, Or.inl rfl⟩
  have h (p : GenLoop (Fin (d + 1)) D x) (t : I^(Fin (d + 1))) : p t = x :=
    (p.val.continuous.isConst_of_preconnectedSpace t z).trans (GenLoop.boundary p z hz)
  constructor
  intro p q
  refine Quotient.inductionOn₂ p q fun a b ↦ ?_
  exact congrArg (fun p : GenLoop (Fin (d + 1)) D x ↦ (⟦p⟧ : π_ (d + 1) D x))
    (GenLoop.ext _ _ fun t ↦ (h a t).trans (h b t).symm)

private def discreteZerothHomotopyEquiv (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    ZerothHomotopy D ≃ D where
  toFun := ZerothHomotopy.lift id (fun _ _ p ↦ by
    simpa only [id_eq, Path.source, Path.target] using p.continuous.isConst_of_preconnectedSpace 0 1)
  invFun := ZerothHomotopy.mk
  left_inv a := by
    induction a with
    | mk x => rfl
  right_inv _ := rfl

private theorem zerothHomotopyMap_realizedLabel_bijective (X : SSet.{u}) :
    Function.Bijective (zerothHomotopyMap (realizedLabel X).hom) := by
  let D := TopCat.discrete.obj (π₀ X)
  let e := realizationComponentEquiv X
  let f := discreteZerothHomotopyEquiv D
  have h : zerothHomotopyMap (realizedLabel X).hom ∘ e = f.symm := by
    funext a
    obtain ⟨v, rfl⟩ := π₀.mk_surjective a
    change zerothHomotopyMap (realizedLabel X).hom (realizationComponentEquiv X (π₀.mk v)) =
      ZerothHomotopy.mk (show D from π₀.mk v)
    rw [realizationComponentEquiv_mk, zerothHomotopyMap_mk, realizedLabel_vertex]
  apply (Function.Bijective.of_comp_iff _ e.bijective).1
  rw [h]
  exact f.symm.bijective

private theorem weakEquivalence_componentLabel_iff (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (componentLabel X) ↔
      IsWeakHomotopyEquivalence (realizedLabel X).hom := by
  let D := TopCat.discrete.obj (π₀ X)
  let e := TopCat.toSSetIsoConst D
  let f := componentLabel X ≫ e.inv
  have h : realizedLabel X = toTop.map f ≫ sSetTopAdj.counit.app D :=
    sSetTopAdj.homEquiv_counit X D f
  have hi := isWeakHomotopyEquivalence_of_isIso (toTop.map e.inv)
  have hc := singularEvaluationCounit_isWeakHomotopyEquivalence D
  have hf : simplicialGeometricWeakEquivalences f ↔
      IsWeakHomotopyEquivalence (realizedLabel X).hom := by
    change IsWeakHomotopyEquivalence (toTop.map f).hom ↔ _
    rw [h, TopCat.hom_comp]
    exact (hc.comp_left_iff _).symm
  refine Iff.trans ?_ hf
  have hmap : toTop.map f = toTop.map (componentLabel X) ≫ toTop.map e.inv :=
    Functor.map_comp toTop (componentLabel X) e.inv
  change IsWeakHomotopyEquivalence (toTop.map (componentLabel X)).hom ↔
    IsWeakHomotopyEquivalence (toTop.map f).hom
  rw [hmap, TopCat.hom_comp]
  exact (hi.comp_left_iff _).symm

/-- The canonical map to the discrete simplicial set of components is a
simplicial homotopy equivalence precisely when the Kan complex is `0`-truncated. -/
theorem isHomotopyTruncated_zero_iff_componentLabel {X : SSet.{u}} [X.KanComplex] :
    IsHomotopyTruncated 0 X ↔ HasSimplicialHomotopyInverse (componentLabel X) := by
  let : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (π₀ X)) :=
    kanComplex_const (π₀ X)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    weakEquivalence_componentLabel_iff]
  constructor
  · intro h
    refine ⟨zerothHomotopyMap_realizedLabel_bijective X, fun x d ↦ ?_⟩
    have : Subsingleton (π_ (d + 1) |X| x) :=
      (by simpa [IsHomotopyTruncated] using h :
        ∀ (d : ℕ) (_ : (0 : ℤ) < (d : ℤ) + 1) (x : |X|),
          Subsingleton (π_ (d + 1) |X| x)) d (by omega) x
    have := subsingleton_discrete_homotopyGroup (realizedLabel X x) d
    exact Function.bijective_of_subsingleton' _
  · intro h
    simp only [IsHomotopyTruncated, show ¬ (0 : ℤ) ≤ -2 by decide, ite_false]
    exact ⟨fun hneg ↦ (lt_irrefl (0 : ℤ) hneg).elim,
      fun d _ x ↦ (h.groupIso x d).toEquiv.subsingleton_congr.2
        (subsingleton_discrete_homotopyGroup (realizedLabel X x) d)⟩

/-- A constant simplicial set is `0`-truncated. -/
theorem isHomotopyTruncated_zero_const (A : Type u) :
    IsHomotopyTruncated 0 ((Functor.const SimplexCategoryᵒᵖ).obj A : SSet.{u}) := by
  let D := TopCat.discrete.obj A
  let e := TopCat.toSSetIsoConst D
  have h : IsHomotopyTruncated 0 (TopCat.toSSet.obj D) := by
    simp only [IsHomotopyTruncated, show ¬ (0 : ℤ) ≤ -2 by decide, ite_false]
    refine ⟨fun hneg ↦ (lt_irrefl (0 : ℤ) hneg).elim, fun d _ x ↦ ?_⟩
    exact ((singularEvaluationCounit_isWeakHomotopyEquivalence D).groupIso x d).toEquiv.subsingleton_congr.2
      (subsingleton_discrete_homotopyGroup (show D from (sSetTopAdj.counit.app D) x) d)
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (isWeakHomotopyEquivalence_of_isIso (toTop.map e.hom)) 0).1 h

/-- A Kan complex is `0`-truncated precisely when it is simplicially homotopy
equivalent to a discrete space, represented by a constant simplicial set. -/
theorem isHomotopyTruncated_zero_iff_equivalent_const {X : SSet.{u}} [X.KanComplex] :
    IsHomotopyTruncated 0 X ↔
      ∃ (A : Type u) (f : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A),
        HasSimplicialHomotopyInverse f := by
  constructor
  · intro h
    exact ⟨π₀ X, componentLabel X, isHomotopyTruncated_zero_iff_componentLabel.1 h⟩
  · rintro ⟨A, f, hf⟩
    let : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj A) := kanComplex_const A
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hf 0).2
      (isHomotopyTruncated_zero_const A)

private theorem minusOne_conditions (X : SSet.{u}) :
    IsHomotopyTruncated (-1) X ↔ Subsingleton (ZerothHomotopy |X|) ∧
      ∀ (d : ℕ) (x : |X|), Subsingleton (π_ (d + 1) |X| x) := by
  simp only [IsHomotopyTruncated, show ¬ (-1 : ℤ) ≤ -2 by decide, ite_false,
    show (-1 : ℤ) < 0 by decide, true_implies]
  exact and_congr_right' ⟨fun h d ↦ h d (by omega), fun h d _ ↦ h d⟩

private theorem minusOne_point : IsHomotopyTruncated (-1) (Δ[0] : SSet.{u}) := by
  rw [minusOne_conditions]
  have : DiscreteTopology |(Δ[0] : SSet.{u})| := Subsingleton.discreteTopology
  exact ⟨ZerothHomotopy.mk_surjective.subsingleton, fun d x ↦ subsingleton_discrete_homotopyGroup x d⟩

private theorem empty_realization_of_no_vertices (X : SSet.{u}) (h : IsEmpty (X _⦋0⦌)) :
    IsEmpty |X| :=
  ⟨fun x ↦ by
    obtain ⟨v, _⟩ := π₀.mk_surjective ((realizationComponentEquiv X).symm (ZerothHomotopy.mk x))
    exact h.false v⟩

/-- A `(-1)`-truncated Kan complex is empty or contractible. Contractibility
is stated as an actual simplicial homotopy inverse to the map to the point. -/
theorem isHomotopyTruncated_neg_one_iff {X : SSet.{u}} [X.KanComplex] :
    IsHomotopyTruncated (-1) X ↔ Nonempty (IsInitial X) ∨
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  classical
  constructor
  · intro h
    by_cases hX : IsEmpty (X _⦋0⦌)
    · exact Or.inl (nonempty_isInitial_iff_isEmpty.2 hX)
    · right
      obtain ⟨v⟩ := not_isEmpty_iff.mp hX
      obtain ⟨h₀, hpos⟩ := (minusOne_conditions X).1 h
      have : Nonempty (ZerothHomotopy |X|) := ⟨ZerothHomotopy.mk (realizedVertex v)⟩
      obtain ⟨hpt₀, hpt⟩ := (minusOne_conditions (Δ[0] : SSet.{u})).1 minusOne_point
      apply isHomotopyTruncated_neg_two_iff.1
      simp only [IsHomotopyTruncated, le_refl, ite_true]
      change IsWeakHomotopyEquivalence (toTop.map (stdSimplex.isTerminalObj₀.from X)).hom
      refine ⟨Function.bijective_of_subsingleton' _, fun x d ↦ ?_⟩
      have := hpos d x
      have := hpt d ((toTop.map (stdSimplex.isTerminalObj₀.from X)) x)
      exact Function.bijective_of_subsingleton' _
  · rintro (h | h)
    · let : IsEmpty |X| := empty_realization_of_no_vertices X (nonempty_isInitial_iff_isEmpty.1 h)
      exact (minusOne_conditions X).2 ⟨ZerothHomotopy.mk_surjective.subsingleton,
        fun _ x ↦ isEmptyElim x⟩
    · exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence h (-1)).2 minusOne_point

end

end HigherToposTheory
