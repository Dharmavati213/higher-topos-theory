module

public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter1.RelativeCubicalLifting
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Cube extensions in truncated Kan complexes

For the reverse implication of HTT Proposition 2.3.4.18, printed p. 113 of
the April 2017 edition, a map from a cubical boundary must extend over the
actual simplicial cube. Extend its realization, take the singular adjoint,
and descend across the realization–singular unit. The descent retains
the given simplicial boundary exactly.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet Simplicial
open LeanFormalizations.Quasicategories
open scoped Topology unitInterval Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem exists_extension_of_categoricalEquivalence
    {A B K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory]
    (i : A ⟶ B) [Mono i] {q : K ⟶ L} (hq : categoricalEquivalences q)
    (a : A ⟶ K) (b : B ⟶ L) (h : i ≫ b = a ≫ q) :
    ∃ c : B ⟶ K, i ≫ c = a := by
  obtain ⟨P, _, s, r, t, hsr, hst, _, ht⟩ := hq.exists_brownFactorization
  have sq : CommSq (a ≫ s) i t b := ⟨by rw [Category.assoc, hst, h]⟩
  obtain ⟨l⟩ := ((ht i (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  refine ⟨l.l ≫ r, ?_⟩
  rw [← Category.assoc, l.fac_left, Category.assoc, hsr, Category.comp_id]

/-- Triviality of the geometric homotopy groups in degree `d` supplies a
strict simplicial extension on the `(d + 1)`-cube. -/
theorem exists_simplicialCube_extension_of_subsingleton_homotopyGroup {K : SSet.{u}} [K.KanComplex]
    (d : ℕ) (h : ∀ x : |K|, Subsingleton (π_ d |K| x))
    (a : (simplicialCubeBoundary (d + 1) : SSet.{u}) ⟶ K) :
    ∃ b : simplicialCube (d + 1) ⟶ K, (simplicialCubeBoundary (d + 1)).ι ≫ b = a := by
  let B := simplicialCubeBoundary.{u} (d + 1)
  let D := simplicialCube.{u} (d + 1)
  let e := RealizedBooleanCube.boundaryHomeo.{u} (d + 1)
  let f : C(↥(Cube.boundary (Fin (d + 1))), |K|) := (toTop.map a).hom.comp e.symm
  obtain ⟨g, hg⟩ := exists_cube_extension_of_subsingleton_homotopyGroup h f
  let G : |D| ⟶ |K| := TopCat.ofHom (g.comp (RealizedBooleanCube.homeo (d + 1)))
  have hG : toTop.map B.ι ≫ G = toTop.map a := by
    ext x
    change g (RealizedBooleanCube.homeo (d + 1) (toTop.map B.ι x)) = toTop.map a x
    rw [← RealizedBooleanCube.boundaryHomeo_apply]
    exact (hg (e x)).trans (congrArg (toTop.map a) (e.symm_apply_apply x))
  let η : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  let b := (sSetTopAdj.homEquiv D |K|) G
  have hb : B.ι ≫ b = a ≫ η := by
    change B.ι ≫ (sSetTopAdj.homEquiv D |K|) G = _
    rw [← Adjunction.homEquiv_naturality_left, hG, Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality a).symm
  have : (TopCat.toSSet.obj |K|).KanComplex := singularSet_kanComplex _
  have hη := (isIso_toKanHomotopyCategory_map_iff_of_kan η).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_unit K))
  exact exists_extension_of_categoricalEquivalence B.ι
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan η).2 hη) a b hb

/-- For a `k`-truncated Kan complex, all simplicial cube boundaries in
dimension `m` with `k < m - 1` extend. In dimension zero the inequality
forces weak contractibility and the extension supplies a vertex. -/
theorem IsHomotopyTruncated.exists_simplicialCube_extension {K : SSet.{u}} [K.KanComplex]
    {k : ℤ} (h : IsHomotopyTruncated k K) (m : ℕ) (hm : k < (m : ℤ) - 1)
    (a : (simplicialCubeBoundary m : SSet.{u}) ⟶ K) :
    ∃ b : simplicialCube m ⟶ K, (simplicialCubeBoundary m).ι ≫ b = a := by
  by_cases hk : k ≤ -2
  · have hc : IsWeaklyContractible K := by simpa only [IsHomotopyTruncated, ite_eq_left hk] using h
    let p := stdSimplex.isTerminalObj₀.from K
    have : Fibration p := (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    obtain ⟨r, ⟨H⟩, ⟨L⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan p).1
      ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map K).1 hc)
    have hp := rlp_monomorphisms_of_fibration_of_homotopyInverse p r H L
    let i := (simplicialCubeBoundary m).ι
    have sq : CommSq a i p (stdSimplex.isTerminalObj₀.from (simplicialCube m)) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    obtain ⟨l⟩ := ((hp i (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩
  · simp only [IsHomotopyTruncated, ite_eq_right hk] at h
    cases m with
    | zero => exfalso; omega
    | succ d =>
      apply exists_simplicialCube_extension_of_subsingleton_homotopyGroup d _ a
      intro x
      cases d with
      | zero =>
        have := h.1 (by omega)
        exact (HomotopyGroup.pi0EquivZerothHomotopy (X := |K|) (x := x)).subsingleton
      | succ d => exact h.2 d (by omega) x

end HigherToposTheory
