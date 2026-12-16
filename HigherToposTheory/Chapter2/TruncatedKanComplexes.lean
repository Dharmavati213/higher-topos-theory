module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Truncated Kan complexes

[HTT Definition 2.3.4.15 and Remark 2.3.4.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=130)
in the Book's geometric model. Truncation is invariant under weak homotopy
equivalence: path components compare directly, and for positive homotopy
groups one transports the basepoint along a path to a point in the image.
For Kan complexes this gives invariance under simplicial homotopy
equivalence and identifies the contractible endpoint with an actual
simplicial homotopy equivalence to the point.
-/

public section

open CategoryTheory LeanFormalizations.Quasicategories SSet
open scoped Simplicial Topology

universe u

namespace HigherToposTheory

/-- **HTT Definition 2.3.4.15.** A simplicial set is `k`-truncated when its
geometric homotopy groups above degree `k` are trivial. Degree zero is tested
by path components if `k = -1`. At `k = -2` this means weak contractibility,
which is contractibility for Kan complexes. We use that convention for
lower indices as well. -/
@[expose] def IsHomotopyTruncated (k : ℤ) (X : SSet.{u}) : Prop :=
  if k ≤ -2 then simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from X)
  else
    (k < 0 → Subsingleton (ZerothHomotopy (toTop.obj X))) ∧
      ∀ (d : ℕ), k < (d : ℤ) + 1 → ∀ (x : toTop.obj X),
        Subsingleton (π_ (d + 1) (toTop.obj X) x)

/-- At the contractible endpoint, a Kan complex admits an actual simplicial
homotopy inverse to its map to the point. -/
theorem isHomotopyTruncated_neg_two_iff {X : SSet.{u}} [X.KanComplex] :
    IsHomotopyTruncated (-2) X ↔
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
      (stdSimplex.isTerminalObj₀.from X)).trans
        (isIso_toKanHomotopyCategory_map_iff_of_kan (stdSimplex.isTerminalObj₀.from X))

/-- Truncation depends only on the weak homotopy type. -/
theorem isHomotopyTruncated_iff_of_geometricWeakEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : simplicialGeometricWeakEquivalences f) (k : ℤ) :
    IsHomotopyTruncated k X ↔ IsHomotopyTruncated k Y := by
  by_cases hk : k ≤ -2
  · have triangle : stdSimplex.isTerminalObj₀.from X = f ≫ stdSimplex.isTerminalObj₀.from Y :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso (toKanHomotopyCategory.map f) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf
    simp only [IsHomotopyTruncated, ite_eq_left hk,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, triangle,
      Functor.map_comp]
    exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _,
      fun _ ↦ inferInstance⟩
  · let F := (toTop.map f).hom
    have hF : IsWeakHomotopyEquivalence F := hf
    let comp := Equiv.ofBijective (zerothHomotopyMap F) hF.1
    simp only [IsHomotopyTruncated, ite_eq_right hk]
    constructor
    · rintro ⟨h₀, h⟩
      refine ⟨fun hneg ↦ comp.subsingleton_congr.1 (h₀ hneg), ?_⟩
      intro d hd y
      obtain ⟨a, ha⟩ := hF.1.surjective (ZerothHomotopy.mk y)
      revert ha
      induction a with
      | mk x =>
        intro hxy
        have joined : Joined (F x) y := Quotient.exact ((zerothHomotopyMap_mk F x).symm.trans hxy)
        exact ((hF.groupIso x d).toEquiv.trans
          (homotopyGroupEquivOfPath joined.somePath)).subsingleton_congr.1 (h d hd x)
    · rintro ⟨h₀, h⟩
      exact ⟨fun hneg ↦ comp.subsingleton_congr.2 (h₀ hneg),
        fun d hd x ↦ (hF.groupIso x d).toEquiv.subsingleton_congr.2 (h d hd (F x))⟩

/-- **HTT Remark 2.3.4.16.** A simplicial homotopy equivalence between Kan
complexes preserves and reflects truncation. -/
theorem isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) (k : ℤ) :
    IsHomotopyTruncated k X ↔ IsHomotopyTruncated k Y :=
  isHomotopyTruncated_iff_of_geometricWeakEquivalence
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf)) k

end HigherToposTheory
