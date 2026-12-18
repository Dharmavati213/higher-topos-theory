module

public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter2.MinimalBoundaryUniqueness
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Truncation of Kan complexes and their path complexes

Corollary 2.3.4.19 of Higher Topos Theory, April 2017 edition, printed
pp. 113–114. The condition of being an `n`-category is tested up to
categorical equivalence. For `n ≥ -1`, the proof identifies the observation
about paths with the truncation criterion on right mapping spaces.
-/

public section

open CategoryTheory LeanFormalizations.Quasicategories Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- HTT Corollary 2.3.4.19. A Kan complex is `n`-truncated if and only if it
admits a categorical equivalence from an `n`-category. The range includes
the contractible degree `n = -2`. -/
theorem kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory
    {X : SSet.{u}} [X.KanComplex] {n : ℤ} (hn : -2 ≤ n) :
    IsHomotopyTruncated n X ↔
      ∃ (D : SSet.{u}) (f : D ⟶ X), IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f := by
  constructor
  · intro h
    by_cases hn' : -1 ≤ n
    · let p := terminal.from X
      let : InnerFibration p := (quasicategory_iff_innerFibration X).1 inferInstance
      let Y := minimalModel p
      let r := minimalModelRetraction p
      have hr : Y.ι ≫ r = 𝟙 _ := ι_minimalModelRetraction p
      have hmin : IsMinimalQuasicategory Y := by
        unfold IsMinimalQuasicategory
        rw [show terminal.from (Y : SSet.{u}) = Y.ι ≫ p from terminal.hom_ext _ _]
        exact isMinimalInnerFibration_minimalModel p
      have hY : IsNCategory n Y :=
        hmin.isNCategory_of_boundary_extensions hn' (fun m hm a ↦ by
          obtain ⟨g, hg⟩ := h.exists_simplex_extension m hm (a ≫ Y.ι)
          refine ⟨g ≫ r, ?_⟩
          rw [← Category.assoc, hg, Category.assoc, hr, Category.comp_id])
      obtain ⟨H, h₀, h₁, _, _, hInv⟩ := isHomotopicRelOver_minimalModelRetraction p
      refine ⟨Y, Y.ι, hY, .of_categoricalEquivalences _ ?_⟩
      exact categoricalEquivalences_of_retraction Y.ι r hr H h₀ h₁
        (fun x ↦ (hInv x).nonempty_invStruct)
    · have en : n = -2 := by omega
      subst n
      let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      obtain ⟨r, h₁, h₂⟩ := isHomotopyTruncated_neg_two_iff.1 h
      refine ⟨Δ[0], r, isNCategory_stdSimplex_zero _, .of_categoricalEquivalences _ ?_⟩
      exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan r).2
        ⟨stdSimplex.isTerminalObj₀.from X, h₂, h₁⟩
  · rintro ⟨D, f, hD, hf⟩
    let : D.Quasicategory := hD.quasicategory
    have he := hf.categoricalEquivalences
    let : D.KanComplex := (kanComplex_iff_of_categoricalEquivalences he).2 inferInstance
    have hTr := (isHomotopyTruncated_iff_exists_simplex_extension (K := D) n).2
      (fun m hm ↦ (hD.bijective_boundary_ι_comp (m := m) hm).2)
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1 he) n).1 hTr

/-- For `n ≥ -1`, truncation is detected by the strict path complexes of
all ordered pairs of vertices. A path complex is the fiber over those
vertices of the two endpoint evaluations on the internal hom out of `Δ[1]`. -/
theorem kan_isHomotopyTruncated_iff_pathComplexes {X : SSet.{u}} [X.KanComplex]
    {n : ℤ} (hn : -1 ≤ n) :
    IsHomotopyTruncated n X ↔ ∀ x y : X _⦋0⦌,
      IsHomotopyTruncated (n - 1) (cylinderMappingFiber x y) := by
  refine (kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory (by omega : -2 ≤ n)).trans ?_
  refine ((tfae_categoricalEquivalence_isNCategory (C := X) hn).out 2 3).trans ?_
  exact forall_congr' fun x ↦ forall_congr' fun y ↦
    isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (n - 1) x y

end HigherToposTheory
