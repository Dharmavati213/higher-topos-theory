module

public import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Right mapping-space squares for Cartesian edges

[HTT Proposition 2.4.1.10(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=137)
(April 9, 2017, printed pp. 119–120) compares a square of strict edge fibers
with a square of mapping spaces. This module replaces the edge fibers with
the right mapping spaces at the source endpoint. Compatible sections make
the two target-endpoint maps commute with the map of quasicategories.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

/-- Sections of source-endpoint restriction that commute with the map of edge fibers. -/
structure CompatibleEdgeConeSections (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) where
  upper : simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f) x ⟶
    simplicialOvercategoryFiber f x
  lower : simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f ≫ p) (x ≫ p) ⟶
    simplicialOvercategoryFiber (f ≫ p) (x ≫ p)
  upper_section : upper ≫ restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) f x = 𝟙 _
  lower_section : lower ≫ restrictionFiberSquareBottom (stdSimplex.δ (1 : Fin 2)) p f x = 𝟙 _
  naturality : upper ≫ cartesianEdgeFiberSquareLeft p f x =
    restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x ≫ lower

private theorem sourceRestriction_trivial [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) f x) :=
  trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _
    leftAnodyneExtensions_initialEndpoint f x

/-- Every section in the target lifts to a compatible pair for an inner fibration. -/
theorem exists_compatibleEdgeConeSections_of_lower (p : C ⟶ D) [SSet.InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (lower : simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f ≫ p) (x ≫ p) ⟶
      simplicialOvercategoryFiber (f ≫ p) (x ≫ p))
    (hLower : lower ≫ restrictionFiberSquareBottom (stdSimplex.δ (1 : Fin 2)) p f x = 𝟙 _) :
    ∃ s : CompatibleEdgeConeSections p f x, s.lower = lower := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let right := restrictionFiberSquareRight k p f x
  let bottom := restrictionFiberSquareBottom k p f x
  let gap := pullback.lift (f := right) (g := bottom) (restrictionFiberSquareTop k f x)
    (restrictionFiberSquareLeft p f x) (restrictionFiberSquare_commSq k p f x).w
  have hGap : trivialKanFibrations gap :=
    trivialKanFibrations_restrictionFiberSquare_gap
      (trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
        k isLeftAnodyne_stdSimplex_δ_one f p) x
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations hGap
  let probe : simplicialOvercategoryFiber (k ≫ f) x ⟶ pullback right bottom :=
    pullback.lift (𝟙 _) (right ≫ lower) (by
      rw [Category.id_comp, Category.assoc, hLower, Category.comp_id])
  let upper := probe ≫ t
  have hUpper : upper ≫ gap = probe := by
    rw [Category.assoc, ht, Category.comp_id]
  have hUpperFst := congrArg (· ≫ pullback.fst right bottom) hUpper
  have hUpperSnd := congrArg (· ≫ pullback.snd right bottom) hUpper
  refine ⟨⟨upper, lower, ?_, hLower, ?_⟩, rfl⟩
  · simpa only [gap, probe, Category.assoc, pullback.lift_fst] using hUpperFst
  · simpa only [gap, probe, Category.assoc, pullback.lift_snd] using hUpperSnd

/-- Compatible source-endpoint sections exist over each specified edge and test vertex. -/
theorem nonempty_compatibleEdgeConeSections [D.Quasicategory] (p : C ⟶ D)
    [SSet.InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    Nonempty (CompatibleEdgeConeSections p f x) := by
  obtain ⟨lower, hl⟩ := exists_section_of_trivialKanFibrations
    (sourceRestriction_trivial (f ≫ p) (x ≫ p))
  obtain ⟨s, _⟩ := exists_compatibleEdgeConeSections_of_lower p f x lower hl
  exact ⟨s⟩

namespace CompatibleEdgeConeSections

variable {p : C ⟶ D} {f : (Δ[1] : SSet.{u}) ⟶ C} {x : (Δ[0] : SSet.{u}) ⟶ C}

/-- Extend over the edge upstairs and then restrict to the target endpoint. -/
abbrev upperPostcomp (s : CompatibleEdgeConeSections p f x) :
    simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f) x ⟶
      simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f) x :=
  s.upper ≫ cartesianEdgeFiberSquareTop f x

/-- Extend over the edge downstairs and then restrict to the target endpoint. -/
abbrev lowerPostcomp (s : CompatibleEdgeConeSections p f x) :
    simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f ≫ p) (x ≫ p) ⟶
      simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p) :=
  s.lower ≫ cartesianEdgeFiberSquareBottom p f x

/-- The right mapping-space square formed from compatible sections commutes. -/
theorem postcomp_commSq (s : CompatibleEdgeConeSections p f x) :
    CommSq s.upperPostcomp (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x)
      (cartesianEdgeFiberSquareRight p f x) s.lowerPostcomp := by
  refine ⟨?_⟩
  change (s.upper ≫ cartesianEdgeFiberSquareTop f x) ≫ cartesianEdgeFiberSquareRight p f x =
    restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x ≫
      s.lower ≫ cartesianEdgeFiberSquareBottom p f x
  calc
    _ = s.upper ≫ (cartesianEdgeFiberSquareTop f x ≫ cartesianEdgeFiberSquareRight p f x) :=
      Category.assoc _ _ _
    _ = s.upper ≫ (cartesianEdgeFiberSquareLeft p f x ≫ cartesianEdgeFiberSquareBottom p f x) :=
      congrArg (s.upper ≫ ·) (cartesianEdgeFiberSquare_commSq p f x).w
    _ = (s.upper ≫ cartesianEdgeFiberSquareLeft p f x) ≫ cartesianEdgeFiberSquareBottom p f x :=
      (Category.assoc _ _ _).symm
    _ = (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x ≫ s.lower) ≫
        cartesianEdgeFiberSquareBottom p f x := congrArg (· ≫ cartesianEdgeFiberSquareBottom p f x)
      s.naturality
    _ = _ := Category.assoc _ _ _

private theorem hasSimplicialHomotopyInverse_of_trivialKanSection {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] {r : A ⟶ B} {s : B ⟶ A}
    (hr : trivialKanFibrations r) (hs : s ≫ r = 𝟙 _) :
    HasSimplicialHomotopyInverse s := by
  have hr' : (monomorphisms SSet.{u}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact hr
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan r).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms r hr')
  have : IsIso (toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map r) := by
    rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan s).1
    (IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map r))

/-- Replacing the edge fibers by the source right mapping spaces preserves and reflects
the homotopy-Cartesian condition for every compatible pair of sections. -/
theorem isHomotopyCartesian_iff_edgeFiberSquare [D.Quasicategory] [SSet.InnerFibration p]
    (s : CompatibleEdgeConeSections p f x) :
    IsHomotopyCartesian s.upperPostcomp (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x)
      (cartesianEdgeFiberSquareRight p f x) s.lowerPostcomp ↔
    IsHomotopyCartesian (cartesianEdgeFiberSquareTop f x) (cartesianEdgeFiberSquareLeft p f x)
      (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x) := by
  let : C.Quasicategory := SSet.quasicategory_of_innerFibration p
  have := kanComplex_simplicialOvercategoryFiber f x
  have := kanComplex_simplicialOvercategoryFiber (f ≫ p) (x ≫ p)
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f) x
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f ≫ p) (x ≫ p)
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f) x
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p)
  have := fibration_cartesianEdgeFiberSquareRight p f x
  have hUpper := hasSimplicialHomotopyInverse_of_trivialKanSection
    (sourceRestriction_trivial f x) s.upper_section
  have hLower := hasSimplicialHomotopyInverse_of_trivialKanSection
    (sourceRestriction_trivial (f ≫ p) (x ≫ p)) s.lower_section
  let fst := cartesianEdgeFiberSquareTop f x
  let snd := cartesianEdgeFiberSquareLeft p f x
  let right := cartesianEdgeFiberSquareRight p f x
  let bottom := cartesianEdgeFiberSquareBottom p f x
  let gap := pullback.lift (f := right) (g := bottom) fst snd (cartesianEdgeFiberSquare_commSq p f x).w
  have hTest := isHomotopyCartesian_iff_of_kanCospan s.postcomp_commSq
    (f' := right) (g' := bottom) (𝟙 _) s.lower (𝟙 _)
    ((Category.id_comp right).trans (Category.comp_id right).symm) (by simp [lowerPostcomp, bottom])
    (hasSimplicialHomotopyInverse_of_isIso _) hLower (hasSimplicialHomotopyInverse_of_isIso _)
  rw [isHomotopyCartesian_iff_of_fibration (cartesianEdgeFiberSquare_commSq p f x)]
  have hGap : pullback.lift (f := right) (g := bottom) (s.upperPostcomp ≫ 𝟙 _)
      (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x ≫ s.lower)
      (by simp only [Category.comp_id]; exact s.postcomp_commSq.w) =
      s.upper ≫ gap := by
    apply pullback.hom_ext
    · simp [gap, upperPostcomp, fst]
    · simp [gap, snd, s.naturality]
  rw [hGap] at hTest
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan s.upper).2 hUpper
  have := kanFibration_pullback_snd right bottom
  have : (pullback right bottom).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd right bottom)
  refine hTest.trans ?_
  change HasSimplicialHomotopyInverse (s.upper ≫ gap) ↔ HasSimplicialHomotopyInverse gap
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan, CategoryTheory.Functor.map_comp, isIso_comp_left_iff]

end CompatibleEdgeConeSections

/-- The right mapping-space squares, for any compatible sections, detect Cartesian edges. -/
theorem isPCartesianEdge_iff_isHomotopyCartesian_rightMappingSquare [D.Quasicategory]
    (p : C ⟶ D) [SSet.InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPCartesianEdge p f ↔
      ∀ (x : (Δ[0] : SSet.{u}) ⟶ C) (s : CompatibleEdgeConeSections p f x),
        IsHomotopyCartesian s.upperPostcomp
          (restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) p f x)
          (cartesianEdgeFiberSquareRight p f x) s.lowerPostcomp := by
  rw [isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare]
  constructor
  · intro h x s
    exact s.isHomotopyCartesian_iff_edgeFiberSquare.2 (h x)
  · intro h x
    obtain ⟨s⟩ := nonempty_compatibleEdgeConeSections p f x
    exact s.isHomotopyCartesian_iff_edgeFiberSquare.1 (h x s)

end

end HigherToposTheory
