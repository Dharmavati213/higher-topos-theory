import HigherToposTheory.Chapter2.CartesianMappingFibers

/-!
Narrow-import regressions for HTT Lemma 2.1.3.4 and Proposition 2.4.4.3.
Run with `lake env lean -DwarningAsError=true tests/CartesianMappingFibersImports.lean`
after building the Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace CartesianMappingFibersImportTests

noncomputable section

/-! Statements. -/

-- Lemma 2.1.3.4: contractible strict vertex fibers of a left fibration.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T,
      HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers p hp h

-- The right-fibration dual.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsRightFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T,
      HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isRightFibration_of_contractibleFibers p hp h

-- For a left fibration the lemma is an equivalence.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p) :
    trivialKanFibrations p ↔ ∀ t : (Δ[0] : SSet.{u}) ⟶ T,
      HasSimplicialHomotopyInverse (terminal.from (pullback p t)) :=
  ⟨fun h ↦ hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations h,
    trivialKanFibrations_of_isLeftFibration_of_contractibleFibers p hp⟩

-- Proposition 2.4.4.3 for an inner fibration into a quasicategory.
example {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPCartesianEdge p f ↔ ∀ x : (Δ[0] : SSet.{u}) ⟶ C,
      HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f x) :=
  isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison p f

/-! Orientation of the fibers. -/

-- `φ_X` has source the strict fiber `C_{/f} ×_C {X}` of the overcategory projection.
example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    cartesianEdgeFiberComparison p f x =
      vertexFiberMap (simplicialOvercategoryProjection f)
        (pullback.fst _ _ ≫ simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ f))
        (simplicialOvercategoryRelativeComparison (stdSimplex.δ (0 : Fin 2)) f p)
        (simplicialOvercategoryRelativeComparison_projection _ f p) x :=
  rfl

-- The overcategory projection keeps the free left factor `Δ[0]` of `Δ[0] ⋆ Δ[1]`.
example {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) {Y : SSet.{u}}
    (z : Y ⟶ simplicialOvercategory f) :
    z ≫ simplicialOvercategoryProjection f =
      HigherToposTheory.simplicialJoinInl Y Δ[1] ≫ (simplicialOvercategoryHomEquiv f Y z).val :=
  simplicialOvercategoryProjection_homEquiv f z

-- The target projects to `C` through the factor `C_{/Z}`, where `Z = δ 0 ≫ f`.
example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    relativeSimplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2)) f p =
      pullback.fst _ _ ≫ simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ f) :=
  rfl

-- The reduced φ_X condition is HTT Definition 2.2.3.2's pointwise equivalence for `φ` over `C`.
example {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (∀ x : (Δ[0] : SSet.{u}) ⟶ C,
      HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f x)) ↔
    RightFibrationPointwiseEquivalence
      (Over.homMk (U := Over.mk (simplicialOvercategoryProjection f))
        (V := Over.mk (relativeSimplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2)) f p))
        (simplicialOvercategoryRelativeComparison (stdSimplex.δ (0 : Fin 2)) f p)
        (simplicialOvercategoryRelativeComparison_projection _ f p)) := by
  simp only [RightFibrationPointwiseEquivalence, Over.homMk_left, Over.mk_hom]
  rfl

end

end CartesianMappingFibersImportTests
