module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter2.RightMappingStraighteningWeakEquivalences
public import HigherToposTheory.Chapter2.StrongFinality
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.StraighteningFactor
import HigherToposTheory.Chapter1.RealizedLiftingTests
import LeanFormalizations.Quasicategories.CoherentInnerAnodyneHoms
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# H-finality as weak contractibility, and strong finality given Proposition 2.2.4.1

[HTT Definition 1.2.12.1, printed pp. 44–45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62)
calls an object final if every mapping space of hC into it is a final object of H,
that is, weakly contractible. The geometric weak equivalences are exactly the maps
inverted by Kan replacement into the simplicial homotopy category of Kan complexes,
and that functor is a localization at them. So an object of H is final exactly when
its map to the point is a geometric weak equivalence. This gives the printed
reformulation of Definition 1.2.12.1 for simplicial categories and simplicial sets.

The proof of [HTT Proposition 2.2.4.1, printed p. 88](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106)
factors the comparison `f = f″ ∘ f′` through the straightening of `S_{/y} → S` at `x`.
The second factor `f″` is a geometric weak equivalence, so `f` is one exactly when
the first factor `f′` is. That first factor is Proposition 2.2.3.15 for the right
fibration `S_{/y} → S`. The Book proves Proposition 2.2.4.1 by another route
(`HigherToposTheory.Chapter4.NecklaceNormalForm`), and
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences` deduces `f′` from it.

[HTT Corollary 1.2.12.5, p. 45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63)
compares finality with strong finality. For a quasicategory and a vertex `y` at which
the map of Proposition 2.2.4.1 is a geometric weak equivalence for every source `x`,
we prove both directions. The argument follows the source: Proposition 2.2.2.7 and
the hypothesis identify each realized Hom with the Kan right mapping space up to weak
equivalence, a weakly contractible Kan complex has a trivial Kan fibration to the
point, and Proposition 1.2.12.4 concludes.

For an arbitrary simplicial set we prove the first assertion of Corollary 1.2.12.5,
that strongly final vertices are final, assuming the map of Proposition 2.2.4.1 is a
geometric weak equivalence for every quasicategory. A strongly final vertex has a right
anodyne inclusion. Its image in the inner anodyne quasicategory replacement is then right
anodyne, so strongly final there, and inner anodyne maps induce anodyne maps of coherent
Homs. `HigherToposTheory.Chapter4.RightMappingComparisonConsequences` discharges the
hypothesis on Proposition 2.2.4.1 and states both assertions without it.
-/

public section

open CategoryTheory Limits MorphismProperty SSet Opposite HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

/-- An object of the simplicial presentation of H is final exactly when its map to the
point is a geometric weak equivalence, that is, when it is weakly contractible. -/
theorem nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff (A : SSet.{u}) :
    Nonempty (IsTerminal (toSimplicialGeometricHomotopyCategory.obj A)) ↔
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from A) := by
  rw [nonempty_isTerminal_localized_iff toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences toKanHomotopyCategory A,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have hT := isTerminalLocalizedObj toKanHomotopyCategory.{u}
    simplicialGeometricWeakEquivalences stdSimplex.isTerminalObj₀
  exact ⟨fun ⟨t⟩ ↦ isIso_of_isTerminal t hT _,
    fun _ ↦ ⟨hT.ofIso (asIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A))).symm⟩⟩

/-- **HTT Definition 1.2.12.1**, printed reformulation for a simplicial category. An
object is final exactly when every hom object into it is weakly contractible. -/
theorem isHFinal_iff_weakEquivalence {C : Type v} [EnrichedCategory SSet.{u} C] (x : C) :
    IsHFinal x ↔ ∀ d : C,
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (d ⟶[SSet.{u}] x)) := by
  rw [isHFinal_iff toSimplicialGeometricHomotopyCategory]
  exact forall_congr' fun d ↦ nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff _

/-- **HTT Definition 1.2.12.1**, printed reformulation for a simplicial set. A vertex
`y` is final exactly when the actual coherent Hom from every vertex `x` to `y` is
weakly contractible. -/
theorem SimplicialMap.isHFinal_iff_weakEquivalence {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ x : X _⦋0⦌, simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        (realizedHom coherentRealization coherentRealizationObjectsIso x y)) := by
  rw [SimplicialMap.isHFinal_iff toSimplicialGeometricHomotopyCategory]
  exact forall_congr' fun x ↦ nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff _

/-- A Kan complex is weakly contractible exactly when its map to the terminal object
is a trivial Kan fibration. -/
theorem simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations (K : SSet.{u})
    [K.KanComplex] :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from K) ↔
      trivialKanFibrations (terminal.from K) := by
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have he : terminal.from K = stdSimplex.isTerminalObj₀.from K ≫ e.hom := terminal.hom_ext _ _
  have hW : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from K) ↔
      simplicialGeometricWeakEquivalences (terminal.from K) := by
    rw [he, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp,
      isIso_comp_right_iff]
  rw [hW, trivialKanFibrations, ← SSet.rlp_monomorphisms]
  refine ⟨fun hw ↦ ?_, fun hp ↦ ?_⟩
  · have : (⊤_ SSet.{u}).KanComplex := by
      change Fibration (terminal.from _)
      rw [Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
      infer_instance
    exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences (terminal.from K) hw
  · exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hp)

section Comparison

variable {S : SSet.{u}}

/-- If the map of HTT Proposition 2.2.4.1 from `x` to `y` is a geometric weak equivalence,
then the coherent Hom from `x` to `y` is weakly contractible exactly when the Book right
mapping space is. The projection of Proposition 2.2.2.7 is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff {x y : S _⦋0⦌}
    (h : simplicialGeometricWeakEquivalences (rightMappingComparison x y)) :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from
        (realizedHom coherentRealization coherentRealizationObjectsIso x y)) ↔
      simplicialGeometricWeakEquivalences
        (stdSimplex.isTerminalObj₀.from (rightMappingSpace x y)) := by
  have hp := coherentRightMappingProjection_geometricWeakEquivalence (rightMappingSpace x y)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h hp ⊢
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← isIso_comp_left_iff (toKanHomotopyCategory.map (rightMappingComparison x y)),
    ← isIso_comp_left_iff (toKanHomotopyCategory.map
      (coherentRightMappingProjection.app (rightMappingSpace x y))) (toKanHomotopyCategory.map _),
    ← Functor.map_comp, ← Functor.map_comp]
  exact iff_of_eq (congrArg (fun f ↦ IsIso (toKanHomotopyCategory.map f))
    (stdSimplex.isTerminalObj₀.hom_ext _ _))

variable [S.Quasicategory]

/-- **Reduction of HTT Proposition 2.2.4.1 to its first factor.** The map `f` of the
proposition is a geometric weak equivalence exactly when the first factor `f′`, from
the Q-realization of the strict fiber of `S_{/y} → S` at `x` to the straightening value
at `x`, is one. The second factor `f″` is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_rightMappingComparison_iff (x y : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison x y) ↔
      simplicialGeometricWeakEquivalences (Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso (Straightening.sliceProjection y) x) := by
  have hfac : toKanHomotopyCategory.map (rightMappingComparison x y) =
      toKanHomotopyCategory.map (rightMappingRealization.map (rightMappingSpaceIso x y).hom) ≫
        toKanHomotopyCategory.map (Straightening.fiberToStraightening coherentRealization
          coherentRealizationObjectsIso (Straightening.sliceProjection y) x) ≫
        toKanHomotopyCategory.map
          (Straightening.fromStraightening coherentRealization coherentRealizationObjectsIso x y) := by
    refine (congrArg toKanHomotopyCategory.map ((rightMappingComparison_eq_shared x y).trans
      (congrArg (rightMappingRealization.map (rightMappingSpaceIso x y).hom ≫ ·)
        (rightMappingComparison_factor coherentRealization coherentRealizationObjectsIso
          x y).symm))).trans ?_
    exact (toKanHomotopyCategory.map_comp _ _).trans
      (congrArg (_ ≫ ·) (toKanHomotopyCategory.map_comp _ _))
  have := isIso_map_fromStraightening x y toKanHomotopyCategory
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, hfac,
    isIso_comp_left_iff, isIso_comp_right_iff]
  exact Iff.rfl

/-- **Partial evidence for HTT Corollary 1.2.12.5.** For a quasicategory `S` and a vertex
`y` at which the map of Proposition 2.2.4.1 is a geometric weak equivalence from every
vertex, `y` is final in the sense of Definition 1.2.12.1 exactly when it is strongly
final in the sense of Definition 1.2.12.3. -/
theorem SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison (y : S _⦋0⦌)
    (h : ∀ x : S _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison x y)) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y := by
  rw [SimplicialMap.isHFinal_iff_weakEquivalence,
    isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  refine forall_congr' fun x ↦ ?_
  have := rightMappingSpace_kanComplex x y
  rw [simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff (h x),
    simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations]

/-- The same comparison with the hypothesis placed on the first factor `f′` of
Proposition 2.2.4.1, that is, Proposition 2.2.3.15 for `S_{/y} → S` at each vertex. -/
theorem SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening (y : S _⦋0⦌)
    (h : ∀ x : S _⦋0⦌, simplicialGeometricWeakEquivalences
      (Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso
        (Straightening.sliceProjection y) x)) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  isHFinal_iff_isFinal_of_rightMappingComparison y fun x ↦
    (simplicialGeometricWeakEquivalences_rightMappingComparison_iff x y).2 (h x)

end Comparison

section Replacement

/-- In a quasicategory, a vertex whose inclusion is right anodyne is strongly final.
The identity of `y` is final in `S_{/y}`, so its inclusion is right anodyne, and the
right fibration `S_{/y} → S` is then right cofinal. A right cofinal right fibration
lifts against every monomorphism. -/
theorem isFinal_of_rightAnodyneExtensions_point {S : SSet.{u}} [S.Quasicategory] {y : S _⦋0⦌}
    (h : rightAnodyneExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)) : IsFinal S y := by
  rw [isFinal_iff_rlp_leftJoinExtensionsProjection]
  have he := (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
  have hfac : (SSet.const (pointOvercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S) = SSet.const y := by
    rw [SSet.const_comp, leftJoinExtensionsProjection_app_identity]
  refine IsRightCofinal.rlp_of_rightFibrations ?_ (rightFibrations_leftJoinExtensionsProjection _)
  rw [← isRightCofinal_comp_iff_of_rightAnodyne he, hfac]
  exact isRightCofinal_of_rightAnodyne h

/-- **Conditional form of the first assertion of HTT Corollary 1.2.12.5.** Assume the map
of Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. Then every
strongly final vertex of an arbitrary simplicial set `C` is final. The vertex inclusion is
right anodyne, so its image in the inner anodyne quasicategory replacement is right anodyne
and hence strongly final there. The previous comparison makes it final there, and the
replacement induces anodyne maps of coherent Homs. -/
theorem SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison {C : SSet.{u}}
    {y : C _⦋0⦌} (hy : IsFinal C y)
    (h : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    SimplicialMap.IsHFinal y := by
  let j := quasicategoryReplacementUnit.app C
  have hj : innerAnodyneExtensions j := innerAnodyneExtensions_quasicategoryReplacementUnit C
  have hy' : IsFinal (quasicategoryReplacement.obj C) (j.app (op ⦋0⦌) y) := by
    refine isFinal_of_rightAnodyneExtensions_point ?_
    rw [← SSet.const_comp]
    exact rightFibrations.llp.comp_mem _ _ hy.rightAnodyneExtensions_point
      (antitone_llp rightFibrations_le_innerFibrations _ hj)
  have hS := (SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison (j.app (op ⦋0⦌) y)
    fun x ↦ h _ x _).2 hy'
  rw [SimplicialMap.isHFinal_iff_weakEquivalence] at hS ⊢
  intro x
  have hjxy : simplicialGeometricWeakEquivalences (realizedHomMap coherentRealization
      coherentRealizationObjectsIso j (x := x) (y := y) rfl rfl) := by
    apply simplicialGeometricWeakEquivalences_of_anodyneExtensions
    unfold realizedHomMap homMap
    exact anodyneExtensions.comp_mem _ _
      (CoherentWeight.anodyneExtensions_realizedInnerAnodyneHom coherentRealizationStdSimplexIso
        coherentRealizationObjectsIso hj _ _) (anodyneExtensions.of_isIso _)
  have hx := hS (j.app (op ⦋0⦌) x)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hjxy hx ⊢
  have e : stdSimplex.isTerminalObj₀.from
      (realizedHom coherentRealization coherentRealizationObjectsIso x y) =
        realizedHomMap coherentRealization coherentRealizationObjectsIso j (x := x) (y := y)
          rfl rfl ≫ stdSimplex.isTerminalObj₀.from _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e, Functor.map_comp]
  infer_instance

/-- The previous result with the hypothesis placed on the first factor `f′` of
Proposition 2.2.4.1 for every quasicategory. -/
theorem SimplicialMap.isHFinal_of_isFinal_of_fiberToStraightening {C : SSet.{u}}
    {y : C _⦋0⦌} (hy : IsFinal C y)
    (h : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso (Straightening.sliceProjection b) a)) :
    SimplicialMap.IsHFinal y :=
  isHFinal_of_isFinal_of_rightMappingComparison hy fun S _ a b ↦
    (simplicialGeometricWeakEquivalences_rightMappingComparison_iff a b).2 (h S a b)

end Replacement

end HigherToposTheory
