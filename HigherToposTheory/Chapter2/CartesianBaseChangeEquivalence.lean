module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Base change along a categorical equivalence

[HTT Corollary 2.4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=150),
April 2017 edition, printed p. 132. The projection from the pullback of a Cartesian
fibration along a categorical equivalence is a categorical equivalence.

The mapping-space square is an actual pullback along a Kan fibration. Essential
surjectivity uses a Cartesian lift of a base equivalence chosen by the essential
surjectivity of the base map, as corrected in
[Hub #626](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/626).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMapTo
    {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y')
    (hf : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMapTo f x y hx hy) := by
  subst x' y'
  have eqMap : rightMappingSpaceMapTo f x y rfl rfl =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
      (LeanFormalizations.Quasicategories.rightMappingSpace x y)
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).injective
    apply Subtype.ext
    simpa only [Category.id_comp] using
      (rightMappingSpaceMapTo_homEquiv f x y rfl rfl (𝟙 _)).trans
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv f x y (𝟙 _)).symm
  rwa [eqMap]

/-- HTT Corollary 2.4.4.5. Base change of a Cartesian fibration along a
categorical equivalence induces a categorical equivalence on total spaces. -/
theorem isCategoricalEquivalence_pullback_fst_of_isCartesianFibration
    {C D D' : SSet.{u}} [D.Quasicategory] [D'.Quasicategory]
    {p : C ⟶ D} {q : D' ⟶ D}
    (hp : IsCartesianFibration p) (hq : SimplicialMap.IsCategoricalEquivalence q) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p q) := by
  let : InnerFibration p := hp.1
  let : C.Quasicategory := quasicategory_of_innerFibration p
  let : InnerFibration (pullback.snd p q) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p q) hp).1
  let : (pullback p q).Quasicategory := quasicategory_of_innerFibration (pullback.snd p q)
  let π := pullback.fst p q
  obtain ⟨hEssSurj, hFullyFaithful⟩ :=
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse q).1
      hq.categoricalEquivalences
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences π
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse π).2
  refine ⟨⟨?_⟩, ?_⟩
  · intro x
    obtain ⟨y, ⟨e⟩⟩ := hEssSurj.mem_essImage ((mapHomotopyCategory p).obj x)
    obtain ⟨edge, hEdge⟩ := exists_edge_of_homotopyCategory_hom e.hom
    let β := yonedaEquiv.symm edge.edge
    let atX : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (HomotopyCategory.objEquiv x)
    let atY : (Δ[0] : SSet.{u}) ⟶ D' := SSet.const (HomotopyCategory.objEquiv y)
    have hTarget : atX ≫ p = stdSimplex.δ (0 : Fin 2) ≫ β := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, edge.tgt_eq]
      rfl
    have hSource : atY ≫ q = stdSimplex.δ (1 : Fin 2) ≫ β := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, edge.src_eq]
      rfl
    obtain ⟨γ, hγTarget, hγBase, hγCart⟩ := hp.2 β atX hTarget
    let lifted := Edge.mk' (yonedaEquiv γ)
    have hEdgeIso : IsIso (homMk edge) := by
      rw [hEdge]
      exact e.isIso_hom
    have hBaseIso : IsIso (homMk (lifted.map p)) := by
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      refine ⟨((isIso_homMk_iff_nonempty_invStruct _).1 hEdgeIso).some.ofEq ?_⟩
      dsimp only [lifted]
      rw [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, hγBase,
        Equiv.apply_symm_apply]
    have hLiftIso : IsIso (homMk lifted) :=
      (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p lifted).2
        ⟨by simpa only [lifted, Edge.mk'_edge, Equiv.symm_apply_apply] using hγCart, hBaseIso⟩
    let point : (Δ[0] : SSet.{u}) ⟶ pullback p q :=
      pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ γ) atY (by
        rw [Category.assoc, hγBase, hSource])
    have hPoint : π.app (op ⦋0⦌) (yonedaEquiv point) =
        C.δ 1 (yonedaEquiv γ) := by
      rw [← yonedaEquiv_comp, pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp]
    have hLiftTarget : C.δ 0 (yonedaEquiv γ) = HomotopyCategory.objEquiv x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hγTarget, yonedaEquiv_const]
    refine ⟨HomotopyCategory.mk (yonedaEquiv point), ⟨?_⟩⟩
    change HomotopyCategory.mk (π.app _ (yonedaEquiv point)) ≅ x
    exact eqToIso (congrArg HomotopyCategory.mk hPoint) ≪≫ asIso (homMk lifted) ≪≫
      eqToIso ((congrArg HomotopyCategory.mk hLiftTarget).trans
        (HomotopyCategory.objEquiv.symm_apply_apply x))
  · intro x y
    have pb := isPullback_rightMappingSpaceMap (IsPullback.of_hasPullback p q) x y
    let x' := (pullback.snd p q).app (op ⦋0⦌) x
    let y' := (pullback.snd p q).app (op ⦋0⦌) y
    let bottom := rightMappingSpaceMapTo q x' y'
      (congrArg (fun f : pullback p q ⟶ D ↦ f.app (op ⦋0⦌) x) (pullback.condition (f := p) (g := q)).symm)
      (congrArg (fun f : pullback p q ⟶ D ↦ f.app (op ⦋0⦌) y) (pullback.condition (f := p) (g := q)).symm)
    let right := LeanFormalizations.Quasicategories.rightMappingSpaceMap p
      (π.app (op ⦋0⦌) x) (π.app (op ⦋0⦌) y)
    let left := LeanFormalizations.Quasicategories.rightMappingSpaceMap π x y
    have : Fibration right :=
      LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap p _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace
        (π.app (op ⦋0⦌) x) (π.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((π ≫ p).app (op ⦋0⦌) x) ((π ≫ p).app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hBottom : HasSimplicialHomotopyInverse bottom :=
      hasSimplicialHomotopyInverse_rightMappingSpaceMapTo q x' y' _ _ (hFullyFaithful x' y')
    have hPullback := hasSimplicialHomotopyInverse_pullback_snd_of_fibration bottom right hBottom
    have : (pullback bottom right).KanComplex := by
      let : Fibration (pullback.fst bottom right) := kanFibration_pullback_fst bottom right
      exact isFibrant_of_fibration (pullback.fst bottom right)
    let iso := pb.flip.isoPullback
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan left).1
    have hw : iso.hom ≫ pullback.snd bottom right = left := pb.flip.isoPullback_hom_snd
    rw [← hw, Functor.map_comp]
    have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hPullback
    infer_instance

end HigherToposTheory
