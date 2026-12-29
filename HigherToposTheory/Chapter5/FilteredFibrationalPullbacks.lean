module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Filtered colimits of homotopy pullback squares of Kan complexes

In the model calculation in [HTT Proposition 5.3.3.3,
pp. 394–395](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412), a filtered
colimit of homotopy pullback squares is homotopy Cartesian. This module proves
the case in which the right leg of each stage square is a Kan fibration.
The comparison uses the actual strict pullback of the two colimit maps.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- A filtered colimit preserves the pullback square on its four actual colimit maps. -/
theorem isPullback_colimMap_of_filtered {P A B S : J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (pb : IsPullback a b f g) :
    IsPullback (colimMap a) (colimMap b) (colimMap f) (colimMap g) := by
  let C : (J ⥤ SSet.{u}) ⥤ SSet.{u} := colim
  let : PreservesLimitsOfShape WalkingCospan C := by
    refine preservesLimitsOfShape_of_evaluation C WalkingCospan (fun n ↦ ?_)
    let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    exact preservesLimitsOfShape_of_natIso (preservesColimitNatIso (J := J) E).symm
  exact pb.map C

private theorem hasSimplicialHomotopyInverse_compIso_iff
    {P X Y : SSet.{u}} [P.KanComplex] [X.KanComplex] [Y.KanComplex]
    (f : P ⟶ X) (e : X ≅ Y) :
    HasSimplicialHomotopyInverse (f ≫ e.hom) ↔ HasSimplicialHomotopyInverse f := by
  let P' : KanHomotopyCategory.{u} := ⟨P, inferInstance⟩
  let X' : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let Y' : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  have : IsIso (classOf (X := X') (Y := Y') e.hom) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_isIso e.hom)
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P') (Y := Y'),
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P') (Y := X'),
    classOf_comp (Y := X')]
  exact isIso_comp_right_iff _ _

/-- A filtered colimit of homotopy Cartesian squares of Kan complexes is
homotopy Cartesian when the right leg of every stage is a Kan fibration. -/
theorem isHomotopyCartesian_colimMap_of_filtered_of_fibration
    {P A B S : J ⥤ SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (sq : CommSq a b f g)
    (hP : ∀ j, (P.obj j).KanComplex) (hA : ∀ j, (A.obj j).KanComplex)
    (hB : ∀ j, (B.obj j).KanComplex) (hS : ∀ j, (S.obj j).KanComplex)
    (hf : ∀ j, Fibration (f.app j))
    (hSq : ∀ j, IsHomotopyCartesian (a.app j) (b.app j) (f.app j) (g.app j)) :
    IsHomotopyCartesian (colimMap a) (colimMap b) (colimMap f) (colimMap g) := by
  let Q := pullback f g
  let left : Q ⟶ A := pullback.fst f g
  let right : Q ⟶ B := pullback.snd f g
  let gap : P ⟶ Q := pullback.lift a b sq.w
  have hLeft : gap ≫ left = a := pullback.lift_fst _ _ _
  have hRight : gap ≫ right = b := pullback.lift_snd _ _ _
  have stage (j : J) : IsPullback (left.app j) (right.app j) (f.app j) (g.app j) :=
    (IsPullback.of_hasPullback f g).map ((evaluation J SSet.{u}).obj j)
  have hQ (j : J) : (Q.obj j).KanComplex := by
    let := hB j
    let : Fibration (right.app j) := (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (stage j)
        ((SSet.modelCategoryQuillen.fibration_iff _).1 (hf j)))
    exact isFibrant_of_fibration (right.app j)
  have hGapStage (j : J) : HasSimplicialHomotopyInverse (gap.app j) := by
    let := hP j
    let := hA j
    let := hB j
    let := hS j
    let := hf j
    let := hQ j
    let : Fibration (pullback.snd (f.app j) (g.app j)) := kanFibration_pullback_snd _ _
    let : (pullback (f.app j) (g.app j)).KanComplex :=
      isFibrant_of_fibration (pullback.snd (f.app j) (g.app j))
    let e := (stage j).isoPullback
    let sqj : CommSq (a.app j) (b.app j) (f.app j) (g.app j) :=
      sq.map ((evaluation J SSet.{u}).obj j)
    have comparison : gap.app j ≫ e.hom = pullback.lift (a.app j) (b.app j) sqj.w := by
      apply pullback.hom_ext
      · rw [Category.assoc, IsPullback.isoPullback_hom_fst]
        exact (congr_app hLeft j).trans (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, IsPullback.isoPullback_hom_snd]
        exact (congr_app hRight j).trans (pullback.lift_snd _ _ _).symm
    apply (hasSimplicialHomotopyInverse_compIso_iff (gap.app j) e).1
    rw [comparison]
    exact (isHomotopyCartesian_iff_of_fibration sqj).1 (hSq j)
  have hGap := hasSimplicialHomotopyInverse_colimMap_of_filtered gap hP hQ hGapStage
  let colimSq : CommSq (colimMap a) (colimMap b) (colimMap f) (colimMap g) :=
    sq.map (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u})
  let pullbackIso := (isPullback_colimMap_of_filtered (IsPullback.of_hasPullback f g)).isoPullback
  have comparison : colimMap gap ≫ pullbackIso.hom =
      pullback.lift (colimMap a) (colimMap b) colimSq.w := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst]
      calc
        colim.map gap ≫ colim.map left = colim.map a := by rw [← Functor.map_comp, hLeft]
        _ = _ := (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd]
      calc
        colim.map gap ≫ colim.map right = colim.map b := by rw [← Functor.map_comp, hRight]
        _ = _ := (pullback.lift_snd _ _ _).symm
  let := kanComplex_colimit_of_filtered P hP
  let := kanComplex_colimit_of_filtered A hA
  let := kanComplex_colimit_of_filtered B hB
  let := kanComplex_colimit_of_filtered S hS
  let := kanComplex_colimit_of_filtered Q hQ
  let := SSet.fibration_colimMap_of_filtered f hf
  let : Fibration (pullback.snd (colimMap f) (colimMap g)) := kanFibration_pullback_snd _ _
  let : (pullback (colimMap f) (colimMap g)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (colimMap f) (colimMap g))
  apply (isHomotopyCartesian_iff_of_fibration colimSq).2
  rw [← comparison]
  exact (hasSimplicialHomotopyInverse_compIso_iff (colimMap gap) pullbackIso).2 hGap

end HigherToposTheory
