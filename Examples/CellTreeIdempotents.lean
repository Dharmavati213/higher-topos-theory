module

import HigherToposTheory.Chapter1.CellTreeIdempotents
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
The two stages contain three and four elements. The idempotent identifies
the point 1 with 0 and leaves the two other points of the last vertex
distinct. Follow these points through the actual chosen exhaustion, its
stage retractions and its terminal cocone.
-/

open CategoryTheory Limits HigherToposTheory CellTree IdempotentStage

namespace CellTreeIdempotentsExample

private noncomputable abbrev κ : Cardinal.{0} := Cardinal.aleph 1

local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private def emptyInitial : IsInitial (Empty : Type) :=
  IsInitial.ofUniqueHom (fun _ ↦ ↾Empty.elim) (fun _ _ ↦ by ext x; exact x.elim)

private abbrev pts (a : Fin 2) := Fin (a.val + 3)

private def F : Fin 2 ⥤ Under (Empty : Type) where
  obj a := Under.mk (emptyInitial.to (pts a))
  map {a b} f := Under.homMk (↾Fin.castLE (Nat.add_le_add_right (leOfHom f : a.val ≤ b.val) 3))
    (emptyInitial.hom_ext _ _)
  map_id _ := Under.UnderMorphism.ext (by ext x; rfl)
  map_comp _ _ := Under.UnderMorphism.ext (by ext x; rfl)

private noncomputable abbrev tree : CellTree (⊤ : MorphismProperty (Type 0)) (Empty : Type) (Fin 2) where
  diagram := F
  cellSource a := (colimit (restrict F (Set.Iio a))).right
  cellTarget a := (F.obj a).right
  cell a := (latchingMap F a).right
  cell_mem _ := trivial
  attach _ := 𝟙 _
  cellMap _ := 𝟙 _
  isPushout _ := IsPushout.of_vert_isIso ⟨by simp⟩

private theorem smallFinite (V : Type) [Finite V] : HasCardinalLT V κ :=
  hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le

private theorem good : tree.IsKappaGood κ where
  cellSource a := by
    let D := restrict F (Set.Iio a)
    let e := Under.equivalenceOfIsInitial emptyInitial
    let : e.functor.IsEquivalence := e.isEquivalence_functor
    let (b : Set.Iio a) : IsCardinalPresentable ((D ⋙ e.functor).obj b) κ :=
      (smallFinite (pts b.val)).isCardinalPresentable
    exact isCardinalPresentable_of_isColimit _ (isColimitOfPreserves e.functor (colimit.isColimit D))
      κ ((hasCardinalLT_arrow_iff_of_isThin _ κ Cardinal.aleph0_lt_aleph_one.le).2 (smallFinite _))
  cellTarget a := (smallFinite (pts a)).isCardinalPresentable
  predecessors _ := smallFinite _

private abbrev last : (Set.univ : Set (Fin 2)) := ⟨1, Set.mem_univ _⟩

private def lastTerminal : IsTerminal last :=
  IsTerminal.ofUniqueHom (fun a ↦ homOfLE (show a ≤ last from Fin.le_last a.val))
    (fun _ _ ↦ Subsingleton.elim _ _)

private abbrev endCocone : Cocone (restrict F Set.univ) :=
  coconeOfDiagramTerminal lastTerminal _

private def endColimit : IsColimit endCocone :=
  colimitOfDiagramTerminal lastTerminal _

private noncomputable def originalTerminal :
    colimit (restrict F Set.univ) ≅ F.obj 1 :=
  (colimit.isColimit _).coconePointUniqueUpToIso endColimit

private def image : Under (Empty : Type) := Under.mk (emptyInitial.to (Fin 3))

private def collapse (n : Fin 4) : Fin 3 :=
  if n.val ≤ 1 then 0 else ⟨n.val - 1, by omega⟩

private def retain (n : Fin 3) : Fin 4 :=
  if n = 0 then 0 else ⟨n.val + 1, by omega⟩

private def retractLast : Retract image (F.obj 1) where
  i := Under.homMk (↾retain) (emptyInitial.hom_ext _ _)
  r := Under.homMk (↾collapse) (emptyInitial.hom_ext _ _)
  retract := Under.UnderMorphism.ext (by
    ext x
    exact (show ∀ n : Fin 3, collapse (retain n) = n from by decide) x)

private noncomputable def terminalRetract : Retract image (colimit (restrict F Set.univ)) :=
  ⟨retractLast.i ≫ originalTerminal.inv, originalTerminal.hom ≫ retractLast.r, by
    rw [Category.assoc, Iso.inv_hom_id_assoc, retractLast.retract]⟩

private noncomputable def E : IdempotentStage.Exhaustion tree κ
    (terminalRetract.r ≫ terminalRetract.i) :=
  IdempotentStage.exhaustion good Cardinal.aleph0_lt_aleph_one (by
    change (terminalRetract.r ≫ terminalRetract.i) ≫
      terminalRetract.r ≫ terminalRetract.i = _
    rw [Category.assoc, terminalRetract.retract_assoc])

private noncomputable def split : E.Splitting := E.splitting

private theorem originalTerminal_leg :
    colimit.ι (restrict F Set.univ) last ≫ originalTerminal.hom = 𝟙 _ := by
  unfold originalTerminal
  exact (colimit.comp_coconePointUniqueUpToIso_hom endColimit last).trans
    (by
      change (restrict F Set.univ).map (lastTerminal.from last) = _
      convert (restrict F Set.univ).map_id last using 1)

private noncomputable def originalPoint (j : E.Index) (hj : (1 : Fin 2) ∈ (E.stage j).vertices) :
    F.obj 1 ⟶ split.diagram.obj j :=
  colimit.ι (restrict F ((E.stage j).vertices : Set (Fin 2))) ⟨1, hj⟩ ≫
    split.retract.r.app j

private theorem terminal_onOriginalPoint (j : E.Index) (hj : (1 : Fin 2) ∈ (E.stage j).vertices) :
    originalPoint j hj ≫ (split.splitTotalCocone terminalRetract).ι.app j = retractLast.r := by
  let leg := colimit.ι (restrict F ((E.stage j).vertices : Set (Fin 2))) ⟨1, hj⟩
  let inc := inclusion F (Set.subset_univ ((E.stage j).vertices : Set (Fin 2)))
  let t := terminalRetract
  have he : split.retract.r.app j ≫ split.retract.i.app j = (E.stage j).endo :=
    by simpa only [NatTrans.comp_app, naturalIdempotent] using NatTrans.congr_app split.splits j
  calc
    _ = leg ≫ (split.retract.r.app j ≫ split.retract.i.app j) ≫ inc ≫ t.r := by
      have hh := congrArg (originalPoint j hj ≫ ·) (split.splitTotalLeg t j)
      exact hh.trans (by
        change (leg ≫ split.retract.r.app j) ≫ _ = _
        exact (Category.assoc _ _ _).trans (congrArg (leg ≫ ·) (Category.assoc _ _ _).symm))
    _ = leg ≫ (E.stage j).endo ≫ inc ≫ t.r :=
      congrArg (fun k ↦ leg ≫ k ≫ inc ≫ t.r) he
    _ = leg ≫ inc ≫ (t.r ≫ t.i) ≫ t.r := by
      exact congrArg (leg ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.r) (E.stage j).total).trans
          (Category.assoc _ _ _)))
    _ = leg ≫ inc ≫ t.r :=
      congrArg (leg ≫ ·) (congrArg (inc ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (t.r ≫ ·) t.retract).trans (Category.comp_id _))))
    _ = colimit.ι (restrict F Set.univ) last ≫ originalTerminal.hom ≫ retractLast.r :=
      ι_inclusion_assoc F _ _ _
    _ = retractLast.r := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ retractLast.r) originalTerminal_leg).trans (Category.id_comp _))

/-- The original terminal map sends both 0 and 1 to 0, while retaining two
different points. Its domain leg passes through a stage of the chosen transfinite
family and the actual terminal cocone. -/
example : ∃ (j : E.Index) (hj : (1 : Fin 2) ∈ (E.stage j).vertices),
    let k := (originalPoint j hj ≫ (split.splitTotalCocone terminalRetract).ι.app j).right
    k (0 : Fin 4) = (0 : Fin 3) ∧ k (1 : Fin 4) = (0 : Fin 3) ∧
      k (2 : Fin 4) = (1 : Fin 3) ∧ k (3 : Fin 4) = (2 : Fin 3) := by
  obtain ⟨j, hj⟩ := E.cover 1
  refine ⟨j, hj, ?_⟩
  simp only [terminal_onOriginalPoint]
  change collapse 0 = 0 ∧ collapse 1 = 0 ∧ collapse 2 = 1 ∧ collapse 3 = 2
  decide

end CellTreeIdempotentsExample
