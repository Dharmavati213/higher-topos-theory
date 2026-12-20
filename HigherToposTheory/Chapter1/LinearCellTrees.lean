module

public import HigherToposTheory.Chapter1.CellTreeSaturation
public import HigherToposTheory.Chapter3.SourceWeakSaturation

/-!
# Rooted pushout sequences as cell trees

The opening step of [HTT Proposition A.1.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=826)
(April 2017, printed p. 808) regards a transfinite sequence of pushouts under a root as a
cell tree. The diagram stays fixed, including its strict prefixes and colimit. In the
linear case the comparison maps of the tree are pushouts of generators, as in the
definition of a cell tree used by [Example A.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] {S : MorphismProperty C} {X : C}

private theorem latchingMap_eq_desc (F : A ⥤ Under X) (a : A) :
    latchingMap F a =
      (colimit.isColimit (earlierStages F a)).desc ((Set.principalSegIio a).cocone F) := by
  apply colimit.hom_ext
  intro b
  simp [Set.principalSegIio]

/-- Pushout membership of the latching map is independent of the chosen prefix colimit. -/
theorem pushouts_latchingMap_iff (F : A ⥤ Under X) (a : A)
    {s : Cocone (earlierStages F a)} (hs : IsColimit s) :
    S.pushouts (latchingMap F a).right ↔
      S.pushouts (hs.desc ((Set.principalSegIio a).cocone F)).right := by
  let e := (colimit.isColimit (earlierStages F a)).coconePointUniqueUpToIso hs
  have he : e.hom ≫ hs.desc ((Set.principalSegIio a).cocone F) = latchingMap F a := by
    rw [latchingMap_eq_desc]
    exact IsColimit.coconePointUniqueUpToIso_hom_desc _ _
  rw [← he]
  exact S.pushouts.cancel_left_of_respectsIso ((Under.forget X).mapIso e).hom _

variable [WellFoundedLT A]

/-- A rooted diagram with pushout comparisons is a cell tree on that same diagram. The
comparison hypothesis can use any chosen colimit cocone on each strict prefix. -/
noncomputable def ofPushoutStages (F : A ⥤ Under X) (s : ∀ a, Cocone (earlierStages F a))
    (hs : ∀ a, IsColimit (s a))
    (h : ∀ a, S.pushouts ((hs a).desc ((Set.principalSegIio a).cocone F)).right) :
    CellTree S X A := by
  classical
  have h' (a : A) := (pushouts_latchingMap_iff F a (hs a)).2 (h a)
  choose B D cell attach cellMap cell_mem square using h'
  exact
    { diagram := F
      cellSource := B
      cellTarget := D
      cell := cell
      cell_mem := cell_mem
      attach := attach
      cellMap := cellMap
      isPushout := fun a ↦ (square a).flip }

@[simp]
theorem ofPushoutStages_diagram (F : A ⥤ Under X) (s : ∀ a, Cocone (earlierStages F a))
    (hs : ∀ a, IsColimit (s a))
    (h : ∀ a, S.pushouts ((hs a).desc ((Set.principalSegIio a).cocone F)).right) :
    (ofPushoutStages F s hs h).diagram = F := rfl

/-- The comparison to a tree vertex from any colimit of its strict prefix is a pushout
of a generator. For a well-order these are the comparisons of the rooted sequence. -/
theorem pushouts_stageDesc (T : CellTree S X A) (a : A)
    {s : Cocone (earlierStages T.diagram a)} (hs : IsColimit s) :
    S.pushouts (hs.desc ((Set.principalSegIio a).cocone T.diagram)).right :=
  (pushouts_latchingMap_iff T.diagram a hs).1
    (S.pushouts_mk (T.isPushout a).flip (T.cell_mem a))

end HigherToposTheory.CellTree
