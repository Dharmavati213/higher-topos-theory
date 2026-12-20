module

import HigherToposTheory.Chapter1.LowerCellSubtrees
import Mathlib.CategoryTheory.Limits.Preorder

/-! A proper lower subtree of a three-vertex chain over the nonempty root `{0}`. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory

namespace LowerCellSubtreeExample

local instance : HasColimitsOfSize.{0, 0} (Set ℕ) where
  has_colimits_of_shape _ := {
    has_colimit F := (Preorder.hasColimit_iff_hasLUB F).2
      ⟨sSup (Set.range F.obj), isLUB_sSup _⟩
  }

def root : Set ℕ := {0}

abbrev vertex (a : Fin 3) : Set ℕ := Set.Iic (a.val + 1)

private theorem second_not_subset_first : ¬ vertex 1 ⊆ vertex 0 := by
  intro h
  exact (by decide : 2 ∉ vertex 0) (h (show 2 ∈ vertex 1 by decide))

def diagram : Fin 3 ⥤ Under root where
  obj a := Under.mk (homOfLE (show root ⊆ vertex a by
    intro n hn
    obtain rfl : n = 0 := hn
    exact Nat.zero_le _))
  map {i j} f := Under.homMk (homOfLE (show vertex i ⊆ vertex j from
    Set.Iic_subset_Iic.2 (Nat.add_le_add_right (leOfHom f : i.val ≤ j.val) 1)))
    (Subsingleton.elim _ _)
  map_id _ := Under.UnderMorphism.ext (Subsingleton.elim _ _)
  map_comp _ _ := Under.UnderMorphism.ext (Subsingleton.elim _ _)

noncomputable def generators : MorphismProperty (Set ℕ) :=
  ofHoms (fun a ↦ (CellTree.latchingMap diagram a).right)

noncomputable def tree : CellTree generators root (Fin 3) where
  diagram := diagram
  cellSource a := (colimit (CellTree.restrict diagram (Set.Iio a))).right
  cellTarget a := (diagram.obj a).right
  cell a := (CellTree.latchingMap diagram a).right
  cell_mem a := ⟨a⟩
  attach _ := 𝟙 _
  cellMap _ := 𝟙 _
  isPushout _ := IsPushout.of_vert_isIso ⟨by simp⟩

local notation "B" => Set.Iic (1 : Fin 3)

abbrev retained : B := ⟨1, by decide⟩

abbrev firstVertex : Set.Iio retained :=
  ⟨⟨0, by decide⟩, by change (0 : Fin 3) < 1; decide⟩

noncomputable abbrev subtree : CellTree generators root B :=
  tree.lowerSubtree (IsLowerSet.Iic 1)

/-- The retained second vertex uses the original generating arrow. -/
example : subtree.cell retained = tree.cell 1 := rfl

/-- The underlying predecessor-colimit comparison carries the original latching
map to the one at the retained second vertex. -/
example :
    (CellTree.predecessorColimitIso tree.diagram (IsLowerSet.Iic 1) retained).hom.right ≫
        (CellTree.latchingMap tree.diagram 1).right =
      (CellTree.latchingMap subtree.diagram retained).right :=
  congrArg (fun f ↦ f.right)
    (CellTree.predecessorColimitIso_hom_latchingMap tree.diagram (IsLowerSet.Iic 1) retained)

/-- At the second vertex the actual latching leg from the first vertex is an inclusion
and the latching map is noninvertible. -/
example :
    ((colimit.ι (CellTree.restrict subtree.diagram (Set.Iio retained)) firstVertex).right ≫
        (CellTree.latchingMap subtree.diagram retained).right =
      (tree.diagram.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).right) ∧
    ¬ IsIso (CellTree.latchingMap subtree.diagram retained).right := by
  constructor
  · exact congrArg (fun f ↦ f.right) (CellTree.ι_latchingMap subtree.diagram retained firstVertex)
  · intro h
    let e := CellTree.predecessorColimitIso tree.diagram (IsLowerSet.Iic 1) retained
    have hpred : Set.Iio (1 : Fin 3) ⊆ Set.Iic 0 := by
      intro b hb
      change b.val < 1 at hb
      change b.val ≤ 0
      omega
    let f := inv (CellTree.latchingMap subtree.diagram retained).right ≫ e.hom.right ≫
      (CellTree.inclusion tree.diagram hpred).right ≫ (tree.principalColimitIso 0).hom.right
    exact second_not_subset_first (leOfHom (show vertex 1 ⟶ vertex 0 from f))

/-- After the empty comparison, the map from the root to the lower subtree is
the actual root inclusion into the terminal vertex. -/
example :
    tree.emptyColimitIso.inv.right ≫ (CellTree.inclusion tree.diagram (Set.empty_subset B)).right ≫
      (tree.principalColimitIso 1).hom.right = (diagram.obj 1).hom := by
  rw [← Category.assoc, tree.emptyColimitIso_inv_inclusion_right]
  exact Under.w (tree.principalColimitIso 1).hom

/-- The principal comparison sends the first colimit leg to the genuine
noninvertible map from the first vertex to the second. -/
example :
    ((colimit.ι (CellTree.restrict tree.diagram B) ⟨0, by decide⟩).right ≫
        (tree.principalColimitIso 1).hom.right =
      (tree.diagram.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).right) ∧
    ¬ IsIso (tree.diagram.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).right := by
  constructor
  · exact congrArg (fun f ↦ f.right) (tree.ι_principalColimitIso_hom 1 ⟨0, by decide⟩)
  · intro h
    let f := (tree.diagram.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).right
    exact second_not_subset_first (leOfHom (show vertex 1 ⟶ vertex 0 from @inv _ _ _ _ f h))

end LowerCellSubtreeExample
