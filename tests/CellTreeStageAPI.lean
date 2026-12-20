module

import HigherToposTheory.Chapter1.CellTreeSaturation

/-! Explicit callers of the partial-order stage API through the narrow import. -/

open CategoryTheory Limits HigherToposTheory

universe w v u i j

section

variable {V : Type w} [PartialOrder V] {D : Type u} [Category.{v} D]
  [HasColimitsOfSize.{w,w} D] (F : V ⥤ D) {J : Type j} [hJ : PartialOrder J]
  (stage : J → Set V) (ordered : Monotone stage)

example {a b : J} (f : a ⟶ b) :
    (@CellTree.stageDiagram V _ D _ _ F J hJ stage ordered).map f =
      CellTree.inclusion F (ordered (leOfHom f)) := rfl

example {B : Set V} (h : ∀ k, stage k ⊆ B) (k : J) :
    (@CellTree.stageCocone V _ D _ _ F J hJ stage ordered B h).ι.app k =
      CellTree.inclusion F (h k) := rfl

example [hDir : IsDirectedOrder J] {B : Set V} (h : ∀ k, stage k ⊆ B)
    (cover : ∀ b : B, ∃ k, b.val ∈ stage k) :
    @CellTree.isColimit_stageCocone V _ D _ _ F J hJ stage ordered hDir B h cover =
      CellTree.isColimit_stageCoconePreorder F stage ordered h cover := rfl

example {I : Type i} [hI : PartialOrder I] (reindex : I ⥤ J) :
    let comparison :
        CellTree.stageDiagram F (fun k ↦ stage (reindex.obj k))
          (fun _ _ h ↦ ordered (leOfHom (reindex.map (homOfLE h)))) =
          reindex ⋙ CellTree.stageDiagram F stage ordered :=
      @CellTree.stageDiagram_comp V _ D _ _ F J hJ stage ordered I hI reindex
    comparison = rfl := rfl

example [hDir : IsDirectedOrder J] :
    @CellTree.isColimit_stageUnionCocone V _ D _ _ F J hJ stage ordered hDir =
      CellTree.isColimit_stageUnionCoconePreorder F stage ordered := rfl

end
