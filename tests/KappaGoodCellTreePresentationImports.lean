module

import HigherToposTheory.Chapter1.KappaGoodCellTreePresentation

open CategoryTheory Limits HigherToposTheory

example : List Lean.Name :=
  [``KappaGoodPresentation,
    ``KappaGoodPresentation.toCellTree,
    ``KappaGoodPresentation.toCellTree_isKappaGood,
    ``KappaGoodPresentation.toCellTreeIso,
    ``KappaGoodPresentation.mem_weakSaturation_compactArrows,
    ``KappaGoodPresentation.mem_weakSaturation,
    ``CompactPushoutSequence.toCellTree,
    ``CompactPushoutSequence.toCellTree_diagram,
    ``CompactPushoutSequence.kappaGoodPresentation,
    ``exists_kappaGoodPresentation,
    ``exists_kappaGoodPresentation_of_ordinaryPresentable]

example {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
    {S : MorphismProperty C} {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {X : C} {Y : Under X} (P : KappaGoodPresentation S κ Y) :
    P.toCellTree.diagram = P.tree.diagram :=
  rfl

example {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
    {S : MorphismProperty C} {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {X : C} {Y : Under X} (P : KappaGoodPresentation S κ Y) :
    P.toCellTreeIso = P.iso :=
  rfl
