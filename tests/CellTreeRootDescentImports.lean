module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.CellTree.descendRoot,
   ``HigherToposTheory.CellTree.descendFromPresentation,
   ``HigherToposTheory.CellTree.RootDescent.tree,
   ``HigherToposTheory.CellTree.RootDescent.diagramIso,
   ``HigherToposTheory.CellTree.RootDescent.colimitIso,
   ``HigherToposTheory.CellTree.RootDescent.finalIso,
   ``HigherToposTheory.CellTree.RootDescent.cellMap_diagramIso,
   ``HigherToposTheory.CellTree.RootDescent.attach_diagramIso,
   ``HigherToposTheory.CellTree.RootDescent.latchingIso,
   ``HigherToposTheory.CellTree.RootDescent.ι_colimitIso,
   ``HigherToposTheory.UnderPushoutCoherence.pushoutComp_assoc]
