module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``MarkedSSet.vertexPrismEdge,
    ``MarkedSSet.vertexPrismEdge_comp_whiskerRight,
    ``MarkedSSet.verticalMarkedPrism,
    ``MarkedSSet.relativeFinalVertexMarkedPrismInclusion,
    ``MarkedSSet.sigmaFinalVertexMarkedPrism,
    ``MarkedSSet.sigmaFinalVertexMarkedPrismι,
    ``MarkedSSet.isColimitSigmaFinalVertexMarkedPrism,
    ``MarkedSSet.comapHomOfLE_le_iSup_mem,
    ``MarkedSSet.markedAnodyne_verticalMarkedPrism_step,
    ``MarkedSSet.markedAnodyne_relativeFinalVertexMarkedPrismInclusion]
