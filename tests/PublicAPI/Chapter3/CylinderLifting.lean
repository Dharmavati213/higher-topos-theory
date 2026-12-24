module

import HigherToposTheory

-- Cylinder lifts of HTT Propositions 3.1.1.6 and 3.1.2.3
example : List Lean.Name := [
  ``HigherToposTheory.exists_leftCylinderLift_one_of_isCartesianFibration,
  ``HigherToposTheory.exists_leftCylinderLift_zero_of_isCocartesianFibration,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_terminalEndpoint]
