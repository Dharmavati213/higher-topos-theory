import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``BirepresentableDiagrams, ``rightAdjointPairing, ``leftAdjointPairing,
    ``composeRightAdjoint, ``composeLeftAdjoint, ``restrictBirepresentable,
    ``leftAdjointPairing_restrictBirepresentable,
    ``areHomotopic_rightAdjointPairing_restrictBirepresentable,
    ``IsQuasicategoryLeftAdjoint.areHomotopic_toRepresentablePresheaves,
    ``AdjunctionUnitTransformation.areHomotopic_mappingSpaceDiagram]
