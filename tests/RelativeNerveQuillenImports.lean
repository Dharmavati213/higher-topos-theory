module

import HigherToposTheory

open HigherToposTheory.RelativeNerve

example : List Lean.Name :=
  [``exists_relativeNerveQuillenEquivalence,
   ``isQuillenAdjunction_relativeNerve,
   ``hasLiftingProperty_leftAdjoint_map,
   ``relativeNerve_derivedUnitCounit_isIso,
   ``covariantHEquivalences_iff_geometric_mate,
   ``markedAdjunction,
   ``markedAdjunction_unit_edge_mem_iff,
   ``hasLiftingProperty_markedLeftAdjoint_map,
   ``absoluteCartesianEquivalences_markedCounit_app]
