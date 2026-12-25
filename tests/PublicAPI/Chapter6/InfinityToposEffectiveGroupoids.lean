module

import HigherToposTheory

-- InfinityToposEffectiveGroupoids (HTT Remark 6.4.3.8)
example : List Lean.Name :=
  [``HigherToposTheory.IsInfinityTopos.hasColimitDescent,
    ``HigherToposTheory.IsInfinityTopos.isCechNerve_of_isGeometricRealization,
    ``HigherToposTheory.IsInfinityTopos.isEffectiveGroupoid,
    ``HigherToposTheory.IsInfinityTopos.isEffectiveGroupoid_iff_isGroupoidObject,
    ``HigherToposTheory.IsInfinityTopos.isEffectiveGroupoid_iff_isEfficientGroupoid_top]
