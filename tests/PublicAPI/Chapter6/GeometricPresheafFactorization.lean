module

import HigherToposTheory

open HigherToposTheory

-- Factorization of a geometric morphism into presheaves (HTT 6.3.4.5)
example : List Lean.Name :=
  [``GeometricPresheafFactorization.exists_geometricTriangle,
    ``GeometricPresheafFactorization.exists_geometricPresheafFactorization,
    ``GeometricPresheafFactorization.CompactSitePresentation,
    ``GeometricPresheafFactorization.restrict,
    ``GeometricPresheafFactorization.hasInvertibleYonedaRestrictionMate,
    ``GeometricPresheafFactorization.presentable_of_topos]
