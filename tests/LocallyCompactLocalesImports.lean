module

import HigherToposTheory.Chapter7.LocallyCompactLocales

/-!
Narrow public import and `@[expose]` unfolding check for
`HigherToposTheory.Chapter7.LocallyCompactLocales` (HTT 7.3.1.7–7.3.1.11).
-/

namespace LocallyCompactLocalesImportTests

open CategoryTheory Limits TopologicalSpace
open HigherToposTheory

-- Quiet public-surface resolution check covering all 30 exported declarations
example : List Lean.Name :=
  [ ``HigherToposTheory.IsLocallyCompactHTT
  , ``HigherToposTheory.isLocallyCompactHTT_iff_locallyCompactSpace
  , ``HigherToposTheory.isLocallyCompactHTT_iff_weaklyLocallyCompactSpace_of_t2
  , ``HigherToposTheory.isLocallyCompactHTT_of_isTopologicalBasis_compactOpen
  , ``HigherToposTheory.isLocallyCompactHTT_of_prespectralSpace
  , ``HigherToposTheory.SierpinskiSpace
  , ``HigherToposTheory.SierpinskiSpace.openPoint
  , ``HigherToposTheory.SierpinskiSpace.closedPoint
  , ``HigherToposTheory.isOpen_sierpinski_iff
  , ``HigherToposTheory.sierpinskiIndicator
  , ``HigherToposTheory.isLocallyCompactHTT_of_continuous_eval_sierpinski
  , ``HigherToposTheory.isLocallyCompactHTT_iff_continuous_eval
  , ``HigherToposTheory.compactOpenCurryEquiv
  , ``HigherToposTheory.compactOpenCurryEquiv_apply
  , ``HigherToposTheory.compactOpenCurryEquiv_symm_apply
  , ``HigherToposTheory.continuousMap_curry_comp_prodMap
  , ``HigherToposTheory.isLocallyCompactHTT_iff_compactOpen_represents
  , ``HigherToposTheory.opensProdFrameDesc
  , ``HigherToposTheory.opensProdFrameDesc_openRect
  , ``HigherToposTheory.opensProdFrameDesc_comp_fst
  , ``HigherToposTheory.opensProdFrameDesc_comp_snd
  , ``HigherToposTheory.opensProdFrameDesc_unique
  , ``HigherToposTheory.opensProdCofan
  , ``HigherToposTheory.isColimit_opensProdCofan
  , ``HigherToposTheory.isIso_desc_opensProdCofan
  , ``HigherToposTheory.opensProdFan
  , ``HigherToposTheory.isLimit_opensProdFan
  , ``HigherToposTheory.isInitial_opens_punit
  , ``HigherToposTheory.isTerminal_topToLocale_punit
  , ``HigherToposTheory.isPullback_opensProd_locale
  ]

-- `@[expose]` definitional unfolding checks across module boundary
example (X : Type*) [TopologicalSpace X] :
    IsLocallyCompactHTT X =
      ∀ U : Set X, IsOpen U → ∀ x ∈ U,
        ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ K := rfl

example : (SierpinskiSpace.openPoint : SierpinskiSpace.{0}) = ⟨ULift.up true⟩ := rfl
example : (SierpinskiSpace.closedPoint : SierpinskiSpace.{0}) = ⟨ULift.up false⟩ := rfl

example {X Z Y : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) (f : C(Z × X, Y)) (z : Z) (x : X) :
    compactOpenCurryEquiv hX f z x = f (z, x) := rfl

end LocallyCompactLocalesImportTests
