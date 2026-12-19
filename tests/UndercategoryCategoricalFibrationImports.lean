module

import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
Import regression test for HTT Lemma 5.4.5.3. The narrow module exports the lifting transport
and both categorical-fibration forms.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.hasLiftingProperty_simplicialUndercategoryPostcomp
  , ``HigherToposTheory.categoricalFibrations_simplicialUndercategoryPostcomp
  , ``HigherToposTheory.isCategoricalFibration_simplicialUndercategoryPostcomp
  ]
