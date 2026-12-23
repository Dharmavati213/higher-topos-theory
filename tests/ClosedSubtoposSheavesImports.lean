module

import HigherToposTheory.Chapter7.ClosedSubtoposSheaves

/-!
A `module` import of `HigherToposTheory.Chapter7.ClosedSubtoposSheaves` gives HTT Corollary 7.3.2.10.
-/

open HigherToposTheory.ClosedSubtoposLocalization

example : List Lean.Name :=
  [``isClosedImmersion_sheafDirectImage, ``isClosedImmersion_sheafDirectImage_compl]
