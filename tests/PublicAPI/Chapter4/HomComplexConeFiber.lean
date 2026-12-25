module

import HigherToposTheory

open HigherToposTheory.HomComplexConeFiber

-- Hom complexes out of a mapping cone (HTT 4.4.5.1 input, Hub #4097)
example : List Lean.Name := [
  ``coneCochainSigned,
  ``coneCochainSigned_δ,
  ``fibHom,
  ``homConeIso,
  ``homConeIso_hom_f_fst,
  ``homConeIso_hom_f_descCochain]
