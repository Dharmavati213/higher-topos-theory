module

import HigherToposTheory

open HigherToposTheory.ReedyCategory HigherToposTheory.OriginalOrdinaryStrictification

example : List Lean.Name :=
  [``exists_pointwiseFactorization_of_karoubi, ``exists_strict_of_karoubi_reedy]
