module

import HigherToposTheory

open HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.ObjectFirst

example : List Lean.Name :=
  [``walkingArrow_lifting_of_hom_lifting, ``homCells_rlp, ``mixedGenerators_rlp,
   ``adjoinedIsCoproduct, ``homCells_left_obj_bijective, ``objectFirst_factorization, ``objectFirst_presentation]
