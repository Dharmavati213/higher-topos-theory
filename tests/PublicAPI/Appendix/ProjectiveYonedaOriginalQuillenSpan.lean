module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``HigherToposTheory.SimplicialModelCat.QuillenEquivalence,
    ``HigherToposTheory.SimplicialModelCat.exists_categoricalEquivalence_of_quillenSpan,
    ``exists_originalQuillenSpan_of_categoricalEquivalence]
