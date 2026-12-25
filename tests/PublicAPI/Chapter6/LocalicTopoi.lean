module

import HigherToposTheory

-- LocalicTopoi (HTT Definition 6.4.5.8)
example : List Lean.Name :=
  [``HigherToposTheory.IsNLocalic,
    ``HigherToposTheory.IsLocalic,
    ``HigherToposTheory.IsNTopos.isNLocalic_self,
    ``HigherToposTheory.IsNTopos.categoricalEquivalences_truncationRestriction]
