module

import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory Limits SSet HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u v

namespace CategoricalEquivalenceApplicationsImportTests
noncomputable section

example {n : ℤ} (hn : n ≤ 0) :
    ∃ (C D : SSet.{u}) (f : C ⟶ D), C.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence f ∧
      IsNCategory n D ∧ ¬ IsNCategory n C :=
  exists_isCategoricalEquivalence_not_isNCategory hn

end

end CategoricalEquivalenceApplicationsImportTests
