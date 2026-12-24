module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``kanQuillen_weakEquivalence_iff_realization_homotopyEquiv,
  ``joyal_kanQuillen_cofibrations,
  ``joyal_weakEquivalences_le_kanQuillen,
  ``joyal_kanQuillen_identity_isQuillen,
  ``kanQuillen_fibrations_le_joyal,
  ``kanJoyalModelComparison_collapse,
  ``kanJoyalModelComparison]
