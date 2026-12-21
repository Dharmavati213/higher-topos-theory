module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

example : List Lean.Name :=
  [``isZeroTopos_iff_exists_locale, ``SieveReflection.adjunction,
   ``SieveReflection.preservesFiniteLimitDiagram,
   ``presheaves.subterminalSupportMap_categoricalEquivalence]

/- The two proper principal sieves do not contain the top of the locale.
Their union still reflects to the top, since the two generators cover it. -/
example :
    let R := localeSieveReflection (Set Bool)
    let a : Set Bool := {false}
    let b : Set Bool := {true}
    let x := (nerveSieveSupportOrderIso (Set Bool)).symm Set.univ
    x ∉ R.inclusion a ⊔ R.inclusion b ∧
      R.reflect (R.inclusion a ⊔ R.inclusion b) = Set.univ := by
  dsimp only
  let R := localeSieveReflection (Set Bool)
  let a : Set Bool := {false}
  let b : Set Bool := {true}
  let e := nerveSieveSupportOrderIso (Set Bool)
  change e.symm Set.univ ∉ R.inclusion a ⊔ R.inclusion b ∧
     R.reflect (R.inclusion a ⊔ R.inclusion b) = Set.univ
  constructor
  · change ¬ (e (e.symm Set.univ) ≤ a ∨ e (e.symm Set.univ) ≤ b)
    rw [e.apply_symm_apply]
    exact fun h ↦ h.elim (fun ha ↦ Bool.noConfusion (ha (Set.mem_univ true)))
      (fun hb ↦ Bool.noConfusion (hb (Set.mem_univ false)))
  · rw [R.adj.l_sup, R.counit, R.counit]
    ext x
    cases x <;> simp [a, b]
