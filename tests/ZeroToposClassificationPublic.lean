module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

example : List Lean.Name :=
  [``isZeroTopos_iff_exists_locale, ``SieveReflection.adjunction,
   ``SieveReflection.preservesFiniteLimitDiagram,
   ``presheaves.subterminalSupportMap_categoricalEquivalence,
   ``exists_ranked_sieveReflection_iff_exists_locale, ``SieveReflection.presheafReflector_isLeftExact,
   ``SieveReflection.presheafReflector_isLocalizationFunctor]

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

open Opposite
open scoped Simplicial

/- A moving filtered diagram runs from the empty set to the proper singleton
{false}. Its colimit is attained at the last vertex and the principal-sieve
inclusion preserves the very same cocone. -/
example :
    let R := localeSieveReflection (Set Bool)
    let f : Fin 2 →o Set Bool :=
      ⟨fun j ↦ if j = 0 then ∅ else {false}, by
        intro a b hab
        by_cases ha : a = 0
        · simp [ha]
        have hb : b ≠ 0 := fun h ↦ ha (le_antisymm (h ▸ hab) (Fin.zero_le a))
        simp [ha, hb]⟩
    let p := nerveMap f.monotone.functor
    ∃ c : simplicialRightCone (nerve (Fin 2)) ⟶ nerve (Set Bool),
      simplicialRightConeDiagram.app _ ≫ c = p ∧
      rightConeApex c = {false} ∧
      IsColimitDiagram (c ≫ nerveMap R.adj.monotone_u.functor) ∧
      rightConeApex (c ≫ nerveMap R.adj.monotone_u.functor) = R.inclusion {false} := by
  intro R f p
  have hκ := Cardinal.isRegular_aleph0
  have hK : IsKappaFiltered (nerve (Fin 2)) Cardinal.aleph0.{0} :=
    (isKappaFiltered_nerve_iff hκ).2 fun _ _ ↦ ⟨1, fun x _ ↦ by fin_cases x <;> decide⟩
  have hP : HasCardinalLT (Set Bool) Cardinal.aleph0.{0} :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance
  have hI := isKappaContinuous_nerveMap hκ hP
    (⟨R.inclusion, R.adj.monotone_u⟩ : Set Bool →o _)
  obtain ⟨c, hBase, hc⟩ := hI.domain.exists_colimit hK p
  have hGreatest := isGreatest_rightConeApex_of_isKappaFiltered hK hP c hc
  rw [hBase] at hGreatest
  have hLast : posetNerveEval p (nerveEquiv.symm 1) = {false} := by
    change f 1 = {false}
    change (if (1 : Fin 2) = 0 then ∅ else {false}) = ({false} : Set Bool)
    simp [show (1 : Fin 2) ≠ 0 by decide]
  have hApex : rightConeApex c = {false} := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := hGreatest.1
      rw [← hx]
      have hEval : posetNerveEval p x = f (nerveEquiv x) := rfl
      rw [hEval]
      change (if nerveEquiv x = 0 then ∅ else {false}) ⊆ ({false} : Set Bool)
      split
      · exact Set.empty_subset _
      · rfl
    · rw [← hLast]
      exact hGreatest.2 (Set.mem_range_self _)
  refine ⟨c, hBase, hApex, hI.preserves_colimit hK c hc, ?_⟩
  exact congrArg R.inclusion hApex
