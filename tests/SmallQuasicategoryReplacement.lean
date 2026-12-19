module

import HigherToposTheory

open CategoryTheory HigherToposTheory Opposite
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

/-- The replacement of the inner two-horn adds a filler that cannot factor
through the old stage. This example uses separate simplicial and cardinal universes. -/
example :
    let K : SSet.{1} := Λ[2, 1]
    let Q := smallQuasicategoryReplacement K
    let j := smallQuasicategoryReplacementUnit K
    IsKappaSmall Q (Cardinal.aleph.{0} 1) ∧
      ∃ s : (Δ[2] : SSet.{1}) ⟶ Q, Λ[2, 1].ι ≫ s = j ∧
        ¬ ∃ t : (Δ[2] : SSet.{1}) ⟶ K, t ≫ j = s := by
  intro K Q j
  let κ := Cardinal.aleph.{0} 1
  let i : K ⟶ (Δ[2] : SSet.{1}) := Λ[2, 1].ι
  have hi₀ : (0 : Fin 3) < 1 := by decide
  have hi₂ : (1 : Fin 3) < Fin.last 2 := by decide
  obtain ⟨s, hs⟩ := SSet.Quasicategory.hornFilling hi₀ hi₂ j
  have hi := SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions.horn_ι.{1} hi₀ hi₂)
  obtain ⟨g, hg, _⟩ := exists_categoricalEquivalence_from_smallQuasicategoryReplacement hi
  refine ⟨isKappaSmall_smallQuasicategoryReplacement Cardinal.isRegular_aleph_one
    Cardinal.aleph0_lt_aleph_one (hasCardinalLT_of_finite K.N κ Cardinal.aleph0_lt_aleph_one.le),
    s, hs.symm, ?_⟩
  have hid : s ≫ g = 𝟙 _ :=
    (existsUnique_innerHornFiller_of_iso_nerve (SSet.stdSimplex.isoNerve.{1} 2) hi₀ hi₂ i).unique
      (by rw [← Category.assoc, ← hs]; exact hg) (Category.comp_id _)
  rintro ⟨t, ht⟩
  have hgi : j ≫ g = i := hg
  have hti : t ≫ i = 𝟙 _ := by
    rw [← hgi, ← Category.assoc, ht]
    exact hid
  let x := SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋2⦌)
  have hx := ConcreteCategory.congr_hom (congr_app hti (op ⦋2⦌)) x
  change (t.app _ x).val = x at hx
  have hmem : x ∈ Λ[2, 1].obj (op ⦋2⦌) := by
    rw [← hx]
    exact (t.app _ x).property
  exact SSet.objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌) hmem
