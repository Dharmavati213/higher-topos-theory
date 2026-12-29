module

import HigherToposTheory

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

/-- The inner two-horn in the walking composable pair needs a new simplex.
Its hull contains the identity two-simplex and hence the whole ambient simplex. -/
example :
    ∃ B : (Δ[2] : SSet.{1}).Subcomplex, Λ[2, 1] < B ∧ B = ⊤ := by
  let A : (Δ[2] : SSet.{1}).Subcomplex := Λ[2, 1]
  let κ := Cardinal.aleph.{0} 1
  obtain ⟨B, hAB, _, hB⟩ := exists_isKappaSmall_quasicategory_subcomplex
    Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one A
    (hasCardinalLT_of_finite _ κ Cardinal.aleph0_lt_aleph_one.le)
  let := hB
  have hi₀ : (0 : Fin 3) < 1 := by decide
  have hi₂ : (1 : Fin 3) < Fin.last 2 := by decide
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hi₀ hi₂ (SSet.Subcomplex.homOfLE hAB)
  have hι : A.ι ≫ (g ≫ B.ι) = A.ι := by
    rw [← Category.assoc, ← hg]
    rfl
  have hid : g ≫ B.ι = 𝟙 _ :=
    (existsUnique_innerHornFiller_of_iso_nerve (SSet.stdSimplex.isoNerve.{1} 2)
      hi₀ hi₂ A.ι).unique hι (Category.comp_id _)
  have htop : B = ⊤ := by
    have hr := SSet.Subcomplex.range_comp g B.ι
    rw [hid, SSet.Subcomplex.range_eq_top] at hr
    apply eq_top_iff.mpr
    simpa only [Subfunctor.range_ι] using
      hr.le.trans (SSet.Subcomplex.image_le_range _ B.ι)
  refine ⟨B, lt_of_le_of_ne hAB ?_, htop⟩
  intro h
  change A = B at h
  have hm : SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋2⦌) ∈ A.obj (op ⦋2⦌) := by
    rw [h, htop]
    exact Set.mem_univ _
  exact SSet.objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌) hm
