import HigherToposTheory

open HigherToposTheory Metric

noncomputable section

private def antipodal : C(EuclideanSphere 0, EuclideanSphere 0) :=
  ⟨fun x ↦ ⟨-x.val, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp x.property)⟩,
    continuous_subtype_val.neg.subtype_mk _⟩

private def positivePole : EuclideanSphere 0 :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

example : antipodal positivePole ≠ positivePole ∧
    ∃ s : C(EuclideanSphere 0, EuclideanSphere 0), (antipodal.comp s).Homotopic (ContinuousMap.id _) := by
  have hsq : antipodal.comp antipodal = ContinuousMap.id _ :=
    ContinuousMap.ext fun x ↦ Subtype.ext (neg_neg x.val)
  have h : IsWeakHomotopyEquivalence antipodal :=
    isWeakHomotopyEquivalence_of_homotopyInverse antipodal antipodal
      (hsq.symm ▸ ContinuousMap.Homotopy.refl _) (hsq.symm ▸ ContinuousMap.Homotopy.refl _)
  refine ⟨?_, h.exists_homotopyRightInverse_sphere⟩
  intro he
  have hv := congrArg (fun x : EuclideanSphere 0 ↦ x.val 0) he
  norm_num [antipodal, positivePole] at hv
