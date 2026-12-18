module

import HigherToposTheory.Chapter2.SimplicialCylinderAttachment

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

namespace HigherToposTheory.SimplicialCylinderAttachment

private abbrev X := (Δ[2] : SSet.{0})
private abbrev S := (Δ[1] : SSet.{0})
private abbrev collapse : X ⟶ S := stdSimplex.σ (0 : Fin 2)
private noncomputable abbrev Z := pushout (SSet.ι₀ (X := X)) collapse
private noncomputable abbrev intoPrism : X ⊗ S ⟶ Z := pushout.inl _ _
private noncomputable abbrev intoBase : S ⟶ Z := pushout.inr _ _
private noncomputable abbrev timeOne : X ⟶ Z := SSet.ι₁ ≫ intoPrism

private noncomputable def projection : Z ⟶ S :=
  pushout.desc (fst X S ≫ collapse) (𝟙 S) (by simp)

private abbrev D : S.Subcomplex := stdSimplex.face {1}

-- The cylinder identifies two vertices at time zero via the degeneracy.
-- Time one embeds the whole triangle, and the inverse-image subcomplex is proper.
example :
    ¬ Mono collapse ∧ Mono timeOne ∧ D.preimage projection < ⊤ ∧
      IsPushout (restrictedTerminalFace projection D timeOne)
        (D.preimage (timeOne ≫ projection)).ι
        (boundaryIn projection D timeOne) (terminalFaceIn projection D timeOne) ∧
      boundaryIn projection D timeOne ≫ (attachingSubcomplex projection D timeOne).ι =
        (D.preimage projection).ι ∧
      terminalFaceIn projection D timeOne ≫ (attachingSubcomplex projection D timeOne).ι =
        timeOne := by
  have hNonmono : ¬ Mono collapse := by
    intro h
    have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app collapse).1 h (op ⦋0⦌))
    have hvertices : stdSimplex.obj₀Equiv.symm (0 : Fin 3) =
        stdSimplex.obj₀Equiv.symm (1 : Fin 3) := hinj (by rfl)
    exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective hvertices)
  have hProper : D.preimage projection < ⊤ := by
    let v : S _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let z := intoBase.app (op ⦋0⦌) v
    have hbase : intoBase ≫ projection = 𝟙 S := pushout.inr_desc _ _ _
    have hproj : projection.app (op ⦋0⦌) z = v :=
      congrArg (fun a : S ⟶ S ↦ a.app (op ⦋0⦌) v) hbase
    refine lt_of_le_of_ne le_top fun hTop ↦ ?_
    have hz : z ∈ (D.preimage projection).obj (op ⦋0⦌) := by simp [hTop]
    change projection.app (op ⦋0⦌) z ∈ D.obj (op ⦋0⦌) at hz
    rw [hproj] at hz
    have hv := (stdSimplex.mem_face_iff _ _).1 hz (0 : Fin 1)
    exact Fin.zero_ne_one (Finset.mem_singleton.1 hv)
  let : Mono timeOne := mono_terminalFace_of_isPushout (IsPushout.of_hasPushout _ _)
  exact ⟨hNonmono, inferInstance, hProper, isPushout_attachingSubcomplex _ _ _,
    boundaryIn_ι _ _ _, terminalFaceIn_ι _ _ _⟩

end HigherToposTheory.SimplicialCylinderAttachment
