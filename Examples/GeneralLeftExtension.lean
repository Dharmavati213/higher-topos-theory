import HigherToposTheory.Chapter4.GeneralLeftExtension

/-! The projection of the cylinder of `Δ¹ ⟶ Δ⁰` is a left extension from the
constant diagram at `0` to the constant diagram at `1`. -/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial

namespace GeneralLeftExtensionExample

noncomputable section

private abbrev collapse : (Δ[1] : SSet) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private abbrev zero : (Δ[1] : SSet) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)

private abbrev one : (Δ[0] : SSet) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)

private def extension : LeftExtension collapse zero :=
  LeftExtension.cylinderEquiv.symm
    ⟨LeftExtensionCylinder.projection collapse, LeftExtensionCylinder.sourceIn_projection collapse⟩

private theorem extension_target : extension.target = one := by
  simpa only [extension, LeftExtension.cylinderEquiv_symm_target] using
    LeftExtensionCylinder.targetIn_projection collapse

example : extension.toCylinder = LeftExtensionCylinder.projection collapse := by
  rw [← LeftExtension.cylinderEquiv_apply_val]
  exact congrArg Subtype.val (Equiv.apply_symm_apply LeftExtension.cylinderEquiv _)

example : LeftExtensionCylinder.prismIn collapse ≫ LeftExtensionCylinder.projection collapse =
    snd Δ[1] Δ[1] := LeftExtensionCylinder.prismIn_projection collapse

example : zero ≠ collapse ≫ extension.target := by
  rw [extension_target, SSet.comp_const]
  intro h
  let vertex : (Δ[1] : SSet) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) vertex
  have h01 : (0 : Fin 2) = 1 := congrArg stdSimplex.obj₀Equiv he
  exact (by decide : (0 : Fin 2) ≠ 1) h01

end

end GeneralLeftExtensionExample
