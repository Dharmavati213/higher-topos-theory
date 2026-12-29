module

import HigherToposTheory.Chapter1.ParameterizedTopologicalMappingSpaces

/-! The projection onto the realized interval parameter gives a varying
family. The adjunction sends its two endpoint restrictions to distinct
vertices of the simplicial exponential. -/

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory (snd lift whiskerLeft_snd lift_snd)
open Convexity HigherToposTheory Opposite SSet
open scoped Simplicial

namespace ParameterizedTopologicalMappingSpaceExamples

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]
private abbrev line := cgGeometricRealization.obj interval
private abbrev point := cgGeometricRealization.obj (Δ[0] : SSet.{0})

private def zeroFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
private def oneFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0

private def family : (cgParameterizedMappingSpace line line) _⦋1⦌ :=
  snd line line

private theorem realizedEndpoints_ne :
    cgGeometricRealization.{0}.map (stdSimplex.map zeroFace) ≠
      cgGeometricRealization.{0}.map (stdSimplex.map oneFace) := by
  intro h
  let vertex : |(Δ[0] : SSet.{0})| := SimplexCategory.toTopHomeo ⦋0⦌ |>.symm (StdSimplex.single 0)
  have he := congrArg (fun f : point ⟶ line ↦
    SimplexCategory.toTopHomeo ⦋1⦌ ((cgForgetToTop.map f) vertex)) h
  change SimplexCategory.toTopHomeo ⦋1⦌ ((toTop.map (stdSimplex.map zeroFace)) vertex) =
    SimplexCategory.toTopHomeo ⦋1⦌ ((toTop.map (stdSimplex.map oneFace)) vertex) at he
  simp only [SimplexCategory.toTopHomeo_naturality_apply, vertex, Homeomorph.apply_symm_apply,
    StdSimplex.map_single] at he
  exact (show zeroFace 0 ≠ oneFace 0 by decide) (StdSimplex.single_injective he)

private theorem restrictions_ne :
    (cgParameterizedMappingSpace line line).map zeroFace.op family ≠
      (cgParameterizedMappingSpace line line).map oneFace.op family := by
  intro h
  change (line ◁ cgGeometricRealization.map (stdSimplex.map zeroFace)) ≫ snd line line =
    (line ◁ cgGeometricRealization.map (stdSimplex.map oneFace)) ≫ snd line line at h
  rw [whiskerLeft_snd, whiskerLeft_snd] at h
  have he := congrArg (fun f : line ⊗ point ⟶ line ↦
    lift (cgGeometricRealization.map (stdSimplex.map zeroFace)) (𝟙 point) ≫ f) h
  apply realizedEndpoints_ne
  simpa only [← Category.assoc, lift_snd, Category.id_comp] using he

example :
    ((ihom interval).obj (cgSingular.obj line)).map zeroFace.op
        (cgRealizedMappingSimplexEquiv interval line (op ⦋1⦌) family) ≠
      ((ihom interval).obj (cgSingular.obj line)).map oneFace.op
        (cgRealizedMappingSimplexEquiv interval line (op ⦋1⦌) family) := by
  intro h
  apply restrictions_ne
  apply (cgRealizedMappingSimplexEquiv interval line (op ⦋0⦌)).injective
  exact (cgRealizedMappingSimplexEquiv_naturality interval line zeroFace.op family).trans
    (h.trans (cgRealizedMappingSimplexEquiv_naturality interval line oneFace.op family).symm)

end

end ParameterizedTopologicalMappingSpaceExamples
