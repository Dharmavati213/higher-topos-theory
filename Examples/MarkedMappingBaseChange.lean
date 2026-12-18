module

import HigherToposTheory.Chapter3.MarkedMappingBaseChange

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped MonoidalCategory Simplicial

namespace HigherToposTheory.MarkedSSet

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev vertex₀ : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
private abbrev vertex₁ : point ⟶ interval := stdSimplex.δ (0 : Fin 2)
private abbrev parameter := flat.obj interval
private noncomputable abbrev box := parameter ⊗ parameter
private noncomputable abbrev bundle : MarkedSSetOver interval :=
  Over.mk (fst parameter parameter ≫ flatToSharp.app interval)

private noncomputable def varyFiber : parameter ⟶ markedMapOver bundle bundle :=
  (markedMapOverEquiv bundle bundle parameter).symm
    ⟨lift (fst box parameter ≫ fst parameter parameter) (snd box parameter), by
      change _ ≫ fst parameter parameter ≫ flatToSharp.app interval = _
      rw [lift_fst_assoc]
      exact Category.assoc _ _ _⟩

private noncomputable abbrev fiber := (Over.pullback (sharp.map vertex₀)).obj bundle
private noncomputable abbrev projection : fiber.left ⟶ bundle.left :=
  pullback.fst bundle.hom (sharp.map vertex₀)

private noncomputable def restricted : fiber.left ⊗ parameter ⟶ fiber.left :=
  (markedMapOverEquiv fiber fiber parameter
    (varyFiber ≫ markedMapOverBaseChange vertex₀ bundle bundle)).1

private theorem restricted_projection :
    restricted ≫ projection =
      lift (fst fiber.left parameter ≫ projection ≫ fst parameter parameter)
        (snd fiber.left parameter) := by
  unfold restricted
  rw [markedMapOverEquiv_comp_baseChange, varyFiber, Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    exact whiskerRight_fst_assoc projection parameter _
  · rw [Category.assoc, lift_snd, lift_snd]
    exact whiskerRight_snd projection parameter

private noncomputable def fiberVertex₀ : flat.obj point ⟶ fiber.left :=
  pullback.lift (lift (flat.map vertex₀) (flat.map vertex₀)) (flatToSharp.app point) (by
    change lift (flat.map vertex₀) (flat.map vertex₀) ≫
      (fst parameter parameter ≫ flatToSharp.app interval) = flatToSharp.app point ≫ sharp.map vertex₀
    rw [lift_fst_assoc, flatToSharp.naturality])

-- The family varies the fiber coordinate even after restricting the base to vertex zero.
-- Evaluating at parameter one takes the fiber's vertex zero to vertex one.
example :
    restricted ≫ fiber.hom = fst fiber.left parameter ≫ fiber.hom ∧
    restricted ≠ fst fiber.left parameter := by
  refine ⟨(markedMapOverEquiv fiber fiber parameter
    (varyFiber ≫ markedMapOverBaseChange vertex₀ bundle bundle)).2, ?_⟩
  intro h
  have he := congrArg (fun f : fiber.left ⊗ parameter ⟶ fiber.left ↦
    lift fiberVertex₀ (flat.map vertex₁) ≫ (f ≫ projection) ≫ snd parameter parameter) h
  rw [restricted_projection, lift_snd] at he
  simp only [Category.assoc, lift_snd, lift_fst_assoc, fiberVertex₀,
    pullback.lift_fst_assoc] at he
  have hv := congrArg (fun f : flat.obj point ⟶ parameter ↦
    (SSet.yonedaEquiv f.hom : interval _⦋0⦌) 0) he
  exact absurd hv (by decide)

end HigherToposTheory.MarkedSSet
