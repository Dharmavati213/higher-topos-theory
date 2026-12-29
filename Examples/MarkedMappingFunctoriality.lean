module

import HigherToposTheory.Chapter3.MarkedMappingFunctoriality

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped MonoidalCategory Simplicial

namespace HigherToposTheory.MarkedSSet

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev parameter := flat.obj interval
private noncomputable abbrev box := parameter ⊗ parameter
private abbrev line : MarkedSSetOver interval := Over.mk (flatToSharp.app interval)
private noncomputable abbrev bundle : MarkedSSetOver interval :=
  Over.mk (fst parameter parameter ≫ flatToSharp.app interval)

private noncomputable def project : bundle ⟶ line :=
  Over.homMk (fst parameter parameter) rfl

private noncomputable def diagonal : line ⟶ bundle :=
  Over.homMk (lift (𝟙 parameter) (𝟙 parameter)) (by
    change lift _ _ ≫ fst parameter parameter ≫ flatToSharp.app interval = _
    rw [lift_fst_assoc]
    exact Category.id_comp _)

private noncomputable def identityFamily : parameter ⟶ markedMapOver bundle bundle :=
  (markedMapOverEquiv bundle bundle parameter).symm ⟨fst box parameter, rfl⟩

-- On the identity family, either action of the composite resets the fiber
-- coordinate to the base coordinate of the input.
example :
    (markedMapOverEquiv bundle bundle parameter
      (identityFamily ≫ markedMapOverPostcomp bundle project ≫
        markedMapOverPostcomp bundle diagonal)).1 ≫ snd parameter parameter =
      fst box parameter ≫ fst parameter parameter ∧
    (markedMapOverEquiv bundle bundle parameter
      (identityFamily ≫ markedMapOverPrecomp diagonal bundle ≫
        markedMapOverPrecomp project bundle)).1 ≫ snd parameter parameter =
      fst box parameter ≫ fst parameter parameter := by
  constructor
  · rw [← markedMapOverPostcomp_comp, markedMapOverEquiv_comp_postcomp, identityFamily,
      Equiv.apply_symm_apply]
    change (fst box parameter ≫ (fst parameter parameter ≫ lift (𝟙 parameter) (𝟙 parameter))) ≫
      snd parameter parameter = _
    simp only [Category.assoc, lift_snd, Category.comp_id]
  · rw [← markedMapOverPrecomp_comp, markedMapOverEquiv_comp_precomp, identityFamily,
      Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).trans (by
      change ((fst parameter parameter ≫ lift (𝟙 parameter) (𝟙 parameter)) ▷ parameter) ≫
        fst box parameter ≫ snd parameter parameter = _
      simp only [whiskerRight_fst_assoc, Category.assoc, lift_snd, Category.comp_id])

-- The endomorphism really changes a fiber vertex above zero.
example : project ≫ diagonal ≠ 𝟙 bundle := by
  intro h
  let point := (Δ[0] : SSet.{0})
  let v₀ : flat.obj point ⟶ parameter := flat.map (stdSimplex.δ (1 : Fin 2))
  let v₁ : flat.obj point ⟶ parameter := flat.map (stdSimplex.δ (0 : Fin 2))
  have he := congrArg (fun f : bundle ⟶ bundle ↦
    lift v₀ v₁ ≫ f.left ≫ snd parameter parameter) h
  change lift v₀ v₁ ≫ (fst parameter parameter ≫ lift (𝟙 parameter) (𝟙 parameter)) ≫
    snd parameter parameter = lift v₀ v₁ ≫ 𝟙 box ≫ snd parameter parameter at he
  simp only [Category.assoc, lift_snd, lift_fst, Category.comp_id, Category.id_comp] at he
  have hv := congrArg (fun f : flat.obj point ⟶ parameter ↦
    (SSet.yonedaEquiv f.hom : interval _⦋0⦌) 0) he
  exact absurd hv (by decide)

end HigherToposTheory.MarkedSSet
