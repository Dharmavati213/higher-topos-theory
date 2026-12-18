module

import HigherToposTheory.Chapter3.MarkedMappingOverPoint
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace HigherToposTheory.MarkedSSet

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev walking := coherentIso.{0}

local instance : interval.Quasicategory := quasicategory_stdSimplex 1
local instance : walking.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))

private noncomputable def family :
    interval ⟶ (flatMapOver (naturalOverPoint walking) (naturalOverPoint interval) : SSet.{0}) :=
  curry (snd walking interval) ≫ (flatMapOverPointIso walking interval).inv

private theorem transpose :
    uncurry (family ≫ (flatMapOverPointIso walking interval).hom) = snd walking interval := by
  rw [family, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry]

-- The actual naturally marked flat mapping space contains the family that
-- varies the constant value of the map from the walking isomorphism.
example :
    uncurry (family ≫ (flatMapOver (naturalOverPoint walking) (naturalOverPoint interval)).ι ≫
      (ihomSubcomplex (naturalOverPoint walking).left (naturalOverPoint interval).left).ι) =
        snd walking interval ∧
    (stdSimplex.δ (0 : Fin 2) : point ⟶ interval) ≫ family ≠
      stdSimplex.δ (1 : Fin 2) ≫ family := by
  refine ⟨?_, ?_⟩
  · rw [← flatMapOverPointIso_hom]
    exact transpose
  · intro h
    have endpoint (v : point ⟶ interval) :
        uncurry ((v ≫ family) ≫ (flatMapOverPointIso walking interval).hom) =
          snd walking point ≫ v := by
      rw [Category.assoc, uncurry_natural_left, transpose, whiskerLeft_snd]
    have he := congrArg (fun a ↦ uncurry (a ≫ (flatMapOverPointIso walking interval).hom)) h
    rw [endpoint, endpoint] at he
    let j : point ⟶ walking ⊗ point := lift (SSet.const coherentIso.x₀) (𝟙 point)
    have hv := congrArg (j ≫ ·) he
    simp only [j, lift_snd_assoc, Category.id_comp] at hv
    have hvertex := congrArg (fun e : point ⟶ interval ↦
      (SSet.yonedaEquiv e : interval _⦋0⦌) 0) hv
    exact absurd hvertex (by decide)

end HigherToposTheory.MarkedSSet
