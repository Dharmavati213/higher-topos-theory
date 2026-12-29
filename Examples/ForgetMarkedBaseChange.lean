module

import HigherToposTheory.Chapter3.ForgetMarkedBaseChange

open CategoryTheory Limits CartesianMonoidalCategory SSet
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.MarkedSSet

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev vertex₀ : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
private abbrev vertex₁ : point ⟶ interval := stdSimplex.δ (0 : Fin 2)
private abbrev parameter := flat.obj interval
private noncomputable abbrev bundle : MarkedSSetOver interval :=
  Over.mk (fst parameter parameter ≫ flatToSharp.app interval)

private noncomputable def reset : bundle ⟶ bundle :=
  Over.homMk (lift (fst parameter parameter) (fst parameter parameter)) (by
    change lift _ _ ≫ fst parameter parameter ≫ flatToSharp.app interval = _
    rw [lift_fst_assoc]
    rfl)

private noncomputable abbrev fiber := (Over.pullback (sharp.map vertex₀)).obj bundle
private noncomputable abbrev markedReset : fiber.left ⟶ fiber.left :=
  ((Over.pullback (sharp.map vertex₀)).map reset).left
private noncomputable abbrev plainReset : pullback bundle.hom.hom vertex₀ ⟶
    pullback bundle.hom.hom vertex₀ :=
  ((Over.pullback vertex₀).map ((Over.post forget).map reset)).left
private noncomputable abbrev compare : fiber.left.obj ⟶ pullback bundle.hom.hom vertex₀ :=
  ((forgetBaseChangeIso vertex₀).hom.app bundle).left

-- The comparison preserves both coordinates of the strict fiber and transports
-- the marked reset map to the ordinary reset map.
example :
    compare ≫ pullback.fst bundle.hom.hom vertex₀ = (pullback.fst bundle.hom (sharp.map vertex₀)).hom ∧
    compare ≫ pullback.snd bundle.hom.hom vertex₀ = (pullback.snd bundle.hom (sharp.map vertex₀)).hom ∧
    markedReset.hom ≫ compare = compare ≫ plainReset := by
  exact ⟨forgetBaseChangeIso_hom_fst vertex₀ bundle, forgetBaseChangeIso_hom_snd vertex₀ bundle,
    congrArg Over.Hom.left ((forgetBaseChangeIso vertex₀).hom.naturality reset)⟩

private noncomputable def witness : flat.obj point ⟶ fiber.left :=
  pullback.lift (lift (flat.map vertex₀) (flat.map vertex₁)) (flatToSharp.app point) (by
    change lift _ _ ≫ fst parameter parameter ≫ flatToSharp.app interval =
      flatToSharp.app point ≫ sharp.map vertex₀
    rw [lift_fst_assoc, flatToSharp.naturality])

-- In the fiber over zero, reset takes the point with second coordinate one
-- to the point with second coordinate zero.
example : markedReset ≠ 𝟙 fiber.left := by
  intro h
  let q : fiber.left ⟶ bundle.left := pullback.fst bundle.hom (sharp.map vertex₀)
  have hq : markedReset ≫ q = q ≫ reset.left := pullback.lift_fst _ _ _
  have hw : witness ≫ q = lift (flat.map vertex₀) (flat.map vertex₁) := pullback.lift_fst _ _ _
  have hr : reset.left ≫ snd parameter parameter = fst parameter parameter := lift_snd _ _
  have he := congrArg (fun f : fiber.left ⟶ fiber.left ↦
    witness ≫ (f ≫ q) ≫ snd parameter parameter) h
  rw [hq, Category.id_comp, Category.assoc q reset.left, hr,
    ← Category.assoc witness q, ← Category.assoc witness q, hw, lift_fst, lift_snd] at he
  have hv := congrArg (fun f : flat.obj point ⟶ parameter ↦
    (SSet.yonedaEquiv f.hom : interval _⦋0⦌) 0) he
  exact absurd hv (by decide)

end HigherToposTheory.MarkedSSet
