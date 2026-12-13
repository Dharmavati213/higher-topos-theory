module

public import HigherToposTheory.Chapter1.RealizationProductProbes

/-!
# The realized simplicial interval prism

The actual product comparison identifies the realization of `Δ[1] ⊗ T` with
`I × |T|`. The same homeomorphism gives the endpoint formulas and commutes
with simplicial maps in the second factor.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial
open scoped unitInterval

universe u

namespace HigherToposTheory.RealizedPrism
noncomputable section

private def intervalHomeo : |(Δ[1] : SSet.{u})| ≃ₜ I :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

/-- The two topological interval endpoints, with `true` selecting `1`. -/
@[expose]
def endpoint (right : Bool) : I := if right then 1 else 0

/-- The simplicial vertex realizing to the selected interval endpoint. -/
@[expose]
def endpointInclusion (right : Bool) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  if right then stdSimplex.δ 0 else stdSimplex.δ 1

private def endpointMap (right : Bool) {Y : SSet.{u}} : Y ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ endpointInclusion right

private theorem intervalHomeo_endpointMap {Y : SSet.{u}} (right : Bool) (t : |Y|) :
    intervalHomeo (toTop.map (endpointMap right) t) = endpoint right := by
  have evalInclusion : toTop.map (endpointInclusion.{u} right) ≫ stdSimplex.toTopObjIsoI.hom =
      TopCat.const (X := |(Δ[0] : SSet.{u})|) (ULift.up (endpoint right)) := by
    apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{u}) TopCat.I.{u}).injective
    rw [Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
    change endpointInclusion right ≫ stdSimplex.toSSetObjI = _
    cases right
    · exact stdSimplex.δ_one_toSSetObjI.{u}
    · exact stdSimplex.δ_zero_toSSetObjI.{u}
  unfold endpointMap
  rw [Functor.map_comp]
  change ULift.down ((toTop.map _ ≫ stdSimplex.toTopObjIsoI.hom) (toTop.map _ t)) = _
  rw [evalInclusion]
  rfl

/-- The actual realization product comparison for the prism `Δ[1] ⊗ T`. -/
def homeo (T : SSet.{u}) : |(Δ[1] : SSet.{u}) ⊗ T| ≃ₜ I × |T| := by
  haveI := isIso_prodComparison_stdSimplex_left 1 T
  exact (TopCat.homeoOfIso (asIso (prodComparison toTop (Δ[1] : SSet.{u}) T))).trans
    (intervalHomeo.prodCongr (Homeomorph.refl |T|))

private theorem homeo_apply {T : SSet.{u}} (t : |(Δ[1] : SSet.{u}) ⊗ T|) :
    homeo T t =
      (intervalHomeo (toTop.map (fst (Δ[1] : SSet.{u}) T) t), toTop.map (snd (Δ[1] : SSet.{u}) T) t) :=
  rfl

/-- The second prism coordinate is the realization of the second projection. -/
theorem homeo_snd {T : SSet.{u}} (t : |(Δ[1] : SSet.{u}) ⊗ T|) :
    (homeo T t).2 = toTop.map (snd (Δ[1] : SSet.{u}) T) t := by
  rfl

/-- Insertion of the chosen endpoint with the identity in the second coordinate. -/
def face (T : SSet.{u}) (right : Bool) : T ⟶ Δ[1] ⊗ T :=
  lift (endpointMap right) (𝟙 T)

/-- Projection from an endpoint face recovers the second simplicial factor. -/
@[reassoc (attr := simp)]
theorem face_snd (T : SSet.{u}) (right : Bool) :
    face T right ≫ snd (Δ[1] : SSet.{u}) T = 𝟙 T := by
  rw [face, lift_snd]

/-- Endpoint insertion commutes with a map of the second simplicial factor. -/
@[reassoc]
theorem face_naturality {T U : SSet.{u}} (right : Bool) (f : T ⟶ U) :
    face T right ≫ ((Δ[1] : SSet.{u}) ◁ f) = f ≫ face U right := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [face, endpointMap]
  · simp [Category.assoc, whiskerLeft_snd]

/-- The constant simplex at a chosen endpoint, in any degree. -/
@[expose]
def endpointSimplex (right : Bool) (m : SimplexCategoryᵒᵖ) :
    (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.const 1 (if right then 1 else 0) m

/-- The endpoint face inserts the constant endpoint in each simplicial degree. -/
theorem face_app {T : SSet.{u}} (right : Bool) (m : SimplexCategoryᵒᵖ) (x : T.obj m) :
    dsimp% (face T right).app m x = ⟨endpointSimplex right m, x⟩ := by
  change ((endpointMap right).app m x, x) = _
  refine Prod.ext ?_ rfl
  cases right
  · change (SSet.const _ ≫ stdSimplex.δ (n := 0) 1).app m x = _
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl
  · change (SSet.const _ ≫ stdSimplex.δ (n := 0) 0).app m x = _
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rfl

/-- The lower and upper constant endpoint simplices are distinct in every degree. -/
theorem endpointSimplex_ne (m : SimplexCategoryᵒᵖ) :
    endpointSimplex.{u} false m ≠ endpointSimplex.{u} true m := by
  intro h
  have h' := congrArg (fun y : (Δ[1] : SSet.{u}).obj m =>
    (stdSimplex.objEquiv y).toOrderHom 0) h
  change (0 : Fin 2) = 1 at h'
  exact Fin.zero_ne_one h'

/-- The realized face inserts the corresponding topological endpoint. -/
theorem homeo_face {T : SSet.{u}} (right : Bool) (t : |T|) :
    homeo T (toTop.map (face T right) t) = (endpoint right, t) := by
  rw [homeo_apply]
  change (intervalHomeo ((toTop.map (face T right) ≫ toTop.map (fst _ _)) t),
    (toTop.map (face T right) ≫ toTop.map (snd _ _)) t) = _
  rw [← Functor.map_comp, ← Functor.map_comp, face, lift_fst, lift_snd, toTop.map_id]
  exact Prod.ext (intervalHomeo_endpointMap right t) rfl

/-- Applying a map to the second simplicial factor acts on the second realized factor. -/
theorem homeo_naturality {T U : SSet.{u}} (f : T ⟶ U)
    (t : |(Δ[1] : SSet.{u}) ⊗ T|) :
    homeo U (toTop.map (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ f) t) =
      ((homeo T t).1, toTop.map f (homeo T t).2) := by
  rw [homeo_apply, homeo_apply]
  let i := 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ f
  change (intervalHomeo ((toTop.map i ≫ toTop.map (fst _ _)) t),
    (toTop.map i ≫ toTop.map (snd _ _)) t) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  dsimp only [i]
  rw [tensorHom_fst, tensorHom_snd, Category.comp_id, Functor.map_comp]
  rfl

/-- The standard vertex inclusion, tensored with the identity, inserts the
selected endpoint after projecting away the realized `Δ[0]` factor. -/
theorem homeo_endpointInclusion_whiskerRight {T : SSet.{u}} (right : Bool)
    (z : |(Δ[0] : SSet.{u}) ⊗ T|) :
    homeo T (toTop.map (endpointInclusion right ▷ T) z) =
      (endpoint right, toTop.map (snd (Δ[0] : SSet.{u}) T) z) := by
  have h : endpointInclusion right ▷ T = snd (Δ[0] : SSet.{u}) T ≫ face T right := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, Category.assoc, face, lift_fst, endpointMap,
        ← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [whiskerRight_snd, Category.assoc, face, lift_snd, Category.comp_id]
  rw [h, toTop.map_comp_apply, homeo_face]

end
end HigherToposTheory.RealizedPrism
