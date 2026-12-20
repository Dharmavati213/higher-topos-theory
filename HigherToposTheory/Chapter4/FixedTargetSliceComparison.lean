module

public import HigherToposTheory.Chapter4.FatOvercategory
public import LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# Slices as fibers of arrow target evaluation

The proof of [HTT Lemma 6.1.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=563)
(April 2017, printed p. 545) uses the category of arrows with a prescribed target. Its
literal simplicial fiber is the fat overcategory. The source evaluation of an arrow agrees
with the projection from that overcategory.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The strict fiber of target evaluation at the vertex `p`. -/
abbrev fixedTargetArrowFiber {C : SSet.{u}} (p : Δ[0] ⟶ C) : SSet.{u} :=
  pullback (arrowEndpoint C 1) p

private def pointFactorIso (T : SSet.{u}) : T ⊗ (Δ[0] : SSet.{u}) ≅ T where
  hom := fst _ _
  inv := lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := lift_fst _ _

private def targetCylinderIso (T : SSet.{u}) :
    (T ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1] ≅ (Δ[1] : SSet.{u}) ⊗ T :=
  (tensorRight (Δ[1] : SSet.{u})).mapIso (pointFactorIso T) ≪≫ β_ T Δ[1]

private theorem targetCylinderIso_hom_naturality {T U : SSet.{u}} (f : T ⟶ U) :
    ((f ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[1]) ≫ (targetCylinderIso U).hom =
      ((targetCylinderIso T).hom ≫ (Δ[1] : SSet.{u}) ◁ f) := by
  change ((f ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[1]) ≫
    ((fst U Δ[0] ▷ Δ[1]) ≫ (β_ U Δ[1]).hom) =
      ((fst T Δ[0] ▷ Δ[1]) ≫ (β_ T Δ[1]).hom) ≫ Δ[1] ◁ f
  rw [← Category.assoc, ← comp_whiskerRight, tensorHom_fst, comp_whiskerRight, Category.assoc,
    Category.assoc]
  rw [BraidedCategory.braiding_naturality_left]

@[reassoc]
private theorem ι₀_targetCylinderIso_hom (T : SSet.{u}) :
    SSet.ι₀ ≫ (targetCylinderIso T).hom = fst _ _ ≫ leftCylinderEndpoint 0 T := by
  change SSet.ι₀ ≫ ((fst T (Δ[0] : SSet.{u}) ▷ Δ[1]) ≫ (β_ T Δ[1]).hom) = _
  rw [SSet.ι₀_comp_assoc, ι₀_braiding_eq_leftCylinderEndpoint]

@[reassoc]
private theorem ι₁_targetCylinderIso_hom (T : SSet.{u}) :
    SSet.ι₁ ≫ (targetCylinderIso T).hom = fst _ _ ≫ leftCylinderEndpoint 1 T := by
  change SSet.ι₁ ≫ ((fst T (Δ[0] : SSet.{u}) ▷ Δ[1]) ≫ (β_ T Δ[1]).hom) = _
  rw [SSet.ι₁_comp_assoc, ι₁_braiding_eq_leftCylinderEndpoint]

@[reassoc]
private theorem leftCylinderEndpoint_zero_inv (T : SSet.{u}) :
    leftCylinderEndpoint 0 T ≫ (targetCylinderIso T).inv ≫ fatJoinCylinder T Δ[0] =
      fatJoinInl T Δ[0] := by
  rw [← (pointFactorIso T).inv_hom_id_assoc (leftCylinderEndpoint 0 T),
    Category.assoc, Category.assoc]
  change (pointFactorIso T).inv ≫ fst T Δ[0] ≫ leftCylinderEndpoint 0 T ≫
    (targetCylinderIso T).inv ≫ fatJoinCylinder T Δ[0] = _
  rw [← ι₀_targetCylinderIso_hom_assoc, Iso.hom_inv_id_assoc, ι₀_fatJoinCylinder]
  exact (pointFactorIso T).inv_hom_id_assoc _

@[reassoc]
private theorem leftCylinderEndpoint_one_inv (T : SSet.{u}) :
    leftCylinderEndpoint 1 T ≫ (targetCylinderIso T).inv ≫ fatJoinCylinder T Δ[0] =
      stdSimplex.isTerminalObj₀.from T ≫ fatJoinInr T Δ[0] := by
  rw [← (pointFactorIso T).inv_hom_id_assoc (leftCylinderEndpoint 1 T),
    Category.assoc, Category.assoc]
  change (pointFactorIso T).inv ≫ fst T Δ[0] ≫ leftCylinderEndpoint 1 T ≫
    (targetCylinderIso T).inv ≫ fatJoinCylinder T Δ[0] = _
  rw [← ι₁_targetCylinderIso_hom_assoc, Iso.hom_inv_id_assoc,
    ι₁_fatJoinCylinder, ← Category.assoc]
  exact congrArg (· ≫ fatJoinInr T Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private def targetCylinderEquiv {T C : SSet.{u}} (p : Δ[0] ⟶ C) :
    {g : fatJoin T Δ[0] ⟶ C // fatJoinInr T Δ[0] ≫ g = p} ≃
      {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ C //
        leftCylinderEndpoint 1 T ≫ f = stdSimplex.isTerminalObj₀.from T ≫ p} where
  toFun g := ⟨(targetCylinderIso T).inv ≫ fatJoinCylinder T Δ[0] ≫ g.val, by
    rw [leftCylinderEndpoint_one_inv_assoc, g.property]⟩
  invFun f := ⟨fatJoin.desc (leftCylinderEndpoint 0 T ≫ f.val)
      ((targetCylinderIso T).hom ≫ f.val) p (by simp [ι₀_targetCylinderIso_hom_assoc]) (by
        rw [ι₁_targetCylinderIso_hom_assoc, f.property, ← Category.assoc]
        congr 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
  left_inv g := by
    apply Subtype.ext
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, leftCylinderEndpoint_zero_inv_assoc]
    · rw [fatJoin.cylinder_desc, Iso.hom_inv_id_assoc]
    · rw [fatJoin.inr_desc, g.property]
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [fatJoin.cylinder_desc, Iso.inv_hom_id_assoc]

private def targetFiberHomEquiv {T C : SSet.{u}} (p : Δ[0] ⟶ C) :
    {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ C //
        leftCylinderEndpoint 1 T ≫ f = stdSimplex.isTerminalObj₀.from T ≫ p} ≃
    (T ⟶ fixedTargetArrowFiber p) where
  toFun f := pullback.lift (curry f.val) (stdSimplex.isTerminalObj₀.from T)
    ((curry_arrowEndpoint 1 f.val).trans f.property)
  invFun g := ⟨uncurry (g ≫ pullback.fst (arrowEndpoint C 1) p), by
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (g ≫ pullback.snd (arrowEndpoint C 1) p) _]⟩
  left_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, uncurry_curry]
  right_inv g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def fixedTargetFatHomEquiv {C : SSet.{u}} (p : Δ[0] ⟶ C) (T : SSet.{u}) :
    (T ⟶ fatOvercategory p) ≃ (T ⟶ fixedTargetArrowFiber p) :=
  ((fatOvercategoryHomEquiv p T).trans (targetCylinderEquiv p)).trans (targetFiberHomEquiv p)

private theorem fixedTargetFatHomEquiv_natural {T U C : SSet.{u}} (p : Δ[0] ⟶ C)
    (f : T ⟶ U) (g : U ⟶ fatOvercategory p) :
    fixedTargetFatHomEquiv p T (f ≫ g) = f ≫ fixedTargetFatHomEquiv p U g := by
  have h : (targetCylinderIso T).inv ≫ ((f ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[1]) =
      ((Δ[1] : SSet.{u}) ◁ f) ≫ (targetCylinderIso U).inv := by
    rw [(targetCylinderIso T).inv_comp_eq, ← Category.assoc,
      ← targetCylinderIso_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc]
    simp only [fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv, Equiv.coe_fn_mk,
      pullback.lift_fst, ← curry_natural_left]
    congr 1
    simp only [targetCylinderEquiv, Equiv.coe_fn_mk, fatOvercategoryHomEquiv_naturality,
      fatJoin.cylinder_map_assoc]
    simpa only [Category.assoc] using
      congrArg (· ≫ fatJoinCylinder U Δ[0] ≫ (fatOvercategoryHomEquiv p U g).val) h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The fat overcategory is the literal strict fiber of target evaluation. -/
def fatOvercategoryFixedTargetIso {C : SSet.{u}} (p : Δ[0] ⟶ C) :
    fatOvercategory p ≅ fixedTargetArrowFiber p :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦ (fixedTargetFatHomEquiv p T.unop).toIso) (fun f ↦ by
      ext g
      exact fixedTargetFatHomEquiv_natural p f.unop g))

/-- The source of the corresponding arrow is the projection of the fat overcategory. -/
@[reassoc]
theorem fatOvercategoryFixedTargetIso_hom_source {C : SSet.{u}} (p : Δ[0] ⟶ C) :
    (fatOvercategoryFixedTargetIso p).hom ≫ pullback.fst (arrowEndpoint C 1) p ≫ arrowEndpoint C 0 =
      fatOvercategoryProjection p := by
  change fixedTargetFatHomEquiv p _ (𝟙 _) ≫ _ = _
  simp only [fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv, Equiv.coe_fn_mk,
    pullback.lift_fst_assoc, curry_arrowEndpoint, targetCylinderEquiv]
  rw [leftCylinderEndpoint_zero_inv_assoc]
  exact (fatOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans (Category.id_comp _)

/-- Explicit uncurried formula for composing a fat-overcategory map with
`fatOvercategoryFixedTargetIso p` and projecting to the arrow simplicial set. -/
theorem fatOvercategoryFixedTargetIso_hom_fst {T C : SSet.{u}} (p : Δ[0] ⟶ C)
    (g : T ⟶ fatOvercategory p) :
    uncurry (g ≫ (fatOvercategoryFixedTargetIso p).hom ≫ pullback.fst (arrowEndpoint C 1) p) =
      lift (lift (snd (Δ[1] : SSet.{u}) T) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) T) ≫
        fatJoinCylinder T Δ[0] ≫ (fatOvercategoryHomEquiv p T g).val := by
  have h1 : g ≫ (fatOvercategoryFixedTargetIso p).hom = fixedTargetFatHomEquiv p T g := by
    have hNat := fixedTargetFatHomEquiv_natural p g (𝟙 (fatOvercategory p))
    rw [Category.comp_id] at hNat
    exact hNat.symm
  rw [← Category.assoc, h1]
  simp only [fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv, targetCylinderEquiv,
    Equiv.coe_fn_mk, pullback.lift_fst, uncurry_curry]
  congr 1

/-- The join-model slice maps to the strict fiber through the actual fat-join comparison. -/
def overcategoryToFixedTargetArrowFiber {C : SSet.{u}} (p : Δ[0] ⟶ C) :
    simplicialOvercategory p ⟶ fixedTargetArrowFiber p :=
  fatOvercategoryComparison p ≫ (fatOvercategoryFixedTargetIso p).hom

/-- The join-model comparison lies over `C` by evaluation at the source. -/
@[reassoc]
theorem overcategoryToFixedTargetArrowFiber_source {C : SSet.{u}} (p : Δ[0] ⟶ C) :
    overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (arrowEndpoint C 1) p ≫ arrowEndpoint C 0 =
      simplicialOvercategoryProjection p := by
  rw [overcategoryToFixedTargetArrowFiber, Category.assoc,
    fatOvercategoryFixedTargetIso_hom_source, fatOvercategoryComparison_projection]

/-- For a quasicategory, the join-model comparison with the strict arrow fiber is a
categorical equivalence. -/
theorem categoricalEquivalences_overcategoryToFixedTargetArrowFiber {C : SSet.{u}}
    [C.Quasicategory] (p : Δ[0] ⟶ C) :
    SSet.categoricalEquivalences (overcategoryToFixedTargetArrowFiber p) :=
  SSet.categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatOvercategoryComparison p)
    (SSet.categoricalEquivalences.of_isIso _)

end

end HigherToposTheory
