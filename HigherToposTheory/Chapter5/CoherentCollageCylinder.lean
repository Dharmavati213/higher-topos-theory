module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct
import all HigherToposTheory.Chapter2.OrdinalStraightening
import HigherToposTheory.Chapter4.NecklaceColimit
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Coherent-nerve cylinders of simplicial enriched collages

Applying the coherent nerve to the identity-collage map gives the cylinder
used in the proof of HTT Corollary 5.2.4.5.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd toUnit)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Bundle the existing simplicially enriched collage. -/
abbrev simplicialCollage {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (SimplicialEnrichedCollage F)

/-- The thickened standard interval used by the identity collage. -/
abbrev enrichedCollageInterval := cosimplicialThickening.{u}.obj ⦋1⦌
private abbrev O := discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 2)))
local notation "N" => simplicialNerveFunctor
private abbrev intervalToOrdinal : enrichedCollageInterval.{u} ⟶ O.{u} :=
  thickeningToOrdinal (ULift.{u} (Fin 2))

private theorem isIso_intervalToOrdinal : IsIso intervalToOrdinal.{u} := by
  let T := intervalToOrdinal.{u}
  let : ∀ a b : enrichedCollageInterval.{u}, IsIso (T.map a b) := fun a b ↦ by
    by_cases hab : a.as ≤ b.as
    · have hA : IsTerminal (a ⟶[SSet.{u}] b) :=
        IsTerminal.ofUniqueHom
          (fun X ↦ toUnit X ≫ SimplicialThickening.pathVertex hab)
          (fun _ _ ↦ SimplicialEnrichedCollage.interval_hom_ext _ _)
      have hB : (show ULift.{u} (Fin 2) from T.obj a) ≤ T.obj b := by
        exact (thickeningToOrdinal_obj _ a).symm ▸ (thickeningToOrdinal_obj _ b).symm ▸ hab
      exact isIso_of_isTerminal hA (discreteOrdinalHomTerminal hB) _
    · have hA := simplicialThickening_isInitial_of_lt a b (lt_of_not_ge hab)
      have hB : (show ULift.{u} (Fin 2) from T.obj b) < T.obj a := by
        exact (thickeningToOrdinal_obj _ b).symm ▸ (thickeningToOrdinal_obj _ a).symm ▸ lt_of_not_ge hab
      exact isIso_of_isInitial hA (discreteOrdinalHomInitial hB) _
  refine isIso_of_bijective_obj T ⟨?_, ?_⟩
  · intro a b h
    have hab : a.as = b.as :=
      (thickeningToOrdinal_obj _ a).symm.trans (h.trans (thickeningToOrdinal_obj _ b))
    cases a
    cases b
    congr
  · intro i
    exact ⟨⟨i⟩, thickeningToOrdinal_obj _ _⟩

/-- The coherent nerve of the thickened interval is the standard one-simplex. -/
def enrichedIntervalNerveIso : (N).obj enrichedCollageInterval.{u} ≅ (Δ[1] : SSet.{u}) :=
  letI : IsIso intervalToOrdinal.{u} := isIso_intervalToOrdinal
  (N).mapIso (asIso intervalToOrdinal.{u}) ≪≫ discreteOrdinalNerveIso _ ≪≫ (stdSimplex.isoNerve 1).symm

/-- Projection from the enriched identity collage onto either copy of its object. -/
abbrev identityCollageCategoryProjection (C : SmallSimplicialCategory.{u}) :
    simplicialCollage (𝟙 C) ⟶ C :=
  SimplicialEnrichedCollage.identityCollageFst C

/-- Projection from the enriched identity collage to its interval coordinate. -/
abbrev identityCollageIntervalProjection (C : SmallSimplicialCategory.{u}) :
    simplicialCollage (𝟙 C) ⟶ enrichedCollageInterval.{u} :=
  SimplicialEnrichedCollage.identityCollageSnd C

private def identityCollageIsProduct (C : SmallSimplicialCategory.{u}) :
    IsLimit (BinaryFan.mk (identityCollageCategoryProjection C) (identityCollageIntervalProjection C)) := by
  let fork {X : SmallSimplicialCategory.{u}} (a : X ⟶ C) (b : X ⟶ enrichedCollageInterval.{u}) :=
    SimplicialEnrichedCollage.existsUnique_identityCollageProduct C a b
  exact BinaryFan.IsLimit.mk _
    (fun a b ↦ (fork a b).exists.choose)
    (fun a b ↦ (fork a b).exists.choose_spec.1)
    (fun a b ↦ (fork a b).exists.choose_spec.2)
    (fun a b e ha hb ↦ (fork a b).unique ⟨ha, hb⟩ (fork a b).exists.choose_spec)

private def nerveIdentityCollageIsProduct (C : SmallSimplicialCategory.{u}) :
    IsLimit (BinaryFan.mk ((N).map (identityCollageCategoryProjection C)) ((N).map (identityCollageIntervalProjection C))) :=
  letI : PreservesLimits N := coherentRealizationAdjunction.rightAdjoint_preservesLimits
  mapIsLimitOfPreservesOfIsLimit N _ _ (identityCollageIsProduct C)

/-- The coherent nerve of the identity collage has the actual two cylinder projections. -/
def coherentIdentityCollageIso (C : SmallSimplicialCategory.{u}) :
    (N).obj (simplicialCollage (𝟙 C)) ≅ (N).obj C ⊗ (Δ[1] : SSet.{u}) :=
  (nerveIdentityCollageIsProduct C).conePointUniqueUpToIso
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct ((N).obj C) ((N).obj enrichedCollageInterval.{u})) ≪≫
      (Iso.refl _ ⊗ᵢ enrichedIntervalNerveIso)

private abbrev collageMap {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    simplicialCollage (𝟙 C) ⟶ simplicialCollage F :=
  SimplicialEnrichedCollage.identityCollageMap F

/-- Apply the coherent nerve of the enriched collage map to its product cylinder. -/
def coherentCollageCylinder {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    (N).obj C ⊗ (Δ[1] : SSet.{u}) ⟶ (N).obj (simplicialCollage F) :=
  (coherentIdentityCollageIso C).inv ≫ (N).map (collageMap F)

@[reassoc (attr := simp)]
theorem coherentIdentityCollageIso_hom_fst (C : SmallSimplicialCategory.{u}) :
    (coherentIdentityCollageIso C).hom ≫ fst _ _ = (N).map (identityCollageCategoryProjection C) := by
  unfold coherentIdentityCollageIso
  simp only [Iso.trans_hom, tensorIso_hom, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
    Iso.refl_hom, Category.comp_id]
  exact (nerveIdentityCollageIsProduct C).conePointUniqueUpToIso_hom_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) ⟨.left⟩

@[reassoc (attr := simp)]
theorem coherentIdentityCollageIso_hom_snd (C : SmallSimplicialCategory.{u}) :
    (coherentIdentityCollageIso C).hom ≫ snd _ _ =
      (N).map (identityCollageIntervalProjection C) ≫ enrichedIntervalNerveIso.hom := by
  unfold coherentIdentityCollageIso
  simp only [Iso.trans_hom, tensorIso_hom, Category.assoc, CartesianMonoidalCategory.tensorHom_snd]
  exact (nerveIdentityCollageIsProduct C).conePointUniqueUpToIso_hom_comp_assoc
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) ⟨.right⟩ _

private theorem intervalMap_ext {X : SSet.{u}} {f g : X ⟶ (Δ[1] : SSet.{u})}
    (h : f.app (op ⦋0⦌) = g.app (op ⦋0⦌)) : f = g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.objEquiv.injective
  ext : 1
  apply OrderHom.ext
  funext j
  let v := SimplexCategory.const ⦋0⦌ n.unop j
  have hf := congrArg (fun k ↦ stdSimplex.obj₀Equiv (k x)) (f.naturality v.op)
  have hg := congrArg (fun k ↦ stdSimplex.obj₀Equiv (k x)) (g.naturality v.op)
  rw [h] at hf
  exact hf.symm.trans hg

private theorem enrichedIntervalNerveIso_vertex
    (x : ((N).obj enrichedCollageInterval.{u}) _⦋0⦌) :
    enrichedIntervalNerveIso.hom.app (op ⦋0⦌) x =
      stdSimplex.obj₀Equiv.symm (coherentNerveVertexEquiv enrichedCollageInterval.{u} x).as.down := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  change ((((discreteOrdinalNerveIso (ULift.{u} (Fin 2))).hom.app (op ⦋0⦌))
    (((N).map intervalToOrdinal.{u}).app (op ⦋0⦌) x)).obj 0).down = _
  change (show ULift.{u} (Fin 2) from intervalToOrdinal.obj (x.obj ⟨⟨0⟩⟩)).down = _
  exact congrArg ULift.down (thickeningToOrdinal_obj _ _)

private theorem map_const_interval {C : SmallSimplicialCategory.{u}} (F : C ⟶ enrichedCollageInterval.{u})
    (i : Fin 2) (h : ∀ c, (F.obj c).as.down = i) :
    (N).map F ≫ enrichedIntervalNerveIso.hom = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro x
  change enrichedIntervalNerveIso.hom.app (op ⦋0⦌) (((N).map F).app (op ⦋0⦌) x) =
    stdSimplex.obj₀Equiv.symm i
  rw [enrichedIntervalNerveIso_vertex, coherentNerveVertexEquiv_naturality, h]

/-- The inclusion into the specified end of the ordinary simplicial cylinder. -/
def coherentCylinderEndpoint (X : SSet.{u}) (i : Fin 2) : X ⟶ X ⊗ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentSourceInclusion_comp_product (C : SmallSimplicialCategory.{u}) :
    (N).map (SimplicialEnrichedCollage.sourceInclusion (𝟙 C)) ≫ (coherentIdentityCollageIso C).hom =
      coherentCylinderEndpoint ((N).obj C) 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, coherentIdentityCollageIso_hom_fst, ← (N).map_comp,
      coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst]
    rfl
  · rw [Category.assoc, coherentIdentityCollageIso_hom_snd, ← (N).map_comp_assoc,
      coherentCylinderEndpoint, CartesianMonoidalCategory.lift_snd]
    exact map_const_interval _ 0 (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentTargetInclusion_comp_product (C : SmallSimplicialCategory.{u}) :
    (N).map (SimplicialEnrichedCollage.targetInclusion (𝟙 C)) ≫ (coherentIdentityCollageIso C).hom =
      coherentCylinderEndpoint ((N).obj C) 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, coherentIdentityCollageIso_hom_fst, ← (N).map_comp,
      coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst]
    rfl
  · rw [Category.assoc, coherentIdentityCollageIso_hom_snd, ← (N).map_comp_assoc,
      coherentCylinderEndpoint, CartesianMonoidalCategory.lift_snd]
    exact map_const_interval _ 1 (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The initial cylinder endpoint is the source inclusion. -/
theorem coherentCollageCylinder_source {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    coherentCylinderEndpoint ((N).obj C) 0 ≫ coherentCollageCylinder F =
      (N).map (SimplicialEnrichedCollage.sourceInclusion F) := by
  rw [← coherentSourceInclusion_comp_product, coherentCollageCylinder, Category.assoc,
    Iso.hom_inv_id_assoc, ← (N).map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The final cylinder endpoint is the original enriched functor followed by target inclusion. -/
theorem coherentCollageCylinder_target {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    coherentCylinderEndpoint ((N).obj C) 1 ≫ coherentCollageCylinder F =
      (N).map F ≫ (N).map (SimplicialEnrichedCollage.targetInclusion F) := by
  rw [← coherentTargetInclusion_comp_product, coherentCollageCylinder, Category.assoc,
    Iso.hom_inv_id_assoc, ← (N).map_comp, ← (N).map_comp]
  exact congrArg (N).map (SimplicialEnrichedCollage.targetInclusion_comp_identityCollageMap F)

/-- The nerve edge of the native mixed arrow in the collage. -/
def coherentCollageBridge {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (c : C) :
    CoherentNerveEdge (C := simplicialCollage F)
      (SimplicialEnrichedCollage.source F c) (SimplicialEnrichedCollage.target F (F.obj c)) :=
  (coherentNerveEdgeEquiv _ _).symm
    (SSet.unitHomEquiv _ (SimplicialEnrichedCollage.mixedEdge F c))

/-- The bridge evaluates on the thickened interval path to the native mixed point. -/
@[simp]
theorem coherentNerveEdgeEquiv_coherentCollageBridge {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (c : C) :
    coherentNerveEdgeEquiv _ _ (coherentCollageBridge F c) =
      SSet.unitHomEquiv _ (SimplicialEnrichedCollage.mixedEdge F c) :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveEdgeEquiv_const {C : SmallSimplicialCategory.{u}}
    (v : ((N).obj C) _⦋0⦌) {c : C}
    (hc : v.obj ⟨⟨0⟩⟩ = c) (f : CoherentNerveEdge c c) (hf : f.val = SSet.const v) :
    coherentNerveEdgeEquiv _ _ f = SSet.unitHomEquiv _ (eId SSet.{u} c) := by
  subst c
  obtain ⟨f, h⟩ := f
  dsimp at hf
  subst f
  rw [coherentNerveEdgeEquiv_apply]
  congr 1
  unfold RightMappingComparison.homMap
  change coherentIntervalPathIso.hom ≫
    (((cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).comp SSet.{u} v).map
      _ _ ≫ eqToHom _) = _
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, ← Category.assoc]
  have h : coherentIntervalPathIso.hom ≫
      (cosimplicialThickening.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).map _ _ =
        eId SSet.{u} (SimplicialThickening.mk (ULift.up 0)) := by
    let z : ULift.{u} (Fin 1) := ⟨0⟩
    let : Subsingleton (SimplicialThickening.Path z z) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun k hk ↦ by
        rw [Subsingleton.elim k z] at hk
        exact (lt_irrefl z hk).elim
    exact SimplicialThickening.hom_ext_of_subsingleton (i := ⟨z⟩) (j := ⟨z⟩) _ _
  rw [h]
  exact v.map_id ⟨⟨0⟩⟩

private theorem unitHomEquiv_comp {A B : SSet.{u}} (a : 𝟙_ SSet.{u} ⟶ A) (g : A ⟶ B) :
    SSet.unitHomEquiv _ (a ≫ g) = g.app (op ⦋0⦌) (SSet.unitHomEquiv _ a) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coherentIdentityBridge_fst (C : SmallSimplicialCategory.{u}) (c : C) :
    (coherentCollageBridge (𝟙 C) c).val ≫ (N).map (identityCollageCategoryProjection C) =
      SSet.const ((coherentNerveVertexEquiv C).symm c) := by
  let v := (coherentNerveVertexEquiv C).symm c
  have hv : v.obj ⟨⟨0⟩⟩ = c :=
    (coherentNerveVertexEquiv_eval v).symm.trans (Equiv.apply_symm_apply _ _)
  let e : CoherentNerveEdge c c :=
    ⟨SSet.const v, by simp [SSet.yonedaEquiv_const, v]⟩
  let b := (coherentCollageBridge (𝟙 C) c).map (identityCollageCategoryProjection C)
  change b.val = e.val
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv c c).injective
  change coherentNerveEdgeEquiv _ _ b = coherentNerveEdgeEquiv c c e
  dsimp only [b]
  rw [coherentNerveEdgeEquiv_const v hv e rfl, coherentNerveEdgeEquiv_naturality]
  change ((identityCollageCategoryProjection C).map _ _).app (op ⦋0⦌)
    ((coherentNerveEdgeEquiv _ _) ((coherentNerveEdgeEquiv _ _).symm
      (SSet.unitHomEquiv _ (SimplicialEnrichedCollage.mixedEdge (𝟙 C) c)))) = _
  rw [Equiv.apply_symm_apply, ← unitHomEquiv_comp]
  exact congrArg (SSet.unitHomEquiv _)
    (SimplicialEnrichedCollage.mixedEdge_identityCollageProjections C c).1

private theorem yonedaEquiv_vertex {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ f) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coherentIdentityBridge_snd (C : SmallSimplicialCategory.{u}) (c : C) :
    (coherentCollageBridge (𝟙 C) c).val ≫ (N).map (identityCollageIntervalProjection C) ≫
      enrichedIntervalNerveIso.hom = 𝟙 _ := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  let e := (coherentCollageBridge (𝟙 C) c).map (identityCollageIntervalProjection C)
  change enrichedIntervalNerveIso.hom.app (op ⦋0⦌) (e.val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
    stdSimplex.obj₀Equiv.symm i
  rw [enrichedIntervalNerveIso_vertex, ← yonedaEquiv_vertex]
  have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  fin_cases i
  · change stdSimplex.obj₀Equiv.symm
      (coherentNerveVertexEquiv _ (SSet.yonedaEquiv
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ e.val))).as.down =
      stdSimplex.obj₀Equiv.symm (0 : Fin 2)
    rw [h0, e.property.1]
    rfl
  · change stdSimplex.obj₀Equiv.symm
      (coherentNerveVertexEquiv _ (SSet.yonedaEquiv
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e.val))).as.down =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2)
    rw [h1, e.property.2]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The vertical simplex over each vertex is the native mixed edge of the collage. -/
theorem coherentCollageCylinder_vertical {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (c : C) :
    CartesianMonoidalCategory.lift (SSet.const ((coherentNerveVertexEquiv C).symm c))
      (𝟙 (Δ[1] : SSet.{u})) ≫ coherentCollageCylinder F = (coherentCollageBridge F c).val := by
  have hproduct : (coherentCollageBridge (𝟙 C) c).val ≫ (coherentIdentityCollageIso C).hom =
      CartesianMonoidalCategory.lift (SSet.const ((coherentNerveVertexEquiv C).symm c)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, coherentIdentityCollageIso_hom_fst, CartesianMonoidalCategory.lift_fst]
      exact coherentIdentityBridge_fst C c
    · rw [Category.assoc, coherentIdentityCollageIso_hom_snd, CartesianMonoidalCategory.lift_snd]
      exact coherentIdentityBridge_snd C c
  rw [← hproduct, coherentCollageCylinder, Category.assoc, Iso.hom_inv_id_assoc]
  change ((coherentCollageBridge (𝟙 C) c).map (collageMap F)).val = (coherentCollageBridge F c).val
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeEquiv_naturality]
  unfold coherentCollageBridge
  rw [Equiv.apply_symm_apply]
  change _ = (coherentNerveEdgeEquiv (C := simplicialCollage F) (SimplicialEnrichedCollage.source F c)
    (SimplicialEnrichedCollage.target F (F.obj c))) ((coherentNerveEdgeEquiv _ _).symm _)
  rw [Equiv.apply_symm_apply, ← unitHomEquiv_comp]
  exact congrArg (SSet.unitHomEquiv _) (SimplicialEnrichedCollage.mixedEdge_identityCollageMap F c)

end

end HigherToposTheory
