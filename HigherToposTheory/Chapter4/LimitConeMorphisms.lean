module

public import HigherToposTheory.Chapter4.LimitSectionNaturality
public import HigherToposTheory.Chapter4.FatJoinProduct
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter4.InfinityColimitComparison
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Lifting maps of diagrams to limiting cones

First move the source cone along an edge of its base diagrams, keeping
its apex fixed. In the fat-join model this is a left fibration lift in
the undercategory of the apex. The final object in the overcategory of
the target then supplies the second cone map over the identity of the
base. The thin/fat comparison transports the composite to ordinary cones
without changing its map of underlying diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

private abbrev endpoint (k : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)

private abbrev cylinderEnd (B : SSet.{u}) (k : Fin 2) : B ⟶ B ⊗ Δ[1] :=
  lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k))

private theorem cylinderEnd_natural {A B : SSet.{u}} (i : A ⟶ B) (k : Fin 2) :
    cylinderEnd A k ≫ (i ▷ Δ[1]) = i ≫ cylinderEnd B k := rfl

private theorem endpoint_curry {B C : SSet.{u}} (F : B ⊗ Δ[1] ⟶ C) (k : Fin 2) :
    endpoint k ≫ curry F = functionSpaceDiagramPoint (cylinderEnd B k ≫ F) := by
  have h := uncurry_functionSpaceDiagramPoint (cylinderEnd B k ≫ F) (Δ[0] : SSet.{u})
  rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, h]
  rfl

private theorem endpoint_zero : endpoint (0 : Fin 2) = SSet.stdSimplex.δ (1 : Fin 2) :=
  SSet.stdSimplex.δ_one_eq_const.symm

private theorem endpoint_one : endpoint (1 : Fin 2) = SSet.stdSimplex.δ (0 : Fin 2) :=
  SSet.stdSimplex.δ_zero_eq_const.symm

/-- A cylinder of diagrams gives an actual edge of the diagram simplicial set. -/
def diagramCylinderEdge {B C : SSet.{u}} {f g : B ⟶ C} (F : B ⊗ Δ[1] ⟶ C)
    (h₀ : SSet.ι₀ ≫ F = f) (h₁ : SSet.ι₁ ≫ F = g) :
    Edge (functionSpaceVertexEquiv B C f) (functionSpaceVertexEquiv B C g) := by
  refine Edge.mk (SSet.yonedaEquiv (curry F)) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← endpoint_zero,
      endpoint_curry]
    change functionSpaceDiagramPoint (SSet.ι₀ ≫ F) = _
    rw [h₀]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← endpoint_one,
      endpoint_curry]
    change functionSpaceDiagramPoint (SSet.ι₁ ≫ F) = _
    rw [h₁]

/-- The class of an actual cylinder with named endpoints. -/
def diagramCylinderHom {B C : SSet.{u}} {f g : B ⟶ C} (F : B ⊗ Δ[1] ⟶ C)
    (h₀ : SSet.ι₀ ≫ F = f) (h₁ : SSet.ι₁ ≫ F = g) :
    diagramHomotopyObject f ⟶ diagramHomotopyObject g :=
  SSet.HomotopyCategory.homMk (diagramCylinderEdge F h₀ h₁)

private theorem homMk_eq_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') (e : Edge x y) (e' : Edge x' y') (h : e.edge = e'.edge) :
    SSet.HomotopyCategory.homMk e = eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫
      SSet.HomotopyCategory.homMk e' ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm) := by
  subst x' y'
  have he : e = e' := by cases e; cases e'; cases h; rfl
  simp [he]

/-- The componentwise identity of diagram objects for a restriction. -/
theorem diagramHomotopyObject_restriction {A B C : SSet.{u}} (i : A ⟶ B) (b : B ⟶ C) :
    (SSet.mapHomotopyCategory ((pre i).app C)).obj (diagramHomotopyObject b) = diagramHomotopyObject (i ≫ b) :=
  congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre i b)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a cylinder of diagrams represents restriction of its actual
class, with the indicated identifications of its endpoint diagrams. -/
theorem diagramCylinderHom_restriction {A B C : SSet.{u}} (i : A ⟶ B) {f g : B ⟶ C}
    (F : B ⊗ Δ[1] ⟶ C) (h₀ : SSet.ι₀ ≫ F = f) (h₁ : SSet.ι₁ ≫ F = g)
    {f' g' : A ⟶ C} (hf : i ≫ f = f') (hg : i ≫ g = g') :
    (SSet.mapHomotopyCategory ((pre i).app C)).map (diagramCylinderHom F h₀ h₁) =
      eqToHom ((diagramHomotopyObject_restriction i f).trans (congrArg diagramHomotopyObject hf)) ≫
        diagramCylinderHom ((i ▷ Δ[1]) ≫ F)
          (by rw [← Category.assoc, show SSet.ι₀ = cylinderEnd A 0 from rfl, cylinderEnd_natural i 0,
            Category.assoc, show cylinderEnd B 0 = SSet.ι₀ from rfl, h₀, hf])
          (by rw [← Category.assoc, show SSet.ι₁ = cylinderEnd A 1 from rfl, cylinderEnd_natural i 1,
            Category.assoc, show cylinderEnd B 1 = SSet.ι₁ from rfl, h₁, hg]) ≫
        eqToHom ((diagramHomotopyObject_restriction i g).trans (congrArg diagramHomotopyObject hg)).symm := by
  subst f' g'
  change SSet.HomotopyCategory.homMk ((diagramCylinderEdge F h₀ h₁).map ((pre i).app C)) = _
  apply homMk_eq_of_edge_eq (functionSpaceVertexEquiv_pre i f) (functionSpaceVertexEquiv_pre i g)
  change ((pre i).app C).app _ (SSet.yonedaEquiv (curry F)) = SSet.yonedaEquiv (curry ((i ▷ Δ[1]) ≫ F))
  rw [← SSet.yonedaEquiv_comp, curry_pre_app]

private theorem diagramCylinderHom_constant {B C : SSet.{u}} (b : B ⟶ C)
    (h₀ : SSet.ι₀ ≫ (fst B Δ[1] ≫ b) = b) (h₁ : SSet.ι₁ ≫ (fst B Δ[1] ≫ b) = b) :
    diagramCylinderHom (fst B Δ[1] ≫ b) h₀ h₁ = 𝟙 (diagramHomotopyObject b) := by
  rw [← SSet.HomotopyCategory.homMk_id]
  apply congrArg SSet.HomotopyCategory.homMk
  apply Edge.ext
  change SSet.yonedaEquiv (curry (fst B Δ[1] ≫ b)) = ((ihom B).obj C).σ 0 (functionSpaceVertexEquiv B C b)
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm]
  apply uncurry_injective
  rw [uncurry_curry, show SSet.stdSimplex.σ (0 : Fin 1) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact (uncurry_functionSpaceDiagramPoint b Δ[1]).symm

private abbrev fatCone (K : SSet.{u}) := fatJoin (Δ[0] : SSet.{u}) K
private abbrev fatConeBase (K : SSet.{u}) := fatJoinInr (Δ[0] : SSet.{u}) K
private abbrev thinConeBase (K : SSet.{u}) := simplicialJoinInr (Δ[0] : SSet.{u}) K
private abbrev compareCone (K : SSet.{u}) := fatJoinComparison (Δ[0] : SSet.{u}) K

private def fixedApexPrism (K : SSet.{u}) : fatCone K ⊗ Δ[1] ⟶ fatJoin Δ[0] (K ⊗ Δ[1]) :=
  fatJoinTensorComparison Δ[0] K Δ[1] ≫ fatJoin.map (fst Δ[0] Δ[1]) (𝟙 _)

@[reassoc]
private theorem fixedApexPrism_base (K : SSet.{u}) :
    (fatConeBase K ▷ Δ[1]) ≫ fixedApexPrism K = fatJoinInr Δ[0] (K ⊗ Δ[1]) := by
  rw [fixedApexPrism, fatJoinTensorComparison_inr_assoc, fatJoin.inr_map, Category.id_comp]

private theorem fixedApexPrism_end (K : SSet.{u}) (k : Fin 2) :
    cylinderEnd (fatCone K) k ≫ fixedApexPrism K = fatJoin.map (𝟙 _) (cylinderEnd K k) := by
  rw [fixedApexPrism, ← Category.assoc, fatJoinTensorComparison_atPoint, ← fatJoin.map_comp,
    Category.comp_id, lift_fst]

private def fixedBasePrism (K : SSet.{u}) : fatCone K ⊗ Δ[1] ⟶ fatJoin Δ[1] K :=
  fatJoinTensorComparison Δ[0] K Δ[1] ≫ fatJoin.map (snd Δ[0] Δ[1]) (fst K Δ[1])

@[reassoc]
private theorem fixedBasePrism_base (K : SSet.{u}) :
    (fatConeBase K ▷ Δ[1]) ≫ fixedBasePrism K = fst K Δ[1] ≫ fatJoinInr Δ[1] K := by
  rw [fixedBasePrism, fatJoinTensorComparison_inr_assoc, fatJoin.inr_map]

private theorem fixedBasePrism_end (K : SSet.{u}) (k : Fin 2) :
    cylinderEnd (fatCone K) k ≫ fixedBasePrism K = fatJoin.map (endpoint k) (𝟙 K) := by
  rw [fixedBasePrism, ← Category.assoc, fatJoinTensorComparison_atPoint, ← fatJoin.map_comp,
    lift_snd, lift_fst]

private theorem lift_fatCone_cylinder {K X : SSet.{u}} [X.Quasicategory]
    (F : K ⊗ Δ[1] ⟶ X) (q₀ : fatCone K ⟶ X) (h₀ : SSet.ι₀ ≫ F = fatConeBase K ≫ q₀) :
    ∃ H : fatCone K ⊗ Δ[1] ⟶ X,
      (fatConeBase K ▷ Δ[1]) ≫ H = F ∧ SSet.ι₀ ≫ H = q₀ := by
  let a := fatJoinInl Δ[0] K ≫ q₀
  let p := fatUndercategoryProjection a
  let s₀ := (fatUndercategoryHomEquiv a K).symm ⟨q₀, rfl⟩
  have hs : (fatUndercategoryHomEquiv a K s₀).val = q₀ := by
    rw [Equiv.apply_symm_apply]
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection a)
  have sq : CommSq s₀ SSet.ι₀ p F := ⟨by
    rw [h₀, fatUndercategoryProjection_homEquiv, hs]⟩
  obtain ⟨r⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint K p hp).sq_hasLift sq).exists_lift
  let R := (fatUndercategoryHomEquiv a (K ⊗ Δ[1]) r.l).val
  let H := fixedApexPrism K ≫ R
  refine ⟨H, ?_, ?_⟩
  · change _ ≫ (fixedApexPrism K ≫ R) = _
    rw [fixedApexPrism_base_assoc]
    exact (fatUndercategoryProjection_homEquiv a r.l).symm.trans r.fac_right
  · change _ ≫ (fixedApexPrism K ≫ R) = _
    rw [← Category.assoc, show (SSet.ι₀ : fatCone K ⟶ _) = cylinderEnd (fatCone K) 0 from rfl,
      fixedApexPrism_end]
    change fatJoin.map (𝟙 _) SSet.ι₀ ≫ (fatUndercategoryHomEquiv a _ r.l).val = _
    rw [← fatUndercategoryHomEquiv_naturality, r.fac_left, hs]

private abbrev fatConePoint {K X : SSet.{u}} {b : K ⟶ X} (q : fatCone K ⟶ X)
    (h : fatConeBase K ≫ q = b) : Δ[0] ⟶ fatOvercategory b :=
  (fatOvercategoryHomEquiv b Δ[0]).symm ⟨q, h⟩

private theorem fatConePoint_val {K X : SSet.{u}} {b : K ⟶ X} (q : fatCone K ⟶ X)
    (h : fatConeBase K ≫ q = b) : (fatOvercategoryHomEquiv b Δ[0] (fatConePoint q h)).val = q := by
  rw [fatConePoint, Equiv.apply_symm_apply]

private theorem fatConePoint_isHFinal {K X : SSet.{u}} [X.Quasicategory]
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hq : IsLimitDiagram q) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (fatConePoint (compareCone K ≫ q)
      (by rw [← Category.assoc, fatJoinInr_comparison] : fatConeBase K ≫ (compareCone K ≫ q) = thinConeBase K ≫ q))) := by
  let b := thinConeBase K ≫ q
  let t := (simplicialOvercategoryHomEquiv b Δ[0]).symm ⟨q, rfl⟩
  have ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv t) := by
    let c := (simplicialOvercategoryVertexEquiv b).symm ⟨q, rfl⟩
    have h : SimplicialMap.IsHFinal c := (isLimitDiagram_iff_isHFinal q).1 hq
    have hc : c = SSet.yonedaEquiv t := by
      apply (simplicialOvercategoryVertexEquiv b).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
      exact congrArg Subtype.val ((simplicialOvercategoryHomEquiv b Δ[0]).apply_symm_apply ⟨q, rfl⟩).symm
    exact hc ▸ h
  have hcmp : t ≫ fatOvercategoryComparison b = fatConePoint (compareCone K ≫ q)
      (by rw [← Category.assoc, fatJoinInr_comparison]) := by
    apply (fatOvercategoryHomEquiv b Δ[0]).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_comparison, fatConePoint_val, Equiv.apply_symm_apply]
  rw [← hcmp, SSet.yonedaEquiv_comp]
  exact (isHFinal_fatOvercategoryComparison_iff b _).2 ht

private theorem compare_fatCones_over_fixed_base {K X : SSet.{u}} [X.Quasicategory]
    {b : K ⟶ X} (q₀ q₁ : fatCone K ⟶ X) (h₀ : fatConeBase K ≫ q₀ = b) (h₁ : fatConeBase K ≫ q₁ = b)
    (hq₁ : SimplicialMap.IsHFinal (SSet.yonedaEquiv (fatConePoint q₁ h₁))) :
    ∃ H : fatCone K ⊗ Δ[1] ⟶ X, (fatConeBase K ▷ Δ[1]) ≫ H = fst K Δ[1] ≫ b ∧
      SSet.ι₀ ≫ H = q₀ ∧ SSet.ι₁ ≫ H = q₁ := by
  let s := fatConePoint q₀ h₀
  let t := fatConePoint q₁ h₁
  let : (fatOvercategory b).Quasicategory := quasicategory_fatOvercategory b
  let final := (SimplicialMap.isHFinal_iff_isFinal (SSet.yonedaEquiv t)).1 hq₁
  obtain ⟨e, hsrc, htgt⟩ := final.exists_hom (SSet.yonedaEquiv s)
  let m := SSet.yonedaEquiv.symm e
  let R := (fatOvercategoryHomEquiv b Δ[1] m).val
  let H := fixedBasePrism K ≫ R
  have hR : fatJoinInr Δ[1] K ≫ R = b := (fatOvercategoryHomEquiv b Δ[1] m).property
  refine ⟨H, ?_, ?_, ?_⟩
  · change _ ≫ (fixedBasePrism K ≫ R) = _
    rw [fixedBasePrism_base_assoc, hR]
  · change _ ≫ (fixedBasePrism K ≫ R) = _
    have hm : endpoint (0 : Fin 2) ≫ m = s := by
      rw [endpoint_zero, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hsrc, Equiv.symm_apply_apply]
    rw [← Category.assoc, show (SSet.ι₀ : fatCone K ⟶ _) = cylinderEnd (fatCone K) 0 from rfl,
      fixedBasePrism_end]
    change fatJoin.map (endpoint 0) (𝟙 K) ≫ (fatOvercategoryHomEquiv b _ m).val = _
    rw [← fatOvercategoryHomEquiv_naturality, hm, fatConePoint_val]
  · change _ ≫ (fixedBasePrism K ≫ R) = _
    have hm : endpoint (1 : Fin 2) ≫ m = t := by
      rw [endpoint_one, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, htgt, Equiv.symm_apply_apply]
    rw [← Category.assoc, show (SSet.ι₁ : fatCone K ⟶ _) = cylinderEnd (fatCone K) 1 from rfl,
      fixedBasePrism_end]
    change fatJoin.map (endpoint 1) (𝟙 K) ≫ (fatOvercategoryHomEquiv b _ m).val = _
    rw [← fatOvercategoryHomEquiv_naturality, hm, fatConePoint_val]

private theorem diagramCylinderHom_congr {B C : SSet.{u}} {f g : B ⟶ C} {F G : B ⊗ Δ[1] ⟶ C}
    (h : F = G) (h₀ : SSet.ι₀ ≫ F = f) (h₁ : SSet.ι₁ ≫ F = g)
    (h₀' : SSet.ι₀ ≫ G = f) (h₁' : SSet.ι₁ ≫ G = g) :
    diagramCylinderHom F h₀ h₁ = diagramCylinderHom G h₀' h₁' := by
  subst G
  rfl

private theorem cylinder_uncurry_edge_endpoints {K X : SSet.{u}} {b₀ b₁ : K ⟶ X}
    (e : Edge (functionSpaceVertexEquiv K X b₀) (functionSpaceVertexEquiv K X b₁)) :
    SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = b₀ ∧
      SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = b₁ := by
  let F := uncurry (SSet.yonedaEquiv.symm e.edge)
  constructor
  · apply (functionSpaceVertexEquiv K X).injective
    apply SSet.yonedaEquiv.symm.injective
    change functionSpaceDiagramPoint (cylinderEnd K 0 ≫ F) = functionSpaceDiagramPoint b₀
    rw [← endpoint_curry, curry_uncurry, endpoint_zero, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  · apply (functionSpaceVertexEquiv K X).injective
    apply SSet.yonedaEquiv.symm.injective
    change functionSpaceDiagramPoint (cylinderEnd K 1 ≫ F) = functionSpaceDiagramPoint b₁
    rw [← endpoint_curry, curry_uncurry, endpoint_one, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]

private theorem diagramCylinderHom_uncurry_edge {K X : SSet.{u}} {b₀ b₁ : K ⟶ X}
    (e : Edge (functionSpaceVertexEquiv K X b₀) (functionSpaceVertexEquiv K X b₁))
    {F : K ⊗ Δ[1] ⟶ X} (hF : F = uncurry (SSet.yonedaEquiv.symm e.edge))
    (h₀ : SSet.ι₀ ≫ F = b₀) (h₁ : SSet.ι₁ ≫ F = b₁) :
    diagramCylinderHom F h₀ h₁ = SSet.HomotopyCategory.homMk e := by
  apply congrArg SSet.HomotopyCategory.homMk
  apply Edge.ext
  change SSet.yonedaEquiv (curry F) = e.edge
  rw [hF, curry_uncurry, Equiv.apply_symm_apply]

private abbrev restrictFatConeFunctor (K X : SSet.{u}) :=
  SSet.mapHomotopyCategory ((pre (fatConeBase K)).app X)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_fatConeHom_lift {K X : SSet.{u}} [X.Quasicategory]
    {b₀ b₁ : K ⟶ X} (c₀ c₁ : fatCone K ⟶ X)
    (h₀ : fatConeBase K ≫ c₀ = b₀) (h₁ : fatConeBase K ≫ c₁ = b₁)
    (hc₁ : SimplicialMap.IsHFinal (SSet.yonedaEquiv (fatConePoint c₁ h₁)))
    (e : Edge (functionSpaceVertexEquiv K X b₀) (functionSpaceVertexEquiv K X b₁)) :
    ∃ k : diagramHomotopyObject c₀ ⟶ diagramHomotopyObject c₁,
      (restrictFatConeFunctor K X).map k =
        eqToHom ((diagramHomotopyObject_restriction (fatConeBase K) c₀).trans (congrArg diagramHomotopyObject h₀)) ≫
          SSet.HomotopyCategory.homMk e ≫
        eqToHom ((diagramHomotopyObject_restriction (fatConeBase K) c₁).trans (congrArg diagramHomotopyObject h₁)).symm := by
  let F := uncurry (SSet.yonedaEquiv.symm e.edge)
  obtain ⟨hf₀, hf₁⟩ := cylinder_uncurry_edge_endpoints e
  obtain ⟨H, hbase, hsource⟩ := lift_fatCone_cylinder F c₀ (hf₀.trans h₀.symm)
  let r := SSet.ι₁ ≫ H
  have hr : fatConeBase K ≫ r = b₁ := by
    change fatConeBase K ≫ SSet.ι₁ ≫ H = _
    rw [← Category.assoc, show (SSet.ι₁ : fatCone K ⟶ _) = cylinderEnd (fatCone K) 1 from rfl,
      ← cylinderEnd_natural, Category.assoc, hbase]
    exact hf₁
  obtain ⟨G, hgbase, hg₀, hg₁⟩ := compare_fatCones_over_fixed_base r c₁ hr h₁ hc₁
  let m := diagramCylinderHom H hsource (rfl : SSet.ι₁ ≫ H = r)
  let n := diagramCylinderHom G hg₀ hg₁
  let B := restrictFatConeFunctor K X
  let e₀ := (diagramHomotopyObject_restriction (fatConeBase K) c₀).trans (congrArg diagramHomotopyObject h₀)
  let e₁ := (diagramHomotopyObject_restriction (fatConeBase K) c₁).trans (congrArg diagramHomotopyObject h₁)
  let er := (diagramHomotopyObject_restriction (fatConeBase K) r).trans (congrArg diagramHomotopyObject hr)
  have hM : B.map m = eqToHom e₀ ≫ SSet.HomotopyCategory.homMk e ≫ eqToHom er.symm := by
    have h := diagramCylinderHom_restriction (fatConeBase K) H hsource rfl h₀ hr
    rw [h]
    congr 1
    exact congrArg (· ≫ eqToHom er.symm) (diagramCylinderHom_uncurry_edge e hbase
      ((congrArg (SSet.ι₀ ≫ ·) hbase).trans hf₀) ((congrArg (SSet.ι₁ ≫ ·) hbase).trans hf₁))
  have hN : B.map n = eqToHom er ≫ eqToHom e₁.symm := by
    have h := diagramCylinderHom_restriction (fatConeBase K) G hg₀ hg₁ hr h₁
    rw [h]
    congr 1
    rw [diagramCylinderHom_congr hgbase _ _ (by simp) (by simp), diagramCylinderHom_constant,
      Category.id_comp]
  refine ⟨m ≫ n, ?_⟩
  rw [B.map_comp, hM, hN]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem mapHomotopyCategory_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    SSet.mapHomotopyCategory (f ≫ g) = SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem thinFatRestrictionFunctor_eq (K X : SSet.{u}) :
    SSet.mapHomotopyCategory ((pre (compareCone K)).app X) ⋙ restrictFatConeFunctor K X =
      SSet.mapHomotopyCategory ((pre (thinConeBase K)).app X) := by
  rw [restrictFatConeFunctor, ← mapHomotopyCategory_comp]
  congr 1
  rw [← NatTrans.comp_app, ← pre_map, fatJoinInr_comparison]

private theorem functor_map_eqToHom {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) {x y : A} (h : x = y) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst y
  simp

private theorem functorEq_iso_app {A B : Type*} [Category A] [Category B] {F G : A ⥤ B}
    (h : F = G) (x : A) : (eqToIso h).hom.app x = eqToHom (congrArg (fun T ↦ T.obj x) h) := by
  subst G
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every diagram map in the homotopy category lifts to a map from a
specified cone to a specified limiting cone. The lift restricts to the
given morphism. -/
theorem exists_limitConeHom_lift {K X : SSet.{u}} [X.Quasicategory]
    (q₀ q₁ : simplicialLeftCone K ⟶ X) (hq₁ : IsLimitDiagram q₁)
    (m : (SSet.mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app K)).app X)).obj (diagramHomotopyObject q₀) ⟶
      (SSet.mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app K)).app X)).obj (diagramHomotopyObject q₁)) :
    ∃ k : diagramHomotopyObject q₀ ⟶ diagramHomotopyObject q₁,
      (SSet.mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app K)).app X)).map k = m := by
  let i := thinConeBase K
  let R := SSet.mapHomotopyCategory ((pre i).app X)
  let j := compareCone K
  let P := SSet.mapHomotopyCategory ((pre j).app X)
  let B := restrictFatConeFunctor K X
  let b₀ := i ≫ q₀
  let b₁ := i ≫ q₁
  let c₀ := j ≫ q₀
  let c₁ := j ≫ q₁
  have hb₀ : fatConeBase K ≫ c₀ = b₀ := by rw [← Category.assoc, fatJoinInr_comparison]
  have hb₁ : fatConeBase K ≫ c₁ = b₁ := by rw [← Category.assoc, fatJoinInr_comparison]
  let a₀ := diagramHomotopyObject_restriction i q₀
  let a₁ := diagramHomotopyObject_restriction i q₁
  let m' : diagramHomotopyObject b₀ ⟶ diagramHomotopyObject b₁ := eqToHom a₀.symm ≫ m ≫ eqToHom a₁
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom m'
  obtain ⟨l, hl⟩ := exists_fatConeHom_lift c₀ c₁ hb₀ hb₁ (fatConePoint_isHFinal q₁ hq₁) e
  have hce : SimplicialMap.IsCategoricalEquivalence ((pre j).app X) :=
    (isCategoricalEquivalence_fatJoinComparison Δ[0] K).functorSimplicialSet_precomp X
  let : P.IsEquivalence := hce.isEquivalence_mapHomotopyCategory
  let p₀ := diagramHomotopyObject_restriction j q₀
  let p₁ := diagramHomotopyObject_restriction j q₁
  let l' : P.obj (diagramHomotopyObject q₀) ⟶ P.obj (diagramHomotopyObject q₁) :=
    eqToHom p₀ ≫ l ≫ eqToHom p₁.symm
  let k := P.preimage l'
  refine ⟨k, ?_⟩
  let t : P ⋙ B ≅ R := eqToIso (thinFatRestrictionFunctor_eq K X)
  have hnat := t.hom.naturality k
  change B.map (P.map k) ≫ t.hom.app (diagramHomotopyObject q₁) =
    t.hom.app (diagramHomotopyObject q₀) ≫ R.map k at hnat
  apply (cancel_epi (t.hom.app (diagramHomotopyObject q₀))).1
  change t.hom.app (diagramHomotopyObject q₀) ≫ R.map k = _
  rw [← hnat, P.map_preimage]
  change B.map (eqToHom p₀ ≫ l ≫ eqToHom p₁.symm) ≫ t.hom.app (diagramHomotopyObject q₁) = _
  rw [B.map_comp, B.map_comp, functor_map_eqToHom, functor_map_eqToHom, hl, he]
  rw [show t.hom.app (diagramHomotopyObject q₀) = _ from
      functorEq_iso_app (thinFatRestrictionFunctor_eq K X) (diagramHomotopyObject q₀),
    show t.hom.app (diagramHomotopyObject q₁) = _ from
      functorEq_iso_app (thinFatRestrictionFunctor_eq K X) (diagramHomotopyObject q₁)]
  dsimp only [m']
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The base-diagram functor on the homotopy category of limiting cones is
full. The selected source and target cones are kept fixed. -/
instance limitingConeBaseDiagramFunctor_full (K : SSet.{u + 1}) : (limitingConeBaseDiagramFunctor K).Full where
  map_surjective {x y} m := by
    let f := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x.obj)
    let g := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv y.obj)
    have hg : IsLimitDiagram g := y.property
    have hx : diagramHomotopyObject f = x.obj :=
      (congrArg SSet.HomotopyCategory.mk ((functionSpaceVertexEquiv _ _).apply_symm_apply _)).trans
        (SSet.HomotopyCategory.objEquiv.symm_apply_apply _)
    have hy : diagramHomotopyObject g = y.obj :=
      (congrArg SSet.HomotopyCategory.mk ((functionSpaceVertexEquiv _ _).apply_symm_apply _)).trans
        (SSet.HomotopyCategory.objEquiv.symm_apply_apply _)
    let R := SSet.mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app K)).app spaces.{u})
    obtain ⟨k, hk⟩ := exists_limitConeHom_lift f g hg
      (eqToHom (congrArg R.obj hx) ≫ m ≫ eqToHom (congrArg R.obj hy.symm))
    refine ⟨ObjectProperty.homMk (eqToHom hx.symm ≫ k ≫ eqToHom hy), ?_⟩
    change R.map (eqToHom hx.symm ≫ k ≫ eqToHom hy) = _
    rw [R.map_comp, R.map_comp, hk, functor_map_eqToHom, functor_map_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]

end

end HigherToposTheory
