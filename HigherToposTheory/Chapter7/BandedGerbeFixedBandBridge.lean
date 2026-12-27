module

public import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
public import HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter7.ToposCohomologyGroups

/-!
# Cartesian factorization for HTT Lemma 7.2.2.25

The fixed-band mapping comparison uses the Cartesian components of the ambient
arrow mapping space. A representative arrow factors through the pullback square
on its target edge. The simplicial mapping-space component remembers that
factorization up to its homotopy class.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (arrowEndpoint exists_edge_of_homotopyCategory_hom leftMappingSpace leftMappingSpaceMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.BandedGerbeFixedBandBridge

noncomputable section

section ArrowFactorization

variable {C : SSet.{u}} {S Y : C _⦋0⦌}

/-- Canonical base vertex `b : Δ[0] ⟶ baseMappingAmbient S Y` associated to any edge
`h : Edge S Y`, constructed via the degenerate `2`-simplex `σ₀(h) : Δ[2] ⟶ Δ[1] ⟶ C`. -/
@[expose] def baseVertexOfEdge (h : Edge S Y) :
    (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y :=
  let β : simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) ⟶ C :=
    arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫
      SSet.yonedaEquiv.symm h.edge
  have hβ_inl : simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ β = SSet.const S := by
    have hcomp : simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) ≫
        arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      dsimp only [arrowTriangleIso]
      rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl (Δ[1] : SSet.{u}) _),
        simplicialJoinStdIso_inl, ← stdSimplex.map_comp]
      have hfac : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (0 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2) := by
        apply SimplexCategory.Hom.ext
        ext i
        fin_cases i <;> rfl
      rw [hfac]
      have hconst : stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) =
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      rw [hconst, SSet.comp_const]
    dsimp only [β]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _), hcomp]
    have hδ1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : ArrowShape.{u} ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from ArrowShape.{u} ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ1, Category.assoc, h.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hβ_inr : simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ β = SSet.const Y := by
    have hcomp : simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}) ≫
        arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) := by
      dsimp only [arrowTriangleIso]
      rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        Category.assoc, ← Category.assoc (simplicialJoinInr (Δ[1] : SSet.{u}) _),
        simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
    dsimp only [β]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInr _ _), hcomp,
      h.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  pullback.lift
    ((simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{u} ⟶ C) Δ[0]).symm ⟨β, hβ_inl⟩)
    (𝟙 (Δ[0] : SSet.{u}))
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, hβ_inr,
        Category.id_comp])

/-- The `1 → 2` target edge of `baseVertexOfEdge h` recovers `h` strictly. -/
theorem fiberTargetEdgeOfVertex_baseVertexOfEdge (h : Edge S Y) :
    fiberTargetEdgeOfVertex (baseVertexOfEdge h) = h := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_fiberTargetEdgeOfVertex]
  have hβ : baseTriangleOfVertex (baseVertexOfEdge h) =
      arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫
        SSet.yonedaEquiv.symm h.edge := by
    dsimp only [baseTriangleOfVertex, baseVertexOfEdge]
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  rw [hβ]
  have h12 : arrowShapeIso.{u}.inv ≫
      simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      arrowTriangleIso.{u}.hom = stdSimplex.δ (0 : Fin 3) := by
    dsimp only [arrowTriangleIso]
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      ← Category.assoc _ (simplicialJoinBifunctor.map _),
      Category.assoc arrowShapeIso.inv,
      ← Category.assoc (simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u}))),
      ← Functor.map_comp, prod_comp, targetPoint_arrowShapeIso, Category.id_comp,
      show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ×ₘ 𝟙 (Δ[0] : SSet.{u}) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ stdSimplex.map (𝟙 ⦋0⦌) by
          exact congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[0] ↦ stdSimplex.δ (0 : Fin 2) ×ₘ k)
            (CategoryTheory.Functor.map_id stdSimplex ⦋0⦌).symm]
    have hnat := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [hnat, ← Category.assoc]
    have hinv : arrowShapeIso.{u}.inv ≫ (simplicialJoinStdIso 0 0).hom =
        𝟙 (Δ[1] : SSet.{u}) := by
      dsimp only [arrowShapeIso]
      exact Iso.inv_hom_id _
    rw [hinv, Category.id_comp]
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i <;> rfl
  have hδσ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u}) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _
    have hs : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ :=
      SimplexCategory.δ_comp_σ_self' (by decide)
    rw [← stdSimplex.map_comp, hs]
    exact CategoryTheory.Functor.map_id stdSimplex _
  rw [← Category.assoc, ← Category.assoc, Category.assoc arrowShapeIso.inv, h12,
    ← Category.assoc, hδσ, Category.id_comp]

private theorem homMk_arrowsOver_toArrow_eq_aux [C.Quasicategory]
    (K_S : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (c : Edge ((ArrowsOver.ofSource (fiberTargetEdgeOfVertex b)).app (op ⦋0⦌) K_S)
      ((ArrowsOver.ofTarget (fiberTargetEdgeOfVertex b)).app (op ⦋0⦌) g_slice))
    (hc : homMk c =
      homotopyCategoryMap (ArrowsOver.ofSource (fiberTargetEdgeOfVertex b)) φ ≫
        homMk (Ph.overEdge g_slice)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk ((c.map (ArrowsOver.toArrow (fiberTargetEdgeOfVertex b))).ofEq
      (ConcreteCategory.congr_hom
        (congr_app (ArrowsOver.ofSource_toArrow (fiberTargetEdgeOfVertex b)) (op ⦋0⦌)) K_S)
      (ConcreteCategory.congr_hom
        (congr_app (ArrowsOver.ofTarget_toArrow (fiberTargetEdgeOfVertex b)) (op ⦋0⦌)) g_slice)) =
      (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ ≫
        homMk (cartesianSquareEdge g_slice b Ph) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let h := fiberTargetEdgeOfVertex b
  have hmap := congrArg (homotopyCategoryMap (ArrowsOver.toArrow h)) hc
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk] at hmap
  obtain ⟨eφ₀, heφ₀⟩ := exists_edge_of_homotopyCategory_hom φ
  let eφ : Edge K_S (Ph.functor.app (op ⦋0⦌) g_slice) := eφ₀.ofEq rfl rfl
  have heφ : homMk eφ = φ := heφ₀
  subst heφ
  have hφ_src : homotopyCategoryMap (ArrowsOver.ofSource h) (homMk eφ) =
      homMk (eφ.map (ArrowsOver.ofSource h)) := rfl
  rw [hφ_src, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at hmap
  have h1 : ((eφ.map (ArrowsOver.ofSource h)).map (ArrowsOver.toArrow h)).edge =
      (eφ.map (overcategoryArrow (SSet.const S))).edge := by
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    exact ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋1⦌)) eφ.edge
  have h2 : ((Ph.overEdge g_slice).map (ArrowsOver.toArrow h)).edge =
      (cartesianSquareEdge g_slice b Ph).edge := by
    rw [Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, ArrowsOver.toArrow, pullback.lift_fst]
    exact (Equiv.symm_apply_apply _ _).symm
  have hKey {u₁ u₂ v₁ v₂ w₁ w₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
      {p₁ : Edge u₁ w₁} {q₁ : Edge u₁ v₁} {q₂ : Edge u₂ v₂}
      {r₁ : Edge v₁ w₁} {r₂ : Edge v₂ w₂}
      (hq : q₁.edge = q₂.edge) (hr : r₁.edge = r₂.edge)
      (heq : homMk p₁ = homMk q₁ ≫ homMk r₁) :
      homMk (p₁.ofEq hu hw) = homMk q₂ ≫ homMk r₂ := by
    subst hu hv hw
    rw [show p₁.ofEq rfl rfl = p₁ from Edge.ext rfl, ← Edge.ext hq, ← Edge.ext hr]
    exact heq
  exact hKey _ (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋0⦌)) _)
    _ h1 h2 hmap

/-- **Unconditional arrow-category factorization through `postcompCartSquare`:**
For any quasicategory `C`, section `α : ArrowShape ⟶ C_{/S}`, relative object `g_slice : C_{/Y}`,
and any homotopy class `F : target(sectionArrow α) ⟶ overcategoryArrow Y g_slice` in
`h(Fun(Δ¹, C))`, there exists a base vertex `b : Δ[0] ⟶ baseMappingAmbient S Y` such that for
EVERY slice pullback `Ph` along `fiberTargetEdgeOfVertex b`, there exists a slice morphism
`φ : target(α) ⟶ Ph.functor g_slice` in `h(C_{/S})` satisfying
`postcompCartSquare α g_slice b Ph φ = F`. -/
theorem exists_postcompCartSquare_of_arrowHom [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (F : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)) :
    ∃ b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y,
      ∀ (Ph : SlicePullback (SSet.const S) (SSet.const Y)
          (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)),
        ∃ φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice),
          postcompCartSquare α g_slice b Ph φ = F := by
  let K_S := SSet.yonedaEquiv (targetPoint ≫ α)
  have hf_eq : SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) =
      (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S := by
    rw [sectionArrow, ← Category.assoc, SSet.yonedaEquiv_comp]
  let F' : HomotopyCategory.mk ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) :=
    eqToHom (congrArg HomotopyCategory.mk hf_eq.symm) ≫ F
  obtain ⟨s₀, hs₀⟩ := exists_edge_of_homotopyCategory_hom F'
  let s : Edge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S)
      ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) := s₀.ofEq rfl rfl
  have hs : homMk s = F' := hs₀
  let h : Edge S Y :=
    (s.map (arrowEndpoint C 1)).ofEq
      (overcategoryArrow_app_arrowEndpoint_one S K_S)
      (overcategoryArrow_app_arrowEndpoint_one Y g_slice)
  let b := baseVertexOfEdge h
  have hb : fiberTargetEdgeOfVertex b = h := fiberTargetEdgeOfVertex_baseVertexOfEdge h
  refine ⟨b, fun Ph ↦ ?_⟩
  let h' := fiberTargetEdgeOfVertex b
  have hsArr : SSet.yonedaEquiv.symm s.edge ≫ arrowEndpoint C 1 =
      𝟙 (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm h'.edge := by
    rw [Category.id_comp]
    dsimp only [h']
    rw [hb]
    exact SSet.yonedaEquiv_symm_comp s.edge (arrowEndpoint C 1)
  let m : (Δ[1] : SSet.{u}) ⟶ ArrowsOver h' :=
    pullback.lift (SSet.yonedaEquiv.symm s.edge) (𝟙 Δ[1]) hsArr
  let c : Edge ((ArrowsOver.ofSource h').app (op ⦋0⦌) K_S)
      ((ArrowsOver.ofTarget h').app (op ⦋0⦌) g_slice) :=
    Edge.mk (SSet.yonedaEquiv m)
      (by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, s.src_eq,
            SSet.yonedaEquiv_symm_comp]
          have hsrc := ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOver.ofSource_toArrow h') (op ⦋0⦌)) K_S
          exact congrArg SSet.yonedaEquiv.symm hsrc.symm
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
          have hsrc : (ArrowsOver.toInterval h').app (op ⦋0⦌)
              ((ArrowsOver.ofSource h').app (op ⦋0⦌) K_S) = stdSimplex.obj₀Equiv.symm 0 := by
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (ArrowsOver.ofSource_toInterval h') (op ⦋0⦌)) K_S
            exact h1.trans (const_app_zero _ _)
          change stdSimplex.δ (1 : Fin 2) = SSet.yonedaEquiv.symm _
          rw [hsrc, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const])
      (by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, s.tgt_eq,
            SSet.yonedaEquiv_symm_comp]
          have htgt := ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow h') (op ⦋0⦌)) g_slice
          exact congrArg SSet.yonedaEquiv.symm htgt.symm
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
          have htgt : (ArrowsOver.toInterval h').app (op ⦋0⦌)
              ((ArrowsOver.ofTarget h').app (op ⦋0⦌) g_slice) = stdSimplex.obj₀Equiv.symm 1 := by
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval h') (op ⦋0⦌)) g_slice
            exact h1.trans (const_app_zero _ _)
          change stdSimplex.δ (0 : Fin 2) = SSet.yonedaEquiv.symm _
          rw [htgt, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const])
  let φ := Ph.factorOverEdge (homMk c)
  have hfac := Ph.factorOverEdge_spec (homMk c)
  have hArr := homMk_arrowsOver_toArrow_eq_aux K_S g_slice b Ph φ c hfac.symm
  have hc_edge : ((c.map (ArrowsOver.toArrow h')).ofEq
      (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h') (op ⦋0⦌)) K_S)
      (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofTarget_toArrow h') (op ⦋0⦌)) g_slice)) = s := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (c.map (ArrowsOver.toArrow h')).edge = SSet.yonedaEquiv.symm s.edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) ≫ ArrowsOver.toArrow h' =
      SSet.yonedaEquiv.symm s.edge
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  rw [hc_edge, hs] at hArr
  refine ⟨φ, ?_⟩
  have hfactor := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk hf_eq) ≫ k) hArr.symm
  exact hfactor.trans (by
    dsimp only [F']
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])

/-- Endpoint transport law for `leftMappingSpaceComponentsEquiv` along `eqToHom`. -/
theorem leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom [C.Quasicategory]
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (c : π₀ (leftMappingSpace x₁ y₁)) :
    leftMappingSpaceComponentsEquiv x₂ y₂
        (mapπ₀ (eqToHom (congrArg₂ leftMappingSpace hx hy)) c) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
        leftMappingSpaceComponentsEquiv x₁ y₁ c ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  simp only [eqToHom_refl, mapπ₀_id_apply, Category.id_comp, Category.comp_id]

/-- Evaluating `leftMappingSpaceComponentsEquiv` after `arrowMappingAmbientToLeftMapping α g`
recovers the exact homotopy class tested by `compositionSummandOfHomPred (sectionArrow α) g`. -/
theorem leftMappingSpaceComponentsEquiv_arrowMappingAmbientToLeftMapping [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (c : π₀ (arrowMappingAmbient α g)) :
    leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g
        (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c) =
      leftMappingSpaceComponentsEquiv
          (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
          (SSet.yonedaEquiv (SSet.const g))
          (mapπ₀ (UndercategoryMappingFiber.terminalComparison (sectionArrow α) (SSet.const g)) c) ≫
        eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const g)) := by
  unfold arrowMappingAmbientToLeftMapping
  rw [mapπ₀_comp_apply]
  have h := leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom
    (C := (ihom (Δ[1] : SSet.{u})).obj C)
    (rfl : SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) = _)
    (SSet.yonedaEquiv_const g)
    (mapπ₀ (UndercategoryMappingFiber.terminalComparison (sectionArrow α) (SSet.const g)) c)
  simpa only [eqToIso.hom, eqToHom_refl, Category.id_comp] using h

/-- Direct expression of `compositionSummandOfHomPred (sectionArrow α) g Q_arr` via
`arrowMappingAmbientToLeftMapping α g`. -/
theorem compositionSummandOfHomPred_iff_arrowMappingAmbientToLeftMapping [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk g) → Prop)
    (c : π₀ (arrowMappingAmbient α g)) :
    compositionSummandOfHomPred (sectionArrow α) g Q_arr c ↔
      Q_arr (leftMappingSpaceComponentsEquiv _ g
        (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c)) := by
  rw [leftMappingSpaceComponentsEquiv_arrowMappingAmbientToLeftMapping]
  rfl

end ArrowFactorization

/-- Forgetting a band marking sends a fixed-band component to a pullback-square
component in the arrow category. -/
theorem isPullbackSquareComponent_of_isBandedPullbackSquareComponent
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (F : B_A ⥤ B)
    (f_A g_A : (bandedGerbesPullback n χ F) _⦋0⦌)
    {c : π₀ (leftMappingSpace ((bandedGerbesIncl n χ F).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ F).app (op ⦋0⦌) g_A))}
    (hc : isBandedPullbackSquareComponent n χ F f_A g_A c) :
    isPullbackSquareComponent ((bandedGerbesIncl n χ F).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ F).app (op ⦋0⦌) g_A) c := by
  let f_u := (pullback.fst χ (nerveMap F)).app (op ⦋0⦌) f_A
  let g_u := (pullback.fst χ (nerveMap F)).app (op ⦋0⦌) g_A
  obtain ⟨c_u, hc_u, _⟩ := hc
  rw [← hc_u]
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c_u
  let e := leftMappingSpaceUnbandedGerbesIso hX n f_u g_u
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u) (op ⦋0⦌)) v
  change (e.hom.app (op ⦋0⦌) v).val =
    (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋0⦌) v at h
  rw [mapπ₀_mk, ← h]
  exact (LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero
    (isPullbackSquareComponent ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u)) _).1
    (e.hom.app (op ⦋0⦌) v).property

section

variable {X : SSet.{u + 1}} [X.Quasicategory]

private theorem exists_productCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (x y : X _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const y))
      (_ : IsLimitDiagram q)
      (π₁ : Edge (limitConeApex q) x) (π₂ : Edge (limitConeApex q) y),
      SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
      SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q := by
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const x) (SSet.const y))
  have leg (j : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) (z : X _⦋0⦌)
      (hj : j ≫ coprod.desc (SSet.const x) (SSet.const y) = SSet.const z) :
      ∃ p : Edge (limitConeApex q) z,
        SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q := by
    have hconst : SSet.const (SSet.yonedaEquiv j) = j :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    have hz : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (SSet.yonedaEquiv j) = z := by
      rw [← SSet.yonedaEquiv_comp, hq, hj, SSet.yonedaEquiv_const]
    refine ⟨(limitConeLeg q (SSet.yonedaEquiv j)).ofEq rfl hz, ?_⟩
    change SSet.yonedaEquiv.symm (limitConeLeg q (SSet.yonedaEquiv j)).edge = _
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, hconst]
  obtain ⟨p₁, hp₁⟩ := leg coprod.inl x (coprod.inl_desc _ _)
  obtain ⟨p₂, hp₂⟩ := leg coprod.inr y (coprod.inr_desc _ _)
  exact ⟨q, hq, hlim, p₁, p₂, hp₁, hp₂⟩

/-- Choices for pulling the target gerbe and its band back to the source slice. -/
structure SliceBandPullbackData {S Y : X _⦋0⦌} (g_slice : (sliceAt X Y) _⦋0⦌)
    (a : (sliceAt X S) _⦋0⦌) (e : Edge S Y) where
  pullback : SlicePullback (SSet.const S) (SSet.const Y)
    (SSet.yonedaEquiv.symm e.edge)
  geometricMorphism : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y)
  inverseImage_eq : geometricMorphism.inverseImage = pullback.functor
  cone : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S
  cone_base : simplicialJoinInr _ _ ≫ cone =
    coprod.desc (SSet.const (pullback.functor.app (op ⦋0⦌) g_slice)) (SSet.const a)
  cone_limit : IsLimitDiagram cone
  firstLeg : Edge (limitConeApex cone) (pullback.functor.app (op ⦋0⦌) g_slice)
  secondLeg : Edge (limitConeApex cone) a
  firstLeg_eq : SSet.yonedaEquiv.symm firstLeg.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ cone
  secondLeg_eq : SSet.yonedaEquiv.symm secondLeg.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ cone

/-- Choose a geometric slice pullback and the product cone used to express the pulled-back band. -/
noncomputable def sliceBandPullbackData (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    (g_slice : (sliceAt X Y) _⦋0⦌) (a : (sliceAt X S) _⦋0⦌)
    (e : Edge S Y) :
    SliceBandPullbackData g_slice a e := by
  apply Classical.choice
  obtain ⟨P, f, hf⟩ := hX.exists_slicePullback_geometricMorphism e
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim, p₁, p₂, hp₁, hp₂⟩ :=
    exists_productCone f.sourceTopos (P.functor.app (op ⦋0⦌) g_slice) a
  exact ⟨⟨P, f, hf, q, hq, hlim, p₁, p₂, hp₁, hp₂⟩⟩

/-- The homotopy category in which the pulled-back band is compared. -/
@[instance_reducible]
noncomputable def SliceBandPullbackData.cartesianMonoidal {S Y : X _⦋0⦌}
    {g_slice : (sliceAt X Y) _⦋0⦌} {a : (sliceAt X S) _⦋0⦌}
    {e : Edge S Y}
    (d : SliceBandPullbackData g_slice a e) :
    CartesianMonoidalCategory
      (sliceAt (sliceAt X S) (d.pullback.functor.app (op ⦋0⦌) g_slice)).HomotopyCategory := by
  let : HasFiniteProducts
      (sliceAt (sliceAt X S) (d.pullback.functor.app (op ⦋0⦌) g_slice)).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory d.geometricMorphism.sourceTopos _)
  exact CartesianMonoidalCategory.ofHasFiniteProducts

end

end

end HigherToposTheory.BandedGerbeFixedBandBridge
