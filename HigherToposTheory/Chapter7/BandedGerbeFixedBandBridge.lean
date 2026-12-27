module

public import HigherToposTheory.Chapter7.BandedGerbeIdentityEquivalence
public import HigherToposTheory.Chapter7.BandedGerbeLemma72225
public import HigherToposTheory.Chapter7.RelativeBandFunctor

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
-- The private nerve unit formulas compute its values on vertices and edges.
import all HigherToposTheory.Chapter2.NCategories
-- Unfold the ambient diagram of a point slice when identifying its circle diagram.
import all HigherToposTheory.Chapter6.LimitsInSlices
-- These private facets reduce the projection through `SlicePullback.overMap`
-- and the component predicate `compositionSummandOfHomPred`.
import all HigherToposTheory.Chapter7.ArrowsOverEdge
-- The private formulas identify the chosen edge representative and compute the
-- arrow represented by the vertex of a function space.
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

/-!
# Marked-vertex agreement for HTT Lemma 7.2.2.25

For a pointed trivial gerbe and a marked target gerbe, compare the fixed-band
mapping space with the identity-band summand of the ambient arrow mapping space.

Every arrow homotopy class factors through a Cartesian square. On such a
factorization, both band predicates force the slice morphism to be invertible.
The remaining classifier premise says that the unique unbanded component
preserves the two markings precisely when the slice morphism induces the identity
on the band. The geometric slice pullback and its comparison data are constructed
here. The marked mapping-space equivalence follows from the component agreement
and the explicit identity-band summand equivalence.

The construction applies in each positive degree, including degree one with an
abelian coefficient band. See HTT Lemma 7.2.2.25, printed pages 733–734, and the
mapping-space distinction explained in Hub #3662.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeIdentityEquivalence
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.ToposCohomologyGroups
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint componentSubcomplex
    exists_edge_of_homotopyCategory_hom leftMappingSpace leftMappingSpaceMap
    simplicialJoinAssociator simplicialJoinInl_comp_associator simplicialJoinNondegenerateEmbedding)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BandedGerbeFixedBandBridge

noncomputable section

/-! ## Section 1: Unconditional arrow-category factorization and component transport -/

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
            exact h1.trans (BandedGerbeMappingEquivalence.const_app_zero _ _)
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
            exact h1.trans (BandedGerbeMappingEquivalence.const_app_zero _ _)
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

/-! ## Section 2: Marked-vertex agreement `hP` (uniform for `n = m + 1 ≥ 1`) -/

section MarkedVertexAgreement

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


/-- **Unconditional Level 3 → Level 2 slice-isomorphism extraction:**
Any component in `isBandedPullbackSquareComponent` lying over `postcompCartSquare α g_slice b Ph φ`
is automatically a pullback square, so `IsIso φ` holds unconditionally in `h(X_{/S})`. -/
theorem isIso_of_isBandedPullbackSquareComponent_postcompCartSquare
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {S Y : X _⦋0⦌}
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ_band : B_A ⥤ B)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (f_A g_A : (bandedGerbesPullback n χ φ_band) _⦋0⦌)
    (hf_A : (bandedGerbesIncl n χ φ_band).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl n χ φ_band).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (hBanded : isBandedPullbackSquareComponent n χ φ_band f_A g_A
      ((leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm)))) :
    IsIso φ := by
  have hpb :=
    isPullbackSquareComponent_of_isBandedPullbackSquareComponent hX n χ φ_band f_A g_A hBanded
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  unfold isPullbackSquareComponent at hpb
  rw [Equiv.apply_symm_apply, cartesianMorphisms_isIso_comp_iff,
    cartesianMorphisms_comp_iff (cartesianMorphisms_of_isIso _)] at hpb
  exact (cartesianMorphisms_postcompCartSquare_iff_isIso α g_slice b Ph φ).1 hpb

/-- **Unconditional identity-band → slice-isomorphism extraction (`n = m + 1 ≥ 1`):**
If `postcompCartSquare α g_slice b Ph φ` satisfies `#2301`'s `arrowIdentityBandPred`, then `IsIso φ`
holds unconditionally in `h(X_{/S})`, combining `#2301`'s `arrowIdentityBandPred_postcompCartSquare_iff`
and `#2293`'s `isIso_of_inducedSliceEndOfBanding_eq_id`. -/
theorem isIso_of_arrowIdentityBandPred_postcompCartSquare
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ_gm : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    {πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice)}
    {πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      A_S.val}
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    [cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).HomotopyCategory]
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (hPred :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
        α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
        (postcompCartSquare α g_slice b Ph φ)) :
    IsIso φ := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  have hEnd :
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
        hqgS hlimgS hgS₁ hgS₂ bandK
        (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
          A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
          hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ = 𝟙 _ :=
    (arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      b Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ).2 hPred
  have hgrp :
      grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS) =
      (hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂) :=
    grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS
  let bandK1 := gerbeBandingCastGrp πS.sourceTopos hgrp.symm bandK
  let bandgS1 := gerbeBandingCastGrp πS.sourceTopos hgrp.symm
    (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
      hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS))
  have ht_α : IsFinal (sliceAt X S)
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
  have hgS : IsGerbe (m + 1) (Ph.functor.app (op ⦋0⦌) g_slice) :=
    hφ ▸ isGerbe_inverseImage φ_gm hg
  have hEnd1 :
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      inducedSliceEndOfBanding πS.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
        hqgS hlimgS hgS₁ hgS₂ bandK1 bandgS1 φ = 𝟙 _ := by
    have hcast : ∀ {g₁ g₂ : GrpObj (HomotopyCategory.mk A_S.val)} (hg_eq : g₁ = g₂)
        (b₁ : @GerbeBanding _ _ πS.sourceTopos _ m _ A_S g₂ _ hqKS hlimKS _ _ hKS₁ hKS₂)
        (b₂ : @GerbeBanding _ _ πS.sourceTopos _ m _ A_S g₂ _ hqgS hlimgS _ _ hgS₁ hgS₂),
        @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S g₁ _ hqKS hlimKS _ _ hKS₁ hKS₂
          _ hqgS hlimgS _ _ hgS₁ hgS₂
          (gerbeBandingCastGrp πS.sourceTopos hg_eq.symm b₁)
          (gerbeBandingCastGrp πS.sourceTopos hg_eq.symm b₂) φ =
        @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S g₂ _ hqKS hlimKS _ _ hKS₁ hKS₂
          _ hqgS hlimgS _ _ hgS₁ hgS₂ b₁ b₂ φ := by
      rintro _ _ rfl _ _; rfl
    rw [hcast hgrp]
    exact hEnd
  exact isIso_of_inducedSliceEndOfBanding_eq_id πS.sourceTopos m α
    (Ph.functor.app (op ⦋0⦌) g_slice) ht_α hu_α hgS A_S (commGrpInverseImage πS A_comm)
    (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
    hqKS hlimKS hKS₁ hKS₂ hqgS hlimgS hgS₁ hgS₂ bandK1 bandgS1 φ hEnd1

/-- **Fiberwise marked-vertex agreement on `postcompCartSquare` (all slice morphisms `φ`, without
assuming `IsIso φ`):**
Given a slice pullback `(Ph, φ_gm, hφ, qgS, ...)` over `b` satisfying the minimal classifier
compatibility `hχ_fib` on slice isomorphisms, `isBandedPullbackSquareComponent` agrees with
`arrowIdentityBandPred` on `postcompCartSquare α g_slice b Ph φ` for **every** slice morphism `φ`. -/
theorem isBandedPullbackSquareComponent_postcompCartSquare_iff_arrowIdentityBandPred
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ_gm : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    {πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice)}
    {πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      A_S.val}
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    [cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).HomotopyCategory]
    (hχ_fib :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
          HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
        (hIso : IsIso φ),
        let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
          α g_slice b Ph f_u g_u hf_A hg_A φ hIso).choose
        isFixedBandComponent (m + 1) χ (Over.forget c₀) f_A g_A c_u ↔
          inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
            hqgS hlimgS hgS₁ hgS₂ bandK
            (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
              A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
              hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ = 𝟙 _)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice)) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A
      ((leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm))) ↔
      arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
        α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
        (postcompCartSquare α g_slice b Ph φ) := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  constructor
  · intro hBanded
    have hIso : IsIso φ :=
      isIso_of_isBandedPullbackSquareComponent_postcompCartSquare hX (m + 1) χ (Over.forget c₀)
        α g_slice b Ph f_A g_A hf_A hg_A φ hBanded
    have hEq := (isBandedPullbackSquareComponent_postcompCartSquare_iff_of_isIso hX (m + 1) c₀ χ
      α g_slice b Ph f_A g_A hf_A hg_A φ hIso).1 hBanded
    have hMark := isFixedBandComponent_over_iff hX (m + 1) c₀ χ f_A g_A
      ((existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
        α g_slice b Ph _ _ hf_A hg_A φ hIso).choose)
    have hEnd := (hχ_fib φ hIso).1 (hMark.2 hEq)
    exact (arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      b Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ).1 hEnd
  · intro hPred
    have hIso : IsIso φ :=
      isIso_of_arrowIdentityBandPred_postcompCartSquare hX m πS adjS A A_comm U_A_iso
        hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α g_slice hg
        hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg b Ph φ_gm hφ
        hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ hPred
    have hEnd := (arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      b Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ).2 hPred
    have hMark := isFixedBandComponent_over_iff hX (m + 1) c₀ χ f_A g_A
      ((existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
        α g_slice b Ph _ _ hf_A hg_A φ hIso).choose)
    have hEq := hMark.1 ((hχ_fib φ hIso).2 hEnd)
    exact (isBandedPullbackSquareComponent_postcompCartSquare_iff_of_isIso hX (m + 1) c₀ χ
      α g_slice b Ph f_A g_A hf_A hg_A φ hIso).2 hEq

/-- **Exact marked-vertex agreement `hP` (HTT Lemma 7.2.2.25, uniform for all `n = m + 1 ≥ 1`):**
For every component `c : π₀ (arrowMappingAmbient α g)`, the Level 3 fixed-band pullback-square
predicate `RelativeBandFunctor.isBandedPullbackSquareComponent` evaluated along
`q_arr = arrowMappingAmbientToLeftMapping α g ≫ eqToHom _` agrees with `#2301`'s
`compositionSummandOfHomPred (sectionArrow α) g arrowIdentityBandPred`, given only the minimal
fiberwise classifier-compatibility hypothesis `hχ_compat` on slice isomorphisms. -/
theorem isBandedPullbackSquareComponent_iff_compositionSummandOfHomPred
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (hχ_compat :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y),
        let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
        letI := d.cartesianMonoidal
        ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (d.pullback.functor.app (op ⦋0⦌) g_slice))
          (hIso : IsIso φ),
          let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
            α g_slice b d.pullback f_u g_u hf_A hg_A φ hIso).choose
          isFixedBandComponent (m + 1) χ (Over.forget c₀) f_A g_A c_u ↔
            inducedSliceEndOfBanding d.geometricMorphism.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandK
              (gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
                hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
                A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
                d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)) φ = 𝟙 _) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
    ∀ c : π₀ (arrowMappingAmbient α g),
      isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c) ↔
        compositionSummandOfHomPred (sectionArrow α) g Q_arr c := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  dsimp only
  intro c
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  let F := leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g
    (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c)
  obtain ⟨b, hb⟩ := exists_postcompCartSquare_of_arrowHom α g_slice F
  let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
  let Ph := d.pullback
  obtain ⟨φ, hF⟩ := hb Ph
  have hq_eq : mapπ₀ (arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom) c =
      (leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm)) := by
    apply (leftMappingSpaceComponentsEquiv _ _).injective
    rw [Equiv.apply_symm_apply, mapπ₀_comp_apply]
    change leftMappingSpaceComponentsEquiv _ _
      (mapπ₀ (eqToHom (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm))
        (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c)) = _
    rw [leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom hf_A.symm hg_A.symm, hF]
  rw [hq_eq, compositionSummandOfHomPred_iff_arrowMappingAmbientToLeftMapping]
  change _ ↔ arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
    α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg F
  rw [← hF]
  exact isBandedPullbackSquareComponent_postcompCartSquare_iff_arrowIdentityBandPred hX m πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α g_slice hg
    hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg c₀ χ f_A g_A hf_A hg_A
    b Ph d.geometricMorphism d.inverseImage_eq d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq
    (cartSliceGS := d.cartesianMonoidal) (hχ_compat b) φ

end MarkedVertexAgreement

/-! ## Section 3: Genuine fixed-band mapping-space equivalence for HTT Lemma 7.2.2.25 -/

section FixedBandMappingEquivalence

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Lemma 7.2.2.25 — Genuine fixed-band mapping-space equivalence (uniform for all
`n = m + 1 ≥ 1`, retaining `n = 1`):**
Given any `∞`-topos `X`, `n = m + 1 ≥ 1`, abelian group object `A` in `Disc(X)`, canonical slice
section `α : id_S ⟶ K_S` over `S` with basepoint-fibre group isomorphism
`iso_α : α^*(π_{m+1} K_S) ≅ A_S`, relative `(m + 1)`-gerbe `g_slice` in `X_{/Y}` banded by `A_Y`,
and any relative band classifier `χ : Gerb_{m+1}(X) ⟶ N(B)` with fixed target band `c₀ : B` and
banded vertices `f_A, g_A` of `Gerb^A_{m+1}(X)` over `targetPoint ≫ sectionArrow α` and
`overcategoryArrow Y g_slice` satisfying the minimal fiberwise classifier compatibility
`hχ_compat` on slice isomorphisms:

1. **Marked-vertex agreement `hP`:** `isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c) ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c` for all `c : π₀ (arrowMappingAmbient α g)`,
2. **Comparison to the genuine fixed-band mapping space:** `bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr : Z''_banded ⟶ leftMappingSpace f_A g_A` has a simplicial homotopy inverse,
3. **Comparison to `Map_X(S, Ỹ)`:** `(LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ θ' ≫ ev₀ : Z''_banded ⟶ leftMappingSpace S Ỹ` has a simplicial homotopy inverse, and
4. **Genuine fixed-band mapping-space equivalence:** there exists an explicit simplicial homotopy
   equivalence `e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S Ỹ`. -/
theorem exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos m (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (hχ_compat :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let ht_α : IsFinal (sliceAt X S)
          (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
        rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
      let bandK_S := gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y),
        let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
        letI := d.cartesianMonoidal
        ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (d.pullback.functor.app (op ⦋0⦌) g_slice))
          (hIso : IsIso φ),
          let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
            α g_slice b d.pullback f_u g_u hf_A hg_A φ hIso).choose
          isFixedBandComponent (m + 1) χ (Over.forget c₀) f_A g_A c_u ↔
            inducedSliceEndOfBanding d.geometricMorphism.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandK_S
              (gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
                hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
                A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
                d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)) φ = 𝟙 _) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let ht_α : IsFinal (sliceAt X S)
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
  let bandK_S :
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
    gerbeBandingCastGrp πS.sourceTopos
      (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
        (commGrpInverseImage πS A_comm)
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  let q_arr : arrowMappingAmbient α g ⟶
      leftMappingSpace
        ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
        ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A) :=
    arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
  let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
    α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
  let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
    fun c ↦ isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
  have hP : ∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c :=
    isBandedPullbackSquareComponent_iff_compositionSummandOfHomPred hX m πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α g_slice hg
      hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg c₀ χ f_A g_A hf_A hg_A hχ_compat
  have hSummand := (hasSimplicialHomotopyInverse_bandedGerbeMappingSummand hX m πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α
    hqKS hlimKS hKS₁ hKS₂ piK_S Pα iso_α hiso_α g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg).1
  have hq_triv : trivialKanFibrations q_arr :=
    trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_arrowMappingAmbientToLeftMapping α g)
      (trivialKanFibrations.of_isIso _)
  have hc_M : HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr) :=
    hasSimplicialHomotopyInverse_bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀)
      f_A g_A q_arr hq_triv
  have : (leftMappingSpace ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A)).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex _ _
  have : (LeanFormalizations.Quasicategories.componentSubcomplex
      (isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A) : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have : (leftMappingSpace f_A g_A).KanComplex :=
    isFibrant_of_fibration
      (leftMappingSpaceBandedGerbesOverArrowIso hX (m + 1) χ (Over.forget c₀) f_A g_A).hom
  have hOut := exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison α hα₀ g Q_arr
    hSummand P_banded hP
    (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr) hc_M
  exact ⟨hP, hc_M, hOut.1, hOut.2⟩

/-- **Direct specialization to `Band(X) = RelativeBand hX` and `Band_A(X) = FixedBand hX ht_X A_comm`
(HTT Notation 7.2.2.22 & Lemma 7.2.2.25, uniform for all `n = m + 1 ≥ 1`):**
Instantiates `exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25` with `B := RelativeBand hX`,
`c₀ := finalBandObject hX ht_X A_comm`, and `Over.forget c₀ = fixedBandForget hX ht_X A_comm`. -/
theorem exists_fixedBandMappingSpaceEquiv_relativeBand_lemma_7_2_2_25
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {t_X S Y : X _⦋0⦌}
    (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos m (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve (RelativeBand hX))
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (hχ_compat :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let ht_α : IsFinal (sliceAt X S)
          (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
        rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
      let bandK_S := gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
      let c₀ := finalBandObject hX ht_X A_comm
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y),
        let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
        letI := d.cartesianMonoidal
        ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (d.pullback.functor.app (op ⦋0⦌) g_slice))
          (hIso : IsIso φ),
          let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
            α g_slice b d.pullback f_u g_u hf_A hg_A φ hIso).choose
          isFixedBandComponent (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm)) f_A g_A c_u ↔
            inducedSliceEndOfBanding d.geometricMorphism.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandK_S
              (gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
                hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
                A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
                d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)) φ = 𝟙 _) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))
        f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))
        f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e :=
  exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25 hX m πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α hqKS hlimKS hKS₁ hKS₂
    piK_S Pα iso_α hiso_α g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg
    (finalBandObject hX ht_X A_comm) χ f_A g_A hf_A hg_A hχ_compat

end FixedBandMappingEquivalence

/-! ## Fixed coefficient transport along a supplied edge -/

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the entire endomorphism of the discrete coefficient on a supplied
slice edge and sphere cotensor, in every positive degree. -/
theorem inducedSliceEndOfBanding_coefficient_formula {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K' x' : X _⦋0⦌}
    (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K')
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK' : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K') (SSet.const A.val))
    (hlimK' : IsLimitDiagram qK')
    {πK₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K'}
    {πK₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
    (hK₁' : SSet.yonedaEquiv.symm πK₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₂' : SSet.yonedaEquiv.symm πK₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
    {qx' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx' : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x') (SSet.const A.val))
    (hlimx' : IsLimitDiagram qx')
    {πx₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) x'}
    {πx₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) A.val}
    (hx₁' : SSet.yonedaEquiv.symm πx₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₂' : SSet.yonedaEquiv.symm πx₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx')
    (bK' : GerbeBanding hX m K' A hqK' hlimK' hK₁' hK₂')
    (bx' : GerbeBanding hX m x' A hqx' hlimx' hx₁' hx₂')
    (f' : HomotopyCategory.mk K' ⟶ HomotopyCategory.mk x')
    {e' : Edge K' x'} (he' : homMk e' = f')
    (P' : SlicePullback (SSet.const K') (SSet.const x') (SSet.yonedaEquiv.symm e'.edge))
    {Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ' : simplicialJoinInr _ _ ≫ Q' = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e'))
    (hlim' : IsLimitDiagram Q')
    (hlim₀' : IsLimitDiagram (Q' ≫ arrowEndpoint X 0))
    (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint X 1)) :
    let J_K := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let J_x := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x' : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let θ := inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f'
    let a := constantSliceHomEquiv hX hKconn ((mem_fullSubcategory_obj_zero _ _).1 A.property)
      hqK' hlimK' hK₁' hK₂' hqK' hlimK' hK₁' hK₂' θ
    let π_K := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫ homMk πK₂'
    let π_x := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫ homMk πx₂'
    J_K.map bK'.iso.hom ≫ π_K ≫ a =
      canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
        J_x.map bx'.iso.hom ≫ π_x := by
  intro J_K J_x θ a π_K π_x
  let θ' := inducedSliceEndOfEdge hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
    bK' bx' P' hQ' hlim₀' hlim₁'
  have hθ : θ = θ' :=
    inducedSliceEndOfBanding_eq_of_edge hX hKconn A hqK' hlimK' hK₁' hK₂'
      hqx' hlimx' hx₁' hx₂' bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁'
  have ha : π_K ≫ a = J_K.map θ' ≫ π_K := by
    dsimp only [π_K, a]
    rw [Category.assoc, constantSliceHomEquiv_spec]
    rw [← Category.assoc, ← Category.assoc]
    rw [hθ]
    simp only [sliceSourceHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  have h := sliceSourceHom_inducedSliceEndOfEdge_comp hX A hqK' hlimK' hK₁' hK₂'
    hqx' hlimx' hx₁' hx₂' bK' bx' P' hQ' hlim₀' hlim₁'
  change J_K.map θ' ≫ π_K = J_K.map bK'.iso.inv ≫
    canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
      J_x.map bx'.iso.hom ≫ π_x at h
  rw [ha, h, ← J_K.map_comp_assoc, Iso.hom_inv_id, J_K.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of projected constant-coefficient marks over a base edge is
checked by pulling the target mark back to the source slice. -/
theorem projectedConstantMark_eq_iff {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y A : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    {v₀ : (sliceAt X S) _⦋0⦌} {v₁ : (sliceAt X Y) _⦋0⦌}
    (ψ : HomotopyCategory.mk v₀ ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v₁))
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = coprod.desc (SSet.const S) (SSet.const A))
    (hl₀ : IsLimitDiagram q₀)
    {p₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) S}
    {r₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) A}
    (hp₀ : SSet.yonedaEquiv.symm p₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₀)
    (hr₀ : SSet.yonedaEquiv.symm r₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₀)
    (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) Y)
    (r₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) A)
    (μ₀ : HomotopyCategory.mk v₀ ⟶ HomotopyCategory.mk (overcategoryVertex p₀))
    (μ₁ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk (overcategoryVertex p₁)) :
    let J₀ := simplicialOvercategoryProjection (SSet.const S)
    let J₁ := simplicialOvercategoryProjection (SSet.const Y)
    let k₀ := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₀)) ≫ homMk r₀
    let k₁ := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk r₁
    homotopyCategoryMap J₀ ψ ≫ homMk (P.edge v₁) ≫ homotopyCategoryMap J₁ μ₁ ≫ k₁ =
      homotopyCategoryMap J₀ μ₀ ≫ k₀ ↔
    ψ ≫ homotopyCategoryMap P.functor μ₁ ≫
      pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
  intro J₀ J₁ k₀ k₁
  let θ := pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  have hNat : homMk (P.edge v₁) ≫ homotopyCategoryMap J₁ μ₁ =
      homotopyCategoryMap J₀ (homotopyCategoryMap P.functor μ₁) ≫
        homMk (P.edge (overcategoryVertex p₁)) := by
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨t, rfl⟩ := exists_edge_of_homotopyCategory_hom μ₁
    exact P.homMk_edge_naturality t
  have hCoef : homotopyCategoryMap J₀ θ ≫ k₀ =
      homMk (P.edge (overcategoryVertex p₁)) ≫ k₁ :=
    sliceSourceHom_pullbackConstantSliceMap_comp P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  have hComp : homotopyCategoryMap J₀ ψ ≫ homMk (P.edge v₁) ≫ homotopyCategoryMap J₁ μ₁ ≫ k₁ =
      homotopyCategoryMap J₀ (ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ θ) ≫ k₀ := by
    rw [← Category.assoc (homMk (P.edge v₁)), hNat, Category.assoc, ← hCoef]
    simp only [homotopyCategoryMap_comp, Category.assoc]
  rw [hComp]
  let E := constantSliceRepresentableEquiv hq₀ hl₀ hp₀ hr₀ (HomotopyCategory.mk v₀)
  have hE : E (ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ θ) = E μ₀ ↔
      ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ θ = μ₀ := E.injective.eq_iff
  simpa only [E, J₀, k₀, θ, homotopyCategoryMap, constantSliceRepresentableEquiv_apply, Category.assoc] using hE

/-! ## Relative circle apex marks in degree one -/

/-- The relative circle cotensor is computed as a limit of the circle
with its constant map to the base of the gerbe. -/
abbrev relativeCircleShape : SSet.{u + 1} :=
  simplicialJoin (∂Δ[2] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})

/-- Collapse the circle to the source and the cone point to the target
of the arrow presenting a relative gerbe. -/
def relativeCircleShapeProjection : relativeCircleShape.{u} ⟶ (Δ[1] : SSet.{u + 1}) :=
  simplicialJoinBifunctor.map
      (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
    (simplicialJoinStdIso 0 0).hom

/-- The coherent family of relative circle diagrams on degree-one gerbes. -/
def relativeCircleDiagram (X : SSet.{u + 1}) [X.Quasicategory] :
    relativeCircleShape.{u} ⟶ (ihom (unbandedGerbes X 1 : SSet.{u + 1})).obj X :=
  relativeCircleShapeProjection ≫
    curry ((β_ (unbandedGerbes X 1 : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
      uncurry (unbandedGerbesIncl X 1))

set_option backward.isDefEq.respectTransparency false in
/-- A coherent choice of limits of the relative circle diagrams. -/
theorem exists_relativeCircleLimitCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ q : simplicialLeftCone relativeCircleShape.{u} ⟶
        (ihom (unbandedGerbes X 1 : SSet.{u + 1})).obj X,
      simplicialLeftConeDiagram.app relativeCircleShape.{u} ≫ q = relativeCircleDiagram X ∧
      IsLimitDiagram q ∧
      ∀ f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex f X) := by
  let : relativeCircleShape.{u}.Finite :=
    ⟨Finite.of_injective _ (simplicialJoinNondegenerateEmbedding
      (∂Δ[2] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).injective⟩
  exact exists_pointwiseLimitDiagram (relativeCircleDiagram X) fun f ↦
    hX.connectivityAmbient.exists_isLimitDiagram _ (relativeCircleDiagram X ≫ evalAtVertex f X)

/-- The limit apex of the relative circle, coherently in the gerbe. -/
def relativeCircleApexMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (unbandedGerbes X 1 : SSet.{u + 1}) ⟶ X :=
  (SSet.functionSpaceVertexEquiv _ _).symm
    (limitConeApex (exists_relativeCircleLimitCone hX).choose)

/-- For marking a degree-one gerbe by a map from its relative circle apex to
a fixed coefficient, the classifier lands in the nerve of the homotopy
category of the topos. -/
def relativeCircleMarkingClassifier {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (unbandedGerbes X 1 : SSet.{u + 1}) ⟶ nerve X.HomotopyCategory :=
  relativeCircleApexMap hX ≫ nerveAdjunction.unit.app X

/-- The chosen limit cone computes the value of the apex map at a gerbe. -/
theorem relativeCircleApexMap_vertex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    (relativeCircleApexMap hX).app (op ⦋0⦌) f =
      limitConeApex ((exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X) := by
  unfold relativeCircleApexMap
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

theorem relativeCircleMarkingClassifier_obj {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    (functorOfMapToNerve (relativeCircleMarkingClassifier hX)).obj (HomotopyCategory.mk f) =
      HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) := by
  rw [functorOfMapToNerve_obj_mk]
  exact nerveAdjunction_unit_vertex _

/-- The classifier sends the original coherent edge to its map of relative
circle apexes in the homotopy category. -/
theorem relativeCircleMarkingClassifier_map_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    eqToHom (relativeCircleMarkingClassifier_obj hX f).symm ≫
      (functorOfMapToNerve (relativeCircleMarkingClassifier hX)).map (homMk s) ≫
        eqToHom (relativeCircleMarkingClassifier_obj hX g) =
      homMk (s.map (relativeCircleApexMap hX)) := by
  have hmap := SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk
    ((SSet.truncation 2).map (relativeCircleMarkingClassifier hX)) s
  change (functorOfMapToNerve (relativeCircleMarkingClassifier hX)).map (homMk s) =
    nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX)) at hmap
  rw [hmap]
  suffices h : ComposableArrows.mk₁ (nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX))) =
      ComposableArrows.mk₁ (homMk (s.map (relativeCircleApexMap hX))) by
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (congrArg ComposableArrows.arrowEquiv h)
    change nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX)) =
      eqToHom _ ≫ homMk (s.map (relativeCircleApexMap hX)) ≫ eqToHom _ at h
    rw [h]
    have cancelTransport {a a' b b' : X.HomotopyCategory}
        (ha : a' = a) (hb : b' = b) (k : a ⟶ b) :
        eqToHom ha.symm ≫ (eqToHom ha ≫ k ≫ eqToHom hb.symm) ≫ eqToHom hb = k := by
      subst a' b'
      simp
    exact cancelTransport (relativeCircleMarkingClassifier_obj hX f)
      (relativeCircleMarkingClassifier_obj hX g) _
  refine (nerve.mk₁_homEquiv_apply _).trans ?_
  have h : (s.map (relativeCircleMarkingClassifier hX)).edge =
      ComposableArrows.mk₁ (homMk (Edge.mk' (s.map (relativeCircleApexMap hX)).edge)) :=
    nerveAdjunction_unit_edge _
  refine (congrArg (fun x : ComposableArrows X.HomotopyCategory 1 ↦ ComposableArrows.mk₁ x.hom) h).trans ?_
  rw [ComposableArrows.mk₁_hom]
  have mk_hom {x y : X _⦋0⦌} (t : Edge x y) :
      ComposableArrows.mk₁ (homMk (Edge.mk' t.edge)) = ComposableArrows.mk₁ (homMk t) := by
    obtain ⟨_, rfl, rfl⟩ := t
    rfl
  exact mk_hom _

/-- The simplicial pullback of relative circle apex marks with target `A`.
A degree-one fixed-band vertex is represented by a mark obtained from its
group banding after relative discrete truncation. -/
abbrev relativeCircleMarks {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (A : X.HomotopyCategory) : SSet.{u + 1} :=
  bandedGerbesPullback 1 (relativeCircleMarkingClassifier hX) (Over.forget A)

/-- A marked vertex determines a morphism from its relative circle apex to
the fixed coefficient. -/
def relativeCircleMarkOfVertex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (A : X.HomotopyCategory)
    (a : (relativeCircleMarks hX A) _⦋0⦌) :
    let χ := relativeCircleMarkingClassifier hX
    let f := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a
    HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A := by
  intro χ f
  let fMark : Over A := ((pullback.snd χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a).obj 0
  have h : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) = fMark.left :=
    congrArg (fun x : (nerve X.HomotopyCategory) _⦋0⦌ ↦ x.obj 0)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget A))) (op ⦋0⦌)) a)
  exact eqToHom ((relativeCircleMarkingClassifier_obj hX f).symm.trans h) ≫ fMark.hom

set_option backward.isDefEq.respectTransparency false in
/-- For the relative circle model, the actual marked component condition on
the original coherent edge is equality of the two maps from its source apex
to the fixed coefficient. -/
theorem isFixedBandComponent_relativeCircle_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (A : X.HomotopyCategory)
    (a b : (relativeCircleMarks hX A) _⦋0⦌) :
    letI : InnerFibration (unbandedGerbesTarget X 1) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_unbandedGerbesTarget hX 1)).1.innerFibration
    letI : (unbandedGerbes X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (unbandedGerbesTarget X 1)
    let χ := relativeCircleMarkingClassifier hX
    let f := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a
    let g := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) b
    ∀ (s : Edge f g),
      isFixedBandComponent 1 χ (Over.forget A) a b
        ((leftMappingSpaceComponentsEquiv f g).symm (homMk s)) ↔
      homMk (s.map (relativeCircleApexMap hX)) ≫ relativeCircleMarkOfVertex hX A b =
        relativeCircleMarkOfVertex hX A a := by
  intro χ f g s
  let : InnerFibration (unbandedGerbesTarget X 1) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget hX 1)).1.innerFibration
  let : (unbandedGerbes X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget X 1)
  refine (isFixedBandComponent_over_iff hX 1 A χ a b
    ((leftMappingSpaceComponentsEquiv f g).symm (homMk s))).trans ?_
  dsimp only
  rw [Equiv.apply_symm_apply, ← relativeCircleMarkingClassifier_map_edge]
  dsimp only [relativeCircleMarkOfVertex]
  have compare {p q p' q' l r : X.HomotopyCategory}
      (hp : p = p') (hq : q = q') (hl : p = l) (hr : q = r)
      (k : p ⟶ q) (lMark : l ⟶ A) (rMark : r ⟶ A) :
      eqToHom hl.symm ≫ k ≫ eqToHom hr ≫ rMark = lMark ↔
        (eqToHom hp.symm ≫ k ≫ eqToHom hq) ≫ (eqToHom (hq.symm.trans hr) ≫ rMark) =
          eqToHom (hp.symm.trans hl) ≫ lMark := by
    subst p' q' l r
    simp
  have hMark (v : (relativeCircleMarks hX A) _⦋0⦌) :
      (functorOfMapToNerve χ).obj (HomotopyCategory.mk
        ((pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) v)) =
        (((pullback.snd χ (nerveMap (Over.forget A))).app (op ⦋0⦌) v).obj 0).left :=
    congrArg (fun x : (nerve X.HomotopyCategory) _⦋0⦌ ↦ x.obj 0)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget A))) (op ⦋0⦌)) v)
  exact compare (relativeCircleMarkingClassifier_obj hX f) (relativeCircleMarkingClassifier_obj hX g)
    (hMark a) (hMark b) _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- At a gerbe, the relative circle diagram is the ambient diagram of
the constant circle diagram in the slice over its base. -/
theorem relativeCircleDiagram_atVertex {X : SSet.{u + 1}} [X.Quasicategory]
    (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    relativeCircleDiagram X ≫ evalAtVertex f X =
      overcategoryJoinDiagram (SSet.const S)
        (SSet.const v : (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S) := by
  intro S v
  let ι := unbandedGerbesIncl X 1
  let j := (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u + 1}))
  have hconst : (SSet.const v : (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S) =
      j ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hr : overcategoryJoinDiagram (SSet.const S) (SSet.yonedaEquiv.symm v) =
      (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm (arrowVertexEdge (ι.app (op ⦋0⦌) f)).edge := by
    change ((simplicialOvercategoryHomEquiv (SSet.const S) (Δ[0] : SSet.{u + 1}))
      (SSet.yonedaEquiv.symm v)).val = _
    rw [← simplicialOvercategoryVertexEquiv_apply_val]
    have hEdge : (overVertexEdgeStruct S v).edge = (arrowVertexEdge (ι.app (op ⦋0⦌) f)).edge :=
      overVertexEdgeStruct_overcategoryVertex _
    rw [← hEdge]
    change _ = (simplicialJoinStdIso 0 0).hom ≫
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge S v))
    rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]
  rw [hconst, overcategoryJoinDiagram_comp, hr, ← Category.assoc]
  change _ = relativeCircleShapeProjection ≫
    SSet.yonedaEquiv.symm (arrowVertexEdge (ι.app (op ⦋0⦌) f)).edge
  unfold relativeCircleDiagram
  rw [Category.assoc, comp_evalAtVertex, uncurry_curry, ← Category.assoc (lift _ _)]
  congr 1
  rw [Category.assoc, lift_braiding_hom_assoc]
  have hι : (SSet.const f : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ ι =
      SSet.yonedaEquiv.symm (ι.app (op ⦋0⦌) f) := by rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  have hLift : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const f) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const f : (Δ[0] : SSet.{u + 1}) ⟶ _)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [hLift, Category.assoc, ← uncurry_natural_left, hι]
  exact (Equiv.symm_apply_apply _ _).symm

/-- A degree-one gerbe has a circle limit cone in its actual slice whose
ambient cone is the coherent cone chosen for the marking classifier. -/
theorem exists_relativeCircleLimitCone_in_slice {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    ∃ q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S,
      simplicialJoinInr _ _ ≫ q = SSet.const v ∧
      overcategoryAmbientCone (SSet.const S) q =
        (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X ∧
      IsLimitDiagram q := by
  intro S v
  have h₁ := (exists_relativeCircleLimitCone hX).choose_spec.1
  have hlim := (exists_relativeCircleLimitCone hX).choose_spec.2.2 f
  refine exists_limitDiagram_overcategory _ _ ?_ hlim
  change (simplicialLeftConeDiagram.app relativeCircleShape ≫
    ((exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X)) = _
  rw [← Category.assoc, h₁]
  exact relativeCircleDiagram_atVertex f

set_option backward.isDefEq.respectTransparency false in
private theorem limitConeApex_overcategoryAmbientCone {X K L : SSet.{u + 1}} (p : L ⟶ X)
    (q : simplicialLeftCone K ⟶ simplicialOvercategory p) :
    limitConeApex (overcategoryAmbientCone p q) =
      (simplicialOvercategoryProjection p).app (op ⦋0⦌) (limitConeApex q) := by
  change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ overcategoryAmbientCone p q) =
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))
  rw [← SSet.yonedaEquiv_comp, overcategoryAmbientCone_eq]
  congr 1
  have aux (U V W : SSet.{u + 1}) :
      LeanFormalizations.Quasicategories.simplicialJoinInl U
          (LeanFormalizations.Quasicategories.simplicialJoin V W) ≫ (simplicialJoinAssociator U V W).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl U V ≫
          LeanFormalizations.Quasicategories.simplicialJoinInl
            (LeanFormalizations.Quasicategories.simplicialJoin U V) W := by
    rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinInl_comp_associator,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  exact calc
    _ = (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ simplicialJoinInl _ L) ≫
          overcategoryJoinDiagram p q :=
      congrArg (· ≫ overcategoryJoinDiagram p q) (aux (Δ[0] : SSet.{u + 1}) K L)
    _ = _ := by
      rw [Category.assoc, simplicialJoinInl_overcategoryJoinDiagram, Category.assoc]
      rfl

/-- The classifier apex projects from any slice cone with the specified
ambient cone. The hypothesis fixes the cone maps as well as the apex. -/
theorem relativeCircleApex_eq_of_ambientCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {S : X _⦋0⦌} {q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S}
    (hq : overcategoryAmbientCone (SSet.const S) q =
      (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X) :
    (relativeCircleApexMap hX).app (op ⦋0⦌) f =
      (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) (limitConeApex q) := by
  exact (relativeCircleApexMap_vertex hX f).trans
    ((congrArg limitConeApex hq.symm).trans (limitConeApex_overcategoryAmbientCone _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise relative circle apex has the projection of a genuine
circle-cotensor limit in the slice as its vertex. -/
theorem exists_relativeCircleApex_in_slice {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    ∃ q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S,
      simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q ∧
      (relativeCircleApexMap hX).app (op ⦋0⦌) f =
        (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) (limitConeApex q) := by
  intro S v
  obtain ⟨q, hq, hamb, hlim⟩ := exists_relativeCircleLimitCone_in_slice hX f
  exact ⟨q, hq, hlim, relativeCircleApex_eq_of_ambientCone hX f hamb⟩

/-- Restrict the coherent relative circle limit cone to a gerbe edge. -/
def relativeCircleLimitCone_onEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    simplicialLeftCone relativeCircleShape.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  (exists_relativeCircleLimitCone hX).choose ≫ (pre (SSet.yonedaEquiv.symm s.edge)).app X

private theorem relativeCircleLimitCone_onEdge_eval {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) (i : Fin 2) :
    relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint X i =
      (exists_relativeCircleLimitCone hX).choose ≫
        evalAtVertex ((SSet.yonedaEquiv.symm s.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) X := by
  have h : evalAtVertex (stdSimplex.obj₀Equiv.symm i) X = arrowEndpoint X i := by
    rw [← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex, uncurry_id_eq_ev,
      LeanFormalizations.Quasicategories.arrowEndpoint]
    congr 1
  rw [← h, relativeCircleLimitCone_onEdge, Category.assoc, pre_app_comp_evalAtVertex]

/-- The endpoint diagrams are the same coherent cones chosen at the
source and target gerbes. -/
theorem relativeCircleLimitCone_onEdge_endpoints {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint X 0 =
      (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X ∧
    relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint X 1 =
      (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex g X := by
  constructor
  · rw [relativeCircleLimitCone_onEdge_eval, SlicePullback.edge_app_zero]
  · rw [relativeCircleLimitCone_onEdge_eval, SlicePullback.edge_app_one]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCircleLimitCone_onEdge_base {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    simplicialLeftConeDiagram.app relativeCircleShape.{u} ≫ relativeCircleLimitCone_onEdge hX s =
      relativeCircleDiagram X ≫ (pre (SSet.yonedaEquiv.symm s.edge)).app X := by
  rw [relativeCircleLimitCone_onEdge, ← Category.assoc, (exists_relativeCircleLimitCone hX).choose_spec.1]

set_option backward.isDefEq.respectTransparency false in
theorem relativeCircleLimitCone_onEdge_isLimit {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    IsLimitDiagram (relativeCircleLimitCone_onEdge hX s) := by
  apply isLimitDiagram_functor_of_pointwise
  intro x
  rw [relativeCircleLimitCone_onEdge, Category.assoc, pre_app_comp_evalAtVertex]
  exact (exists_relativeCircleLimitCone hX).choose_spec.2.2 _

set_option backward.isDefEq.respectTransparency false in
theorem relativeCircleLimitCone_onEdge_base_diagram {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    simplicialLeftConeDiagram.app relativeCircleShape.{u} ≫ relativeCircleLimitCone_onEdge hX s =
      relativeCircleShapeProjection ≫
        curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
          uncurry (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1)) := by
  rw [relativeCircleLimitCone_onEdge_base, relativeCircleDiagram, Category.assoc, curry_pre_app,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the coherent relative circle cone recovers the original
edge's map on apexes, as a literal edge of the topos. -/
theorem relativeCircleApexMap_edge_eq_coneApex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    (arrowVertexEdge (limitConeApex (relativeCircleLimitCone_onEdge hX s))).edge =
      (s.map (relativeCircleApexMap hX)).edge := by
  let v := limitConeApex (exists_relativeCircleLimitCone hX).choose
  let e := SSet.yonedaEquiv.symm s.edge
  have hv : limitConeApex (relativeCircleLimitCone_onEdge hX s) =
      (SSet.functionSpaceVertexEquiv _ _) (e ≫ relativeCircleApexMap hX) := by
    have hv' := SSet.functionSpaceVertexEquiv_pre e (relativeCircleApexMap hX)
    change ((pre e).app X).app (op ⦋0⦌) ((SSet.functionSpaceVertexEquiv _ _)
      ((SSet.functionSpaceVertexEquiv _ _).symm v)) = _ at hv'
    rw [Equiv.apply_symm_apply] at hv'
    exact (SSet.yonedaEquiv_comp _ _).trans hv'
  rw [hv, arrowVertexEdge_edge_eq, BandedGerbeCompatibility.arrowVertexEquiv_functionSpaceVertexEquiv,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]

end

end HigherToposTheory.BandedGerbeFixedBandBridge
