module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import all HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Undercategories of small diagrams of compact objects

Two inputs for [HTT Lemma 5.4.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=461)
(April 2017, printed p. 443), at any regular cardinal `κ`.

* `isKappaCompactLeftFibration_undercategory_of_compact`. For a `κ`-small diagram `p : K ⟶ C`
  of `κ`-compact objects, `C_{p/} ⟶ C` is a `κ`-compact left fibration in the sense of
  HTT Definition 5.3.4.5. The diagram `p` is a compact object of `Fun(K, C)`, and the fat model
  of `C_{p/}` is the pullback of the arrows out of `p` along the constant diagrams
  `C ⟶ Fun(K, C)`, which preserve `κ`-filtered colimits.
* `IsKappaCompactLeftFibration.exists_edge_from_stage`. An object of a `κ`-compact left fibration
  over a small `κ`-filtered colimit receives an edge from an object over a vertex of the diagram.
  The restriction of the left fibration to the diagram meets every connected component of its
  restriction to the colimit cone. The property of receiving such an edge is constant on
  components, because an edge of a right cone out of the cone point is degenerate.

The diagrams, the shapes and the quasicategories lie in `SSet.{u}`, the filtered shapes are
`w`-small, and the cardinal has an independent universe.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-! ### The undercategory of a diagram as a pullback of the undercategory of a point -/

/-- Transpose a family of cylinders in `C` to a family of arrows in the functor quasicategory. -/
private def arrowTranspose {T : SSet.{u}} (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C) :
    T ⟶ (ihom Δ[1]).obj ((ihom K).obj C) :=
  curry (curry ((α_ K Δ[1] T).inv ≫ uncurry e))

private theorem comp_arrowTranspose {S T : SSet.{u}} (f : S ⟶ T)
    (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C) : f ≫ arrowTranspose e = arrowTranspose (f ≫ e) := by
  rw [arrowTranspose, arrowTranspose, ← curry_natural_left, ← curry_natural_left,
    uncurry_natural_left]
  simp

private def arrowUntranspose {T : SSet.{u}} (e : T ⟶ (ihom Δ[1]).obj ((ihom K).obj C)) :
    T ⟶ (ihom (K ⊗ Δ[1])).obj C :=
  curry ((α_ K Δ[1] T).hom ≫ uncurry (uncurry e))

private theorem arrowUntranspose_transpose {T : SSet.{u}} (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C) :
    arrowUntranspose (arrowTranspose e) = e := by
  simp [arrowUntranspose, arrowTranspose]

private theorem arrowTranspose_untranspose {T : SSet.{u}}
    (e : T ⟶ (ihom Δ[1]).obj ((ihom K).obj C)) : arrowTranspose (arrowUntranspose e) = e := by
  simp [arrowUntranspose, arrowTranspose]

private def arrowTransposeIso (K C : SSet.{u}) :
    (ihom (K ⊗ Δ[1])).obj C ≅ (ihom Δ[1]).obj ((ihom K).obj C) where
  hom := arrowTranspose (𝟙 _)
  inv := arrowUntranspose (𝟙 _)
  hom_inv_id := by
    have h : Function.Injective (arrowTranspose (K := K) (C := C) (T := (ihom (K ⊗ Δ[1])).obj C)) :=
      Function.LeftInverse.injective arrowUntranspose_transpose
    apply h
    rw [← comp_arrowTranspose, arrowTranspose_untranspose, Category.comp_id]
  inv_hom_id := by
    rw [comp_arrowTranspose, Category.comp_id, arrowTranspose_untranspose]

private theorem arrowTranspose_endpoint {T : SSet.{u}} (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C)
    (i : Fin 2) : arrowTranspose e ≫ arrowEndpoint ((ihom K).obj C) i =
      e ≫ (pre (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))).app C := by
  apply uncurry_injective
  rw [arrowTranspose, curry_arrowEndpoint, uncurry_natural_left, uncurry_curry, uncurry_pre_app,
    ← Category.assoc]
  congr 1

private theorem constant_eq_const (p : K ⟶ C) :
    curry (fst K C ≫ p) = SSet.const (SSet.yonedaEquiv (diagramPoint p)) := by
  have h : SSet.const (SSet.yonedaEquiv (diagramPoint p)) =
      stdSimplex.isTerminalObj₀.from C ≫ diagramPoint p := by
    conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply (diagramPoint p),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
  simp

/-- The fat undercategory of a diagram is the pullback, along the constant diagrams, of the arrows
out of the corresponding vertex of the functor quasicategory. -/
private theorem exists_isPullback_fixedSourceArrows (p : K ⟶ C) :
    ∃ m : fatUndercategory p ⟶ fixedSourceArrows (SSet.yonedaEquiv (diagramPoint p)),
      IsPullback m (fatUndercategoryProjection p)
        (fixedSourceArrowsTarget (SSet.yonedaEquiv (diagramPoint p))) (curry (snd K C)) := by
  have hθ : (arrowTransposeIso K C).hom ≫ arrowEndpoints ((ihom K).obj C) =
      fatSliceEndpointRestrictions K C := by
    rw [arrowEndpoints, CartesianMonoidalCategory.comp_lift]
    change lift (arrowTranspose (𝟙 _) ≫ _) (arrowTranspose (𝟙 _) ≫ _) = _
    rw [arrowTranspose_endpoint, arrowTranspose_endpoint, Category.id_comp, Category.id_comp]
    rfl
  have hδ : curry (snd K C) ≫ lift (SSet.const (SSet.yonedaEquiv (diagramPoint p))) (𝟙 _) =
      fatUndercategoryEndpointValues p := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
      ← constant_eq_const]
    rfl
  have big : IsPullback (fatUndercategoryCylinder p ≫ (arrowTransposeIso K C).hom)
      (fatUndercategoryProjection p) (arrowEndpoints ((ihom K).obj C))
      (curry (snd K C) ≫ lift (SSet.const (SSet.yonedaEquiv (diagramPoint p))) (𝟙 _)) :=
    (isPullback_fatUndercategoryEndpoints p).flip.of_iso (Iso.refl _) (arrowTransposeIso K C)
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using hθ.symm)
      (by simpa using hδ.symm)
  exact ⟨_, IsPullback.of_right' big (isPullback_fixedSourceArrowsTarget _)⟩

/-! ### Compactness -/

private theorem constantDiagram_eval (x : K _⦋0⦌) :
    curry (snd K C) ≫ evalAtVertex x C = 𝟙 C := by
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- The constant diagrams form a `κ`-continuous functor. -/
theorem HasSmallKappaFilteredColimits.isSmallKappaContinuous_constantDiagram
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (K : SSet.{u}) :
    IsSmallKappaContinuous.{u, v, w} (curry (snd K C) : C ⟶ (ihom K).obj C) κ where
  domain := hC
  codomain := (hC.diagramCategory K).quasicategory
  preserves_colimit {L} _ _ c hc := by
    let : C.Quasicategory := hC.quasicategory
    have e (x : K _⦋0⦌) : (c ≫ curry (snd K C)) ≫ evalAtVertex x C = c := by
      rw [Category.assoc, constantDiagram_eval, Category.comp_id]
    have h (x : K _⦋0⦌) : IsColimitDiagram ((c ≫ curry (snd K C)) ≫ evalAtVertex x C) :=
      (e x).symm ▸ hc
    exact (isColimitDiagram_functorSimplicialSet_iff _
      (fun x ↦ ⟨_, (Category.assoc _ _ _).symm, h x⟩)).2 h

/-- The two undercategories of a diagram are equivalent left fibrations. -/
private theorem fatUndercategory_zigzag [C.Quasicategory] (p : K ⟶ C) :
    LeftFibrationCovariantZigzag (Over.mk (simplicialUndercategoryProjection p))
      (Over.mk (fatUndercategoryProjection p)) := by
  refine LeftFibrationCovariantZigzag.of_vertexFibres
    (Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p))
    fun x ↦ ?_
  have e : ((Over.pullback x).map (Over.homMk (U := Over.mk (simplicialUndercategoryProjection p))
      (V := Over.mk (fatUndercategoryProjection p)) (fatUndercategoryComparison p)
      (fatUndercategoryComparison_projection p))).left = fatUndercategoryFiberComparison p x := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (fatUndercategoryFiberComparison_fst p x).symm
    · exact (pullback.lift_snd _ _ _).trans (fatUndercategoryFiberComparison_snd p x).symm
  rw [e]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p x)

private theorem isKappaCompactLeftFibration_undercategory_iff_fat [C.Quasicategory]
    {κ : Cardinal.{v}} (p : K ⟶ C) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) ↔
      IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (fatUndercategoryProjection p)) :=
  (fatUndercategory_zigzag p).isKappaCompactLeftFibration_iff
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p))

private theorem IsKappaCompactLeftFibration.of_iso {κ : Cardinal.{v}} {P Q : Over C} (e : P ≅ Q)
    (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) :
    IsKappaCompactLeftFibration.{u, v, w} κ Q := by
  have z := LeftFibrationCovariantZigzag.of_iso e.symm hP.2.1
  have hQ : leftFibrations Q.hom :=
    (leftFibrations.arrow_mk_iso_iff
      (Arrow.isoMk ((Over.forget C).mapIso e) (Iso.refl _) (by simp))).1 hP.2.1
  exact (z.isKappaCompactLeftFibration_iff hQ hP.2.1).2 hP

/-- The undercategory of a `κ`-small diagram of `κ`-compact objects is a `κ`-compact left
fibration. No colimit of the diagram is assumed to exist. -/
theorem isKappaCompactLeftFibration_undercategory_of_compact
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) k)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := (hC.diagramCategory K).quasicategory
  have h₀ := isSmallKappaCompact_diagramPoint_of_vertexwise hC hK p hp
  rw [← diagramPoint_eq_functionSpaceDiagramPoint] at h₀
  have h₁ := (isKappaCompactLeftFibration_undercategory_iff_fat _).1
    ((isKappaCompactObject_iff_isKappaCompactLeftFibration _).1 h₀)
  let x : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C := SSet.const (SSet.yonedaEquiv (diagramPoint p))
  have h₂ : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (fixedSourceArrowsTarget (SSet.yonedaEquiv x))) :=
    h₁.of_iso (Over.isoMk (fatUndercategoryPointIso x) (fatUndercategoryPointIso_hom_target x))
  have hx : SSet.yonedaEquiv x = SSet.yonedaEquiv (diagramPoint p) := by
    exact congrArg SSet.yonedaEquiv ((SSet.yonedaEquiv_symm_zero _).symm.trans
      (Equiv.symm_apply_apply _ _))
  rw [hx] at h₂
  obtain ⟨m, hm⟩ := exists_isPullback_fixedSourceArrows p
  apply (isKappaCompactLeftFibration_undercategory_iff_fat p).2
  refine (h₂.baseChange (hC.isSmallKappaContinuous_constantDiagram K)).of_iso
    (Over.isoMk hm.isoPullback.symm ?_)
  simp

/-! ### Descending an object over a filtered colimit to a finite stage -/

private theorem exists_edge_comp {X : SSet.{u}} [X.Quasicategory] {a b c : X _⦋0⦌}
    (e : SSet.Edge a b) (d : SSet.Edge b c) : Nonempty (SSet.Edge a c) :=
  ⟨(exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk d)).choose⟩

private theorem exists_retraction_of_degenerate {X : SSet.{u}} {a b : X _⦋0⦌}
    (e : SSet.Edge a b) (he : e.edge = X.σ 0 a) :
    ∃ d : SSet.Edge b a, Nonempty (SSet.Edge.CompStruct e d (.id a)) := by
  obtain rfl : a = b := by
    rw [← e.tgt_eq, he]
    exact (ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 0)) a).symm
  obtain rfl : e = .id a := SSet.Edge.ext he
  exact ⟨.id a, ⟨.idCompId a⟩⟩

private theorem hom_interval_eq_const (g : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (hg : stdSimplex.δ (1 : Fin 2) ≫ g = stdSimplex.δ (0 : Fin 2)) :
    g = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
  have h₀ : (SSet.yonedaEquiv g) 0 = 1 := by
    have h := congrArg SSet.yonedaEquiv hg
    rw [stdSimplex.yonedaEquiv_δ_comp] at h
    exact DFunLike.congr_fun h 0
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  ext i
  have hm : (SSet.yonedaEquiv g) 0 ≤ (SSet.yonedaEquiv g) i :=
    stdSimplex.monotone_apply _ (Fin.zero_le i)
  rw [h₀] at hm
  have : (SSet.yonedaEquiv g) i = 1 := le_antisymm (Fin.le_last _) hm
  rw [this]
  rfl

/-- An edge of a cone starting at the cone point is degenerate. -/
private theorem edge_from_conePoint {K : SSet.{u}} {v w : (simplicialJoin K Δ[0]) _⦋0⦌}
    (e : SSet.Edge v w)
    (hv : v = simplicialRightConeVertex K) :
    e.edge = (simplicialJoin K Δ[0]).σ 0 v := by
  subst hv
  let s : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K Δ[0] := SSet.yonedaEquiv.symm e.edge
  have hs : stdSimplex.δ (1 : Fin 2) ≫ s = simplicialJoinInr K Δ[0] := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have hcol : s ≫ simplicialJoinColor K Δ[0] =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
    apply hom_interval_eq_const
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans
      ((simplicialJoinInr_color K Δ[0]).trans ?_))
    exact (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  have hf : s = stdSimplex.σ (0 : Fin 1) ≫ simplicialJoinInr K Δ[0] := by
    rw [← (isPullback_simplicialJoinInr_color K Δ[0]).lift_fst s _ hcol]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := congrArg SSet.yonedaEquiv hf
  rw [stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply] at this
  exact this

/-- **Descent to a stage.** Let `P` be a `κ`-compact left fibration over `C` and let `x` be the
colimit of a small `κ`-filtered diagram. Every object of `P` over `x` receives an edge from an
object of `P` over some vertex of the diagram. -/
theorem IsKappaCompactLeftFibration.exists_edge_from_stage {κ : Cardinal.{v}} {P : Over C}
    (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C)
    (hc : IsColimitDiagram c) (z : P.left _⦋0⦌)
    (e : SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk (P.hom.app (op ⦋0⦌) z)) :
    ∃ (k : K _⦋0⦌) (z' : P.left _⦋0⦌), P.hom.app (op ⦋0⦌) z' =
      c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) ∧
        Nonempty (SSet.Edge z' z) := by
  let : C.Quasicategory := hP.1.quasicategory
  have hl : IsLeftFibration P.hom := (isLeftFibration_iff_leftFibrations _).2 hP.2.1
  let : P.left.Quasicategory := by
    let : InnerFibration P.hom := ⟨leftFibrations_le_innerFibrations _ hP.2.1⟩
    exact quasicategory_of_innerFibration P.hom
  let G := pullback P.hom c
  let q₁ : G ⟶ P.left := pullback.fst P.hom c
  let q₂ : G ⟶ simplicialRightCone K := pullback.snd P.hom c
  have hq : q₁ ≫ P.hom = q₂ ≫ c := pullback.condition
  have hq₀ {n : SimplexCategoryᵒᵖ} (w : G.obj n) :
      P.hom.app n (q₁.app n w) = c.app n (q₂.app n w) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hq n) w
  let W (w : G _⦋0⦌) : Prop := ∃ (k : K _⦋0⦌) (z' : P.left _⦋0⦌), P.hom.app (op ⦋0⦌) z' =
    c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) ∧
      Nonempty (SSet.Edge z' (q₁.app _ w))
  have hW₀ (w : G _⦋0⦌) (k : K _⦋0⦌)
      (hk : (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k = q₂.app _ w) : W w :=
    ⟨k, _, (hq₀ w).trans (congrArg (c.app _) hk.symm), ⟨.id _⟩⟩
  have hW {w w' : G _⦋0⦌} (e : SSet.Edge w w') : W w ↔ W w' := by
    constructor
    · rintro ⟨k, z', hz', ⟨d⟩⟩
      exact ⟨k, z', hz', exists_edge_comp d (e.map q₁)⟩
    · rintro ⟨k, z', hz', ⟨d⟩⟩
      rcases simplicialJoin_vertex_mem_range K Δ[0] (q₂.app _ w) with ⟨k', hk'⟩ | ⟨t, ht⟩
      · exact hW₀ w k' hk'
      · have hv : q₂.app _ w = simplicialRightConeVertex K := by
          have hu : t = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
            stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
          refine ht.symm.trans ((congrArg _ hu).trans ?_)
          rw [← SSet.yonedaEquiv_comp, Category.id_comp]
          rfl
        have he : ((e.map q₁).map P.hom).edge = C.σ 0 (P.hom.app _ (q₁.app _ w)) := by
          have := edge_from_conePoint (e.map q₂) hv
          rw [SSet.Edge.map_edge, SSet.Edge.map_edge, hq₀, hq₀]
          exact (congrArg (c.app _) this).trans (SSet.σ_naturality_apply c 0 _)
        obtain ⟨b, ⟨tr⟩⟩ := exists_retraction_of_degenerate _ he
        rw [← SSet.Edge.map_id] at tr
        obtain ⟨r, -, -⟩ := exists_edge_lift_of_leftTwoHorn P.hom (hl 1 0 (by decide)) _ _ _ tr
        exact ⟨k, z', hz', exists_edge_comp d r⟩
  have hall (w : G _⦋0⦌) : W w := by
    let L := SSet.π₀.lift W fun _ _ e ↦ propext (hW e)
    let j := pullback.fst q₂ (simplicialRightConeDiagram.app K)
    have hj : simplicialGeometricWeakEquivalences j :=
      ((isKappaCompactLeftFibration_iff_geometric hP.2.1).1 hP).2 hK c hc
    have hb := (isIso_iff_bijective _).1
      (simplicialGeometricWeakEquivalences_invertedBy_components j hj)
    obtain ⟨r₀, hr₀⟩ := hb.2 (SSet.π₀.mk w)
    obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective r₀
    replace hr₀ : SSet.π₀.mk (j.app _ r) = SSet.π₀.mk w := hr₀
    have hj' : pullback.snd q₂ (simplicialRightConeDiagram.app K) ≫
        simplicialRightConeDiagram.app K = j ≫ q₂ := pullback.condition.symm
    have hr : W (j.app _ r) := hW₀ _ ((pullback.snd q₂ (simplicialRightConeDiagram.app K)).app _ r)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hj' (op ⦋0⦌)) r)
    have hL := congrArg L hr₀
    have hLW (y : G _⦋0⦌) : L (SSet.π₀.mk y) = W y := SSet.π₀.lift_mk _ _ y
    exact ((hLW _).symm.trans (hL.trans (hLW w))).mp hr
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨z₁, g, hz₁, -, -⟩ := exists_equivalence_lift_at_target_of_isLeftFibration P.hom hl d
    (hd ▸ e.isIso_hom)
  have hw : SSet.yonedaEquiv.symm z₁ ≫ P.hom = simplicialRightConePoint.app K ≫ c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hz₁]
    rfl
  obtain ⟨k, z', hz', ⟨a⟩⟩ := hall (SSet.yonedaEquiv (pullback.lift _ _ hw))
  have h₁ : q₁.app _ (SSet.yonedaEquiv (pullback.lift _ _ hw)) = z₁ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  exact ⟨k, z', hz', exists_edge_comp (a.ofEq rfl h₁) g⟩

end

end HigherToposTheory
