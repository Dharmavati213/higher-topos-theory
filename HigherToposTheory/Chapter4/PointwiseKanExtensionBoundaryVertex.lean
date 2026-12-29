module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryInitiality
import all HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiber
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import all HigherToposTheory.Chapter4.RelativeFatJoin

/-!
# The first vertex of the prescribed boundary family

In HTT Lemma 4.3.2.12, printed p. 281, the cone at the first parameter
vertex and the first vertex of an outside suffix is the restriction of
the actual vertex-zero comma cone to the link of the suffix.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

open ParametrizedFatUndercategory

noncomputable section

variable {B D E S T K A : SSet.{u}}

local notation "Point" => (Δ[0] : SSet)

/-- Insert a fixed parameter vertex before a diagram or cone. -/
def parameterVertexInclusion (A : SSet.{u}) (t : Point ⟶ T) : A ⟶ T ⊗ A :=
  lift (stdSimplex.isTerminalObj₀.from A ≫ t) (𝟙 A)

@[reassoc]
theorem parameterVertexInclusion_naturality (a : A ⟶ B) (t : Point ⟶ T) :
    parameterVertexInclusion A t ≫ T ◁ a = a ≫ parameterVertexInclusion B t := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [parameterVertexInclusion, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.lift_fst, ← Category.assoc a,
      stdSimplex.isTerminalObj₀.hom_ext (a ≫ stdSimplex.isTerminalObj₀.from B)
        (stdSimplex.isTerminalObj₀.from A)]
  · simp only [parameterVertexInclusion, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp, Category.comp_id]

/-- Evaluation of the underlying diagram at the selected parameter is
evaluation after the literal restriction to the parameter boundary. -/
theorem constantShapeDiagramAtVertex_parameterHomEquiv_restrict
    (q : K ⟶ (ihom S).obj D) (j : T ⟶ S) (t : Point ⟶ T) :
    constantShapeDiagramAtVertex (parameterHomEquiv S K D q) (t ≫ j) =
      parameterVertexInclusion K t ≫ uncurry (q ≫ (pre j).app D) := by
  have h : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K ≫ (t ≫ j)) ≫ (β_ K S).hom =
      parameterVertexInclusion K t ≫ j ▷ K := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [parameterVertexInclusion, Category.assoc, braiding_hom_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc]
    · simp only [parameterVertexInclusion, Category.assoc, braiding_hom_snd,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
  rw [constantShapeDiagramAtVertex_eq, parameterHomEquiv_left_fst, uncurry_pre_app,
    ← Category.assoc, h, Category.assoc]

/-- The first parameter of the prescribed boundary family is its actual
vertex-zero restriction. -/
theorem parameterVertexInclusion_boundary (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) :
    parameterVertexInclusion B (boundaryFirstVertexMap n) ≫ f =
      boundaryFamilyFirstVertex n f := by
  rw [parameterVertexInclusion, boundaryFamilyFirstVertex_eq]
  change lift (stdSimplex.isTerminalObj₀.from B ≫
    SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.boundaryFirstVertex n)) (𝟙 B) ≫ f = _
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]


/-- The point in the actual pullback cut out by a probe vertex and parameter
vertex of the restricted family. -/
def sectionProbeVertexInFiber (q : K ⟶ (ihom S).obj D) (j : T ⟶ S)
    (b : A ⟶ fatUndercategory (q ≫ (pre j).app D)) (v : Point ⟶ A) (t : Point ⟶ T) :
    Point ⟶ ((Over.pullback (t ≫ j)).obj (obj (parameterHomEquiv S K D q))).left :=
  pullback.lift (lift v t ≫ (sectionHomEquivOver q j A b).left) (𝟙 Point) (by
    rw [Category.assoc, Over.w (sectionHomEquivOver q j A b)]
    change lift v t ≫ snd A T ≫ j = 𝟙 Point ≫ t ≫ j
    rw [lift_snd_assoc, Category.id_comp])

@[reassoc]
theorem sectionProbeVertexInFiber_fst (q : K ⟶ (ihom S).obj D) (j : T ⟶ S)
    (b : A ⟶ fatUndercategory (q ≫ (pre j).app D)) (v : Point ⟶ A) (t : Point ⟶ T) :
    sectionProbeVertexInFiber q j b v t ≫ pullback.fst (obj (parameterHomEquiv S K D q)).hom
        (t ≫ j) = lift v t ≫ (sectionHomEquivOver q j A b).left :=
  pullback.lift_fst _ _ _

/-- The Yoneda vertex of a product probe has the two prescribed coordinates. -/
theorem yonedaEquiv_lift_vertex (v : Point ⟶ A) (t : Point ⟶ T) :
    SSet.yonedaEquiv (lift v t : Point ⟶ A ⊗ T) = (SSet.yonedaEquiv v, SSet.yonedaEquiv t) := by
  apply Prod.ext
  · change (SSet.yonedaEquiv (lift v t : Point ⟶ A ⊗ T)).1 = SSet.yonedaEquiv v
    have h : SSet.yonedaEquiv (lift v t ≫ fst A T : Point ⟶ A) =
        (SSet.yonedaEquiv (lift v t : Point ⟶ A ⊗ T)).1 := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [← h, lift_fst]
  · change (SSet.yonedaEquiv (lift v t : Point ⟶ A ⊗ T)).2 = SSet.yonedaEquiv t
    have h : SSet.yonedaEquiv (lift v t ≫ snd A T : Point ⟶ T) =
        (SSet.yonedaEquiv (lift v t : Point ⟶ A ⊗ T)).2 := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [← h, lift_snd]

/-- The probe used for the two first vertices is the literal product vertex. -/
theorem yonedaEquiv_firstBoundaryProbe (m n : ℕ) :
    SSet.yonedaEquiv (lift (firstVertex m) (boundaryFirstVertexMap n) :
      Point ⟶ (Δ[m] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u})) =
    (SSet.stdSimplex.obj₀Equiv.symm 0, LeanFormalizations.Quasicategories.boundaryFirstVertex n) := by
  rw [yonedaEquiv_lift_vertex]
  congr 1

/-- The actual fiber vertex projects to evaluation of the section at the
specified pair. -/
theorem sectionProbeVertexInFiber_fst_app (q : K ⟶ (ihom S).obj D) (j : T ⟶ S)
    (b : A ⟶ fatUndercategory (q ≫ (pre j).app D)) (v : Point ⟶ A) (t : Point ⟶ T) :
    (pullback.fst (obj (parameterHomEquiv S K D q)).hom (t ≫ j)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (sectionProbeVertexInFiber q j b v t)) =
      (sectionHomEquivOver q j A b).left.app (op ⦋0⦌) (SSet.yonedaEquiv v, SSet.yonedaEquiv t) := by
  rw [← SSet.yonedaEquiv_comp, sectionProbeVertexInFiber_fst, SSet.yonedaEquiv_comp,
    yonedaEquiv_lift_vertex]

/-- On the first suffix vertex and the first parameter, the projection
evaluates the boundary section at the pair of zero vertices. -/
theorem sectionProbeVertexInFiber_first_fst_app (m n : ℕ)
    (q : K ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj D)
    (b : (Δ[m] : SSet.{u}) ⟶
      fatUndercategory (q ≫ (pre (SSet.boundary (n + 1)).ι).app D)) :
    let j := (SSet.boundary (n + 1)).ι
    let t := boundaryFirstVertexMap n
    (pullback.fst (obj (parameterHomEquiv (Δ[n + 1] : SSet.{u}) K D q)).hom (t ≫ j)).app
        (op ⦋0⦌) (SSet.yonedaEquiv (sectionProbeVertexInFiber q j b (firstVertex m) t)) =
      (sectionHomEquivOver q j Δ[m] b).left.app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, LeanFormalizations.Quasicategories.boundaryFirstVertex n) := by
  dsimp only
  rw [← SSet.yonedaEquiv_comp, sectionProbeVertexInFiber_fst, SSet.yonedaEquiv_comp,
    yonedaEquiv_firstBoundaryProbe]

section FiberGeometry

open RelativeFatJoin

private abbrev ptTerminal : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀

private abbrev insertParameter (X : SSet.{u}) (t : Point ⟶ T) : X ⟶ X ⊗ T :=
  lift (𝟙 X) (ptTerminal.from X ≫ t)

private theorem insertParameter_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (t : Point ⟶ T) :
    f ≫ insertParameter Y t = insertParameter X t ≫ f ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [insertParameter, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc,
      Category.id_comp, Category.comp_id]
  · simp only [insertParameter, Category.assoc, lift_snd, whiskerRight_snd]
    rw [← Category.assoc f, ptTerminal.hom_ext (f ≫ ptTerminal.from Y) (ptTerminal.from X)]

private def probeAtParameter (j : T ⟶ S) (t : Point ⟶ T) :
    unitOver ptTerminal Point ⟶ (Over.pullback (t ≫ j)).obj (probeOver Point j) :=
  Over.homMk (pullback.lift (lift (𝟙 Point) t) (ptTerminal.from Point) (by
    change _ ≫ snd Point T ≫ j = _
    rw [lift_snd_assoc, ptTerminal.hom_ext (ptTerminal.from Point) (𝟙 Point)]
    exact (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)

@[reassoc]
private theorem probeAtParameter_projection (j : T ⟶ S) (t : Point ⟶ T) :
    (probeAtParameter j t).left ≫ pullback.fst (probeOver Point j).hom (t ≫ j) =
      lift (𝟙 Point) t :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fiberOfSectionProbe (q : K ⟶ (ihom S).obj D) (j : T ⟶ S)
    (b : Point ⟶ fatUndercategory (q ≫ (pre j).app D)) (t : Point ⟶ T) :
    sectionProbeVertexInFiber q j b (𝟙 Point) t =
      ((probeAtParameter j t) ≫ (Over.pullback (t ≫ j)).map (sectionHomEquivOver q j Point b)).left := by
  apply pullback.hom_ext
  · rw [sectionProbeVertexInFiber_fst, Over.comp_left, Category.assoc]
    simp only [Over.pullback_map_left, pullback.lift_fst, probeAtParameter_projection_assoc]
  · rw [sectionProbeVertexInFiber, pullback.lift_snd, Over.comp_left, Category.assoc]
    simp only [Over.pullback_map_left, pullback.lift_snd]
    exact ptTerminal.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fiberJoinProbe_geometry (K : SSet.{u}) (j : T ⟶ S) (t : Point ⟶ T) :
    let F := Over.pullback (t ≫ j)
    let X := constantShape K S
    let Y := probeOver Point j
    let P := unitOver ptTerminal Point
    fatJoin.map (constantShapeVertexIso K (t ≫ j)).inv (𝟙 Point) ≫
      (RelativeFatJoin.terminalIso (F.obj X) P ptTerminal).inv ≫
      (mapRight (F.obj X) P (probeAtParameter j t)).left ≫
      (RelativeFatJoin.baseChangeIso X Y (t ≫ j)).hom.left ≫ pullback.fst (RelativeFatJoin.obj X Y).hom (t ≫ j) =
    insertParameter (fatJoin K Point) t ≫
      (constantFatJoinIso K Point T).inv.left ≫ parameterJoinRestriction K Point j := by
  dsimp only
  let F := Over.pullback (t ≫ j)
  let X := constantShape K S
  let Y := probeOver Point j
  let V := unitOver ptTerminal Point
  let c := RelativeFatJoin.baseChangeIso X Y (t ≫ j)
  let e := RelativeFatJoin.terminalIso (F.obj X) V ptTerminal
  let e₀ := constantFatJoinIso K Point T
  let r := probeAtParameter j t
  have h₀ : (fatJoinInl K Point ▷ T) ≫ e₀.inv.left =
      inl (constantShape K T) (constantShape Point T) := by
    apply (cancel_mono e₀.hom.left).1
    change _ = (inlOver (constantShape K T) (constantShape Point T) ≫ e₀.hom).left
    rw [inl_constantFatJoinIso_hom, constantShapeMap_left]
    have w := congrArg (·.left) e₀.inv_hom_id
    change e₀.inv.left ≫ e₀.hom.left = 𝟙 _ at w
    rw [Category.assoc, w]
    exact Category.comp_id _
  have h₁ : (fatJoinInr K Point ▷ T) ≫ e₀.inv.left =
      inr (constantShape K T) (constantShape Point T) := by
    apply (cancel_mono e₀.hom.left).1
    change _ = (inrOver (constantShape K T) (constantShape Point T) ≫ e₀.hom).left
    rw [inr_constantFatJoinIso_hom, constantShapeMap_left]
    have w := congrArg (·.left) e₀.inv_hom_id
    change e₀.inv.left ≫ e₀.hom.left = 𝟙 _ at w
    rw [Category.assoc, w]
    exact Category.comp_id _
  have emid : fatJoinCylinder (F.obj X).left Point ≫ e.inv =
      ((pairsTerminalIso (F.obj X) V ptTerminal).inv ▷ Δ[1]) ≫ middle (F.obj X) V := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id]
    refine (Category.comp_id _).trans ?_
    rw [Category.assoc]
    change _ = _ ≫ middle _ _ ≫ (RelativeFatJoin.terminalIso (F.obj X) V ptTerminal).hom
    rw [middle_terminalIso, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
    rfl
  have inle : fatJoinInl (F.obj X).left Point ≫ e.inv = inl (F.obj X) V := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id]
    exact (Category.comp_id _).trans (inl_terminalIso (F.obj X) V ptTerminal).symm
  have inre : fatJoinInr (F.obj X).left Point ≫ e.inv = inr (F.obj X) V := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id]
    exact (Category.comp_id _).trans (inr_terminalIso (F.obj X) V ptTerminal).symm
  have inlmap := congrArg (·.left) (inlOver_mapRight (F.obj X) V r)
  have inrmap := congrArg (·.left) (inrOver_mapRight (F.obj X) V r)
  have midmap := congrArg (·.left) (middleOver_mapRight (F.obj X) V r)
  simp only [Over.comp_left, inlOver_left, inrOver_left, middleOver_left,
    cylinderMapRight_left] at inlmap inrmap midmap
  have inlbase := congrArg (·.left) (inl_baseChangeIso X Y (t ≫ j))
  have inrbase := congrArg (·.left) (inr_baseChangeIso X Y (t ≫ j))
  simp only [Over.comp_left, inlOver_left, inrOver_left] at inlbase inrbase
  have hx : (constantShapeVertexIso K (t ≫ j)).inv ≫ pullback.fst X.hom (t ≫ j) =
      insertParameter K (t ≫ j) := pullback.lift_fst _ _ _
  have hparam : insertParameter K (t ≫ j) = insertParameter K t ≫ K ◁ j := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [insertParameter]
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, reassoc_of% inle, reassoc_of% inlmap, reassoc_of% inlbase]
    simp only [Over.pullback_map_left]
    rw [pullback.lift_fst, reassoc_of% hx, hparam, ← Category.assoc (fatJoinInl K Point),
      insertParameter_naturality]
    change insertParameter K t ≫ K ◁ j ≫ inl X Y =
      (insertParameter K t ≫ fatJoinInl K Point ▷ T) ≫ e₀.inv.left ≫ parameterJoinRestriction K Point j
    simp only [Category.assoc, reassoc_of% h₀, inl_parameterJoinRestriction K Point j]
    rfl
  · let C₀ := constantShape K T
    let C₁ := constantShape Point T
    let c₀ := cylinderProductIso K Point T
    let d₀ := pairOverIso K Point T
    let w₀ := restrictedPairsIso K Point j
    have hmid : (fatJoinCylinder K Point ▷ T) ≫ e₀.inv.left =
        c₀.inv ≫ middle C₀ C₁ := by
      apply (cancel_mono e₀.hom.left).1
      have h := congrArg (·.left) (middle_constantFatJoinHom K Point T)
      simp only [Over.comp_left, middleOver_left, constantShapeMap_left,
        cylinderOverToProduct, Over.homMk_left] at h
      have w := congrArg (·.left) e₀.inv_hom_id
      change e₀.inv.left ≫ e₀.hom.left = 𝟙 _ at w
      rw [Category.assoc, w, Category.assoc]
      refine (Category.comp_id _).trans ?_
      change _ = c₀.inv ≫ middle C₀ C₁ ≫ (constantFatJoinHom K Point T).left
      rw [h, c₀.inv_hom_id_assoc]
    have hcyl : insertParameter ((K ⊗ Point) ⊗ Δ[1]) t ≫ c₀.inv =
        (insertParameter (K ⊗ Point) t ≫ d₀.inv) ▷ Δ[1] := by
      apply (cancel_mono c₀.hom).1
      change (_ ≫ c₀.inv) ≫ c₀.hom = _ ≫ (d₀.hom ▷ Δ[1] ≫ (swapMiddleIso _ _ _).hom)
      rw [Category.assoc (insertParameter _ t) c₀.inv, c₀.inv_hom_id, Category.comp_id,
        ← comp_whiskerRight_assoc, Category.assoc,
        d₀.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [insertParameter, swapMiddleIso]
      · simp [insertParameter, swapMiddleIso]
        exact congrArg (· ≫ t) (ptTerminal.hom_ext _ _) |>.trans (Category.assoc _ _ _)
    have hb : ((F.map (middleOver X Y)).left ≫ pullback.fst (RelativeFatJoin.obj X Y).hom (t ≫ j)) =
        pullback.fst (cylinderOver X Y).hom (t ≫ j) ≫ middle X Y := by
      exact pullback.lift_fst _ _ _
    have hₘ : middle (F.obj X) (F.obj Y) ≫ c.hom.left ≫
        pullback.fst (RelativeFatJoin.obj X Y).hom (t ≫ j) =
      ((pairsBaseChangeIso X Y (t ≫ j)).hom ≫ pullback.fst (pairsOver X Y).hom (t ≫ j)) ▷ Δ[1] ≫
        middle X Y := by
      rw [middle_baseChangeIso_assoc, hb, cylinderBaseChangeIso_fst_assoc]
    have hpairs :
        ((constantShapeVertexIso K (t ≫ j)).inv ⊗ₘ (𝟙 Point)) ≫
          (pairsTerminalIso (F.obj X) V ptTerminal).inv ≫ pairsMapRight (F.obj X) V r ≫
          (pairsBaseChangeIso X Y (t ≫ j)).hom ≫ pullback.fst (pairsOver X Y).hom (t ≫ j) =
        insertParameter (K ⊗ Point) t ≫ d₀.inv ≫ w₀.hom := by
      have hfst : d₀.inv ≫ first C₀ C₁ = fst K Point ▷ T := by
        rw [← pairOverIso_first, d₀.inv_hom_id_assoc]
      have hsnd : d₀.inv ≫ second C₀ C₁ = snd K Point ▷ T := by
        rw [← pairOverIso_second, d₀.inv_hom_id_assoc]
      have htF : (pairsTerminalIso (F.obj X) V ptTerminal).inv ≫ first (F.obj X) V =
          fst (F.obj X).left V.left := pullback.lift_fst _ _ _
      have htS : (pairsTerminalIso (F.obj X) V ptTerminal).inv ≫ second (F.obj X) V =
          snd (F.obj X).left V.left := pullback.lift_snd _ _ _
      have hmF : pairsMapRight (F.obj X) V r ≫ first (F.obj X) (F.obj Y) =
          first (F.obj X) V :=
        pairsMapRight_first (F.obj X) V r
      have hmS : pairsMapRight (F.obj X) V r ≫ second (F.obj X) (F.obj Y) =
          second (F.obj X) V ≫ r.left :=
        pairsMapRight_second (F.obj X) V r
      have hrF : w₀.hom ≫ first X Y = first C₀ C₁ ≫ K ◁ j :=
        restrictedPairsIso_first K Point j
      have hrS : w₀.hom ≫ second X Y = second C₀ C₁ :=
        restrictedPairsIso_second K Point j
      apply pullback.hom_ext
      · change _ ≫ first X Y = _ ≫ first X Y
        simp only [Category.assoc, pairsBaseChangeIso_fst_first]
        change ((constantShapeVertexIso K (t ≫ j)).inv ⊗ₘ 𝟙 Point) ≫
            (pairsTerminalIso (F.obj X) V ptTerminal).inv ≫
            pairsMapRight (F.obj X) V r ≫ first (F.obj X) (F.obj Y) ≫ pullback.fst X.hom (t ≫ j) =
          insertParameter (K ⊗ Point) t ≫ d₀.inv ≫ w₀.hom ≫ first X Y
        rw [reassoc_of% hmF, reassoc_of% htF]
        have hprod : ((constantShapeVertexIso K (t ≫ j)).inv ⊗ₘ 𝟙 Point) ≫
            fst (F.obj X).left V.left =
          fst K Point ≫ (constantShapeVertexIso K (t ≫ j)).inv :=
          tensorHom_fst _ _
        rw [reassoc_of% hprod, hx, hrF, reassoc_of% hfst,
          ← reassoc_of% (insertParameter_naturality (fst K Point) t), hparam]
      · change _ ≫ second X Y = _ ≫ second X Y
        simp only [Category.assoc, pairsBaseChangeIso_fst_second]
        change ((constantShapeVertexIso K (t ≫ j)).inv ⊗ₘ 𝟙 Point) ≫
            (pairsTerminalIso (F.obj X) V ptTerminal).inv ≫
            pairsMapRight (F.obj X) V r ≫ second (F.obj X) (F.obj Y) ≫ pullback.fst Y.hom (t ≫ j) =
          insertParameter (K ⊗ Point) t ≫ d₀.inv ≫ w₀.hom ≫ second X Y
        rw [reassoc_of% hmS, reassoc_of% htS]
        have hprod : ((constantShapeVertexIso K (t ≫ j)).inv ⊗ₘ 𝟙 Point) ≫
            snd (F.obj X).left V.left = snd K Point :=
          (tensorHom_snd _ _).trans (Category.comp_id _)
        rw [reassoc_of% hprod, hrS, hsnd, ← insertParameter_naturality]
        change snd K Point ≫ ((probeAtParameter j t).left ≫ pullback.fst Y.hom (t ≫ j)) =
          snd K Point ≫ insertParameter Point t
        rw [probeAtParameter_projection, insertParameter, ptTerminal.hom_ext (ptTerminal.from Point)
          (𝟙 Point)]
        rfl
    rw [fatJoin.cylinder_map_assoc, reassoc_of% emid, reassoc_of% midmap, hₘ,
      ← Category.assoc (fatJoinCylinder K Point), insertParameter_naturality, Category.assoc,
      reassoc_of% hmid, ← Category.assoc (insertParameter _ t), hcyl,
      middle_parameterJoinRestriction, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    simpa only [Category.assoc] using congrArg (fun f ↦ f ▷ Δ[1] ≫ middle X Y) hpairs
  · rw [fatJoin.inr_map_assoc, Category.id_comp, reassoc_of% inre, reassoc_of% inrmap,
      reassoc_of% inrbase]
    simp only [Over.pullback_map_left]
    rw [pullback.lift_fst, probeAtParameter_projection_assoc, ← Category.assoc (fatJoinInr K Point),
      insertParameter_naturality, Category.assoc, reassoc_of% h₁, inr_parameterJoinRestriction K Point j]
    rw [insertParameter, ptTerminal.hom_ext (ptTerminal.from Point) (𝟙 Point)]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sectionHomEquivOver_pointCone
    (q : K ⟶ (ihom S).obj D) (j : T ⟶ S) (t : Point ⟶ T)
    (b : Point ⟶ fatUndercategory (q ≫ (pre j).app D)) :
    (fatUndercategoryHomEquiv (constantShapeDiagramAtVertex (parameterHomEquiv S K D q) (t ≫ j))
      Point (sectionProbeVertexInFiber q j b (𝟙 Point) t ≫
        (constantShapeVertexUndercategoryIso (parameterHomEquiv S K D q) (t ≫ j)).hom)).val =
      parameterVertexInclusion (fatJoin K Point) t ≫
        uncurry (fatUndercategoryHomEquiv _ Point b).val := by
  let X := constantShape K S
  let Y := probeOver Point j
  let F := Over.pullback (t ≫ j)
  let qS := parameterHomEquiv S K D q
  let c := sectionHomEquivOver q j Point b
  let r := probeAtParameter j t
  let v := r ≫ F.map c
  let V := unitOver ptTerminal Point
  let e := RelativeFatJoin.terminalIso (F.obj X) V ptTerminal
  have hterm : (fatUndercategoryHomEquiv (F.map qS).left Point
      (v.left ≫ (vertexIso qS (t ≫ j)).hom)).val =
      e.inv ≫ (extend (F.map qS) (v ≫ (baseChangeIso (t ≫ j) qS).hom)).left := by
    simp only [vertexIso, Iso.trans_hom, Functor.mapIso_hom, Over.forget_map, ← Category.assoc,
      ← Over.comp_left]
    change (fatUndercategoryHomEquiv (F.map qS).left Point
      ((v ≫ (baseChangeIso (t ≫ j) qS).hom).left ≫ terminalComparison ptTerminal (F.map qS) _ (𝟙 _))).val = _
    rw [← terminalComparison_naturality, Category.comp_id, terminalComparison_spec]
    congr 2
  have hw : extend (F.map qS) (v ≫ (baseChangeIso (t ≫ j) qS).hom) =
      mapRight (F.obj X) V r ≫ (RelativeFatJoin.baseChangeIso X Y (t ≫ j)).hom ≫ F.map (extend qS c) := by
    dsimp only [v]
    rw [Category.assoc, extend_naturality, extend_baseChange]
  rw [fiberOfSectionProbe q j b t, constantShapeVertexUndercategoryIso, Iso.trans_hom,
    ← Category.assoc, fatUndercategoryIsoOfDiagramIso, fatUndercategoryHomEquiv_change, hterm, hw]
  have hmap : (F.map (extend qS c)).left ≫ (constantShapeVertexIso D (t ≫ j)).hom =
      pullback.fst (RelativeFatJoin.obj X Y).hom (t ≫ j) ≫ (extend qS c).left ≫ fst D S := by
    simp only [F, constantShapeVertexIso, Over.pullback_map_left, Category.assoc, pullback.lift_fst_assoc, X, Y]
  simp only [Iso.symm_hom, Over.comp_left, Category.assoc]
  rw [hmap]
  have h := congrArg (· ≫ (extend qS c).left ≫ fst D S) (fiberJoinProbe_geometry K j t)
  simp only [Category.assoc] at h
  rw [h]
  change insertParameter (fatJoin K Point) t ≫ (constantFatJoinIso K Point T).inv.left ≫
      parameterJoinRestriction K Point j ≫
        (extend qS (sectionHomEquivOver q j Point b)).left ≫ fst D S = _
  rw [extend_sectionHomEquivOver]
  have he := congrArg (·.left) (sectionExtensionFamily_eq (q ≫ (pre j).app D) b)
  simp only [sectionExtensionFamily, Over.comp_left] at he
  rw [← Category.assoc (constantFatJoinIso K Point T).inv.left, he,
    parameterHomEquiv_left_fst]
  have hswap : insertParameter (fatJoin K Point) t ≫ (β_ (fatJoin K Point) T).hom =
      parameterVertexInclusion (fatJoin K Point) t := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [insertParameter, parameterVertexInclusion]
  rw [← Category.assoc, hswap]

/-- The actual vertex of a restricted section evaluates its represented fat
cone at the given parameter, with the indexing shape kept fixed. -/
theorem sectionHomEquivOver_vertexCone
    (q : K ⟶ (ihom S).obj D) (j : T ⟶ S) (t : Point ⟶ T)
    (b : A ⟶ fatUndercategory (q ≫ (pre j).app D)) (v : Point ⟶ A) :
    (fatUndercategoryHomEquiv (constantShapeDiagramAtVertex (parameterHomEquiv S K D q) (t ≫ j))
      Point (sectionProbeVertexInFiber q j b v t ≫
        (constantShapeVertexUndercategoryIso (parameterHomEquiv S K D q) (t ≫ j)).hom)).val =
      parameterVertexInclusion (fatJoin K Point) t ≫
        uncurry (fatUndercategoryHomEquiv _ Point (v ≫ b)).val := by
  have h : sectionProbeVertexInFiber q j b v t =
      sectionProbeVertexInFiber q j (v ≫ b) (𝟙 Point) t := by
    apply pullback.hom_ext
    · rw [sectionProbeVertexInFiber_fst, sectionProbeVertexInFiber_fst, sectionHomEquivOver_precomp]
      simp only [Over.comp_left, probeMap_left, ← Category.assoc]
      congr 1
    · rw [sectionProbeVertexInFiber, sectionProbeVertexInFiber, pullback.lift_snd, pullback.lift_snd]
  rw [h, sectionHomEquivOver_pointCone]

end FiberGeometry

/-- Restriction of the literal cone on the first vertex of an outside cell
agrees with the restricted comma cone. This dimension-free formula includes
the case where the outside cell is a single vertex. -/
theorem boundaryCellFirstCone_eq (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) (F : B ⟶ D) :
    simplicialJoinBifunctor.map (𝟙 (cellLink P s) ×ₘ firstVertex s.1) ≫
        outsideCellEvaluation P s ≫ F =
      restrictRelativeCone (outsideCellFirstVertexLink P s)
        (inducedCommaCone P F (outsideCellFirstVertex P s).val) := by
  rw [outsideCellFirstVertexLink_eval_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the prescribed bottom fat cone at the first vertex of the
outside cell and at the first parameter. The bottom-extension equation
specifies the actual left leg of the parameter-boundary comparison. -/
theorem boundaryCellFirstFatCone_eq (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) (hf : f ≫ p = snd _ _ ≫ G)
    (q : cellLink P s ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj D)
    (b : (Δ[s.1] : SSet.{u}) ⟶ fatUndercategory
      (q ≫ (pre (SSet.boundary (n + 1)).ι).app D))
    (hb : (fatUndercategoryHomEquiv _ _ b).val =
      fatJoinComparison (cellLink P s) Δ[s.1] ≫ outsideCellEvaluation P s ≫
        boundaryFamilyBase (SSet.boundary (n + 1)).ι p G f hf ≫
          (boundaryFamilyComparison (SSet.boundary (n + 1)).ι p).fst) :
    parameterVertexInclusion (fatJoin (cellLink P s) Point) (boundaryFirstVertexMap n) ≫
        uncurry (fatUndercategoryHomEquiv _ _ (firstVertex s.1 ≫ b)).val =
      fatJoinComparison (cellLink P s) Point ≫
        restrictRelativeCone (outsideCellFirstVertexLink P s)
          (inducedCommaCone P (boundaryFamilyFirstVertex n f) (outsideCellFirstVertex P s).val) := by
  let j := (SSet.boundary (n + 1)).ι
  let Q := boundaryFamilyComparison j p
  have hfst : boundaryFamilyBase j p G f hf ≫ Q.fst = curry f := by
    change Q.isPullback.lift (curry f) (curry (snd _ _ ≫ G)) _ ≫ Q.fst = _
    exact Q.isPullback.lift_fst _ _ _
  rw [fatUndercategoryHomEquiv_naturality, hb, hfst, ← Category.assoc, fatJoinComparison_naturality]
  simp only [uncurry_natural_left, uncurry_curry,
    Category.assoc, parameterVertexInclusion_naturality_assoc]
  rw [parameterVertexInclusion_boundary, boundaryCellFirstCone_eq]

/-- The literal parameter of a vertex of a restricted section is its
original parameter on the base. -/
theorem sectionHomEquivOver_vertex_base
    (q : K ⟶ (ihom S).obj D) (j : T ⟶ S)
    (b : A ⟶ fatUndercategory (q ≫ (pre j).app D))
    (v : A _⦋0⦌) (t : T _⦋0⦌) :
    (SSet.const ((obj (parameterHomEquiv S K D q)).hom.app (op ⦋0⦌)
      ((sectionHomEquivOver q j A b).left.app (op ⦋0⦌) (v, t))) : Point ⟶ S) =
      SSet.yonedaEquiv.symm t ≫ j := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact congrArg (fun h : (probeOver A j).left ⟶ S ↦ h.app (op ⦋0⦌) (v, t))
    (Over.w (sectionHomEquivOver q j A b))

/-- The first parameter and first suffix vertex of the prescribed bottom
give the actual restricted comma cone, as a vertex of the chosen pullback
fiber of the parametrized fat undercategory. -/
theorem boundaryCellFirstFiberVertex (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) (n : ℕ) (p : D ⟶ E) (G : B ⟶ E)
    (f : (∂Δ[n + 1] : SSet.{u}) ⊗ B ⟶ D) (hf : f ≫ p = snd _ _ ≫ G)
    (q : cellLink P s ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj D)
    (b : (Δ[s.1] : SSet.{u}) ⟶ fatUndercategory
      (q ≫ (pre (SSet.boundary (n + 1)).ι).app D))
    (hb : (fatUndercategoryHomEquiv _ _ b).val =
      fatJoinComparison (cellLink P s) Δ[s.1] ≫ outsideCellEvaluation P s ≫
        boundaryFamilyBase (SSet.boundary (n + 1)).ι p G f hf ≫
          (boundaryFamilyComparison (SSet.boundary (n + 1)).ι p).fst) :
    let j := (SSet.boundary (n + 1)).ι
    let t := boundaryFirstVertexMap n
    let s₀ := t ≫ j
    let qS := parameterHomEquiv (Δ[n + 1] : SSet.{u}) (cellLink P s) D q
    let c := restrictRelativeCone (outsideCellFirstVertexLink P s)
      (inducedCommaCone P (boundaryFamilyFirstVertex n f) (outsideCellFirstVertex P s).val)
    ∃ hc : simplicialJoinInl (cellLink P s) Δ[0] ≫ c = constantShapeDiagramAtVertex qS s₀,
      SSet.yonedaEquiv (sectionProbeVertexInFiber q j b (firstVertex s.1) t) =
        (constantShapeVertexThinComparison qS s₀).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩) := by
  dsimp only
  let j := (SSet.boundary (n + 1)).ι
  let t := boundaryFirstVertexMap n
  let s₀ := t ≫ j
  let qS := parameterHomEquiv (Δ[n + 1] : SSet.{u}) (cellLink P s) D q
  let c := restrictRelativeCone (outsideCellFirstVertexLink P s)
      (inducedCommaCone P (boundaryFamilyFirstVertex n f) (outsideCellFirstVertex P s).val)
  let x := sectionProbeVertexInFiber q j b (firstVertex s.1) t
  let e := constantShapeVertexUndercategoryIso qS s₀
  let diagram := constantShapeDiagramAtVertex qS s₀
  have hcone : (fatUndercategoryHomEquiv diagram Point (x ≫ e.hom)).val =
      fatJoinComparison (cellLink P s) Point ≫ c :=
    (sectionHomEquivOver_vertexCone q j t b (firstVertex s.1)).trans
      (boundaryCellFirstFatCone_eq P s n p G f hf q b hb)
  have hc := (fatUndercategoryHomEquiv diagram Point (x ≫ e.hom)).property
  rw [hcone, ← Category.assoc, fatJoinInl_comparison] at hc
  let v := (simplicialUndercategoryVertexEquiv diagram).symm ⟨c, hc⟩
  refine ⟨hc, ?_⟩
  change SSet.yonedaEquiv x = (constantShapeVertexThinComparison qS s₀).app (op ⦋0⦌) v
  have heq : x = SSet.yonedaEquiv.symm v ≫ constantShapeVertexThinComparison qS s₀ := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, constantShapeVertexThinComparison_iso]
    apply (fatUndercategoryHomEquiv diagram Point).injective
    apply Subtype.ext
    rw [hcone, fatUndercategoryHomEquiv_comparison]
    change _ = fatJoinComparison _ _ ≫
      (simplicialUndercategoryHomEquiv diagram Point (SSet.yonedaEquiv.symm v)).val
    have hval := congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv diagram).apply_symm_apply ⟨c, hc⟩)
    exact congrArg (fatJoinComparison _ _ ≫ ·) hval.symm
  rw [heq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end

end HigherToposTheory.PointwiseKanExtension
