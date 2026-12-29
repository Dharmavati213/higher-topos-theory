module
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Descent of an equivalence along an effective epimorphism

[HTT Lemma 6.2.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=610),
printed p. 592. A Cartesian lift of the original Čech colimit cone carries the
given pullback square at degree zero.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory

noncomputable section

universe u

local notation "I" => (Δ[1] : SSet)
local notation "Point" => (Δ[0] : SSet)
private abbrev arrows (X : SSet.{u}) := (ihom I).obj X

private abbrev endVertex (t : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm t

private abbrev joinedEdge {K : SSet.{u}} (v : Point ⟶ K) :
    I ⟶ simplicialRightCone K :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (v ×ₘ 𝟙 Point)

private abbrev index : SSet.{u} := (simplexCategoryNerve.{u}).op

private abbrev degreeZeroPoint : Point ⟶ index :=
  SSet.const (SSet.opObjEquiv.symm
    (nerveVertex ((AsSmall.up (C := SimplexCategory)).obj ⦋0⦌)))

/-- The edge from degree zero to the apex of the right cone on the simplicial index. -/
@[expose] def cechDegreeZeroInclusion :
    (Δ[1] : SSet.{u}) ⟶ simplicialRightCone (simplexCategoryNerve.{u}).op :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      (SSet.const (SSet.opObjEquiv.symm
        (nerveVertex ((AsSmall.up (C := SimplexCategory)).obj ⦋0⦌))) ×ₘ 𝟙 (Δ[0] : SSet.{u}))

/-- Restriction of the augmented object to the edge from degree zero to its augmentation. -/
@[expose] def cechAugmentationEdge {X : SSet.{u}} (V : AugmentedSimplicialObjectIn X) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  cechDegreeZeroInclusion ≫ augmentedSimplicialObjectConeEquiv X V

/-- An effective epimorphism has a Čech nerve that realizes its target.
The degree-zero augmentation of that nerve is the original edge. -/
@[expose] def HasEffectiveCechNerve {X : SSet.{u}} (g : I ⟶ X) : Prop :=
  ∃ V : AugmentedSimplicialObjectIn X, IsCechNerve V ∧
    IsGeometricRealization V.forget V ∧ cechAugmentationEdge V = g

set_option backward.isDefEq.respectTransparency false in
private theorem intervalMap_cases (f : I ⟶ I) :
    f = 𝟙 _ ∨ f = SSet.const (endVertex 0) ∨ f = SSet.const (endVertex 1) := by
  let a := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)
  have ha : ∀ i j : Fin 2, i ≤ j → a.toOrderHom i ≤ a.toOrderHom j :=
    fun _ _ h ↦ a.toOrderHom.monotone h
  have h : a = 𝟙 _ ∨ a = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨
      a = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    have h0 : a.toOrderHom 0 = 0 ∨ a.toOrderHom 0 = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
    have h1 : a.toOrderHom 1 = 0 ∨ a.toOrderHom 1 = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · right; left; ext j; fin_cases j <;> simp [h0, h1]
    · left; ext j; fin_cases j <;> simp [h0, h1]
    · have hle := ha 0 1 (by decide)
      rw [h0, h1] at hle
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle |>.elim
    · right; right; ext j; fin_cases j <;> simp [h0, h1]
  rcases h with h | h | h
  · left
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    simpa [a, ← SSet.yonedaEquiv_map] using h
  · right; left
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.objEquiv.injective h
  · right; right
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.objEquiv.injective h

open MarkedSSet

private def markedInterval {A B : SSet.{u}} [B.Quasicategory] {p : A ⟶ B}
    (hp : IsCartesianFibration p) (e : I ⟶ A) (he : IsCartesianEdge p e) :
    sharp.obj I ⟶ natural p hp where
  hom := e
  map_mem {f} _ := by
    let : InnerFibration p := hp.innerFibration
    change IsCartesianEdge p (f ≫ e)
    rcases intervalMap_cases f with rfl | rfl | rfl
    · simpa only [Category.id_comp] using he
    · rw [SSet.const_comp]; exact isPCartesianEdge_const _ _
    · rw [SSet.const_comp]; exact isPCartesianEdge_const _ _

set_option backward.isDefEq.respectTransparency false in
private theorem mono_joinedEdge {K : SSet.{u}} (v : Point ⟶ K) : Mono (joinedEdge v) := by
  let : Mono v := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let : Mono (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
    simplicialJoin_map_mono v _
  exact mono_comp (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
    (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})))

/-- The degree-zero augmentation includes a simplicial subset of the right cone. -/
instance : Mono (cechDegreeZeroInclusion.{u}) := mono_joinedEdge degreeZeroPoint

set_option backward.isDefEq.respectTransparency false in
private theorem rightAnodyne_joinedEdge {K : SSet.{u}} (v : Point ⟶ K) :
    IsRightAnodyne (joinedEdge v) := by
  let : Mono v := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let f := simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let : Mono f := simplicialJoin_map_mono v _
  let : Mono (joinedEdge v) := mono_joinedEdge v
  apply isRightAnodyne_of_comp (i := e.hom)
  · exact MorphismProperty.llp_of_isIso _ _
  · change IsRightAnodyne (e.hom ≫ e.inv ≫ f)
    rw [e.hom_inv_id_assoc]
    exact isRightAnodyne_simplicialJoin_map_point v

private theorem extend_cartesian_cone {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (q : simplicialRightCone K ⟶ X) (v : Point ⟶ K) (s : I ⟶ arrows X)
    (h : joinedEdge v ≫ q = s ≫ arrowEndpoint X 1)
    (hs : IsLimitDiagram (arrowCoherentSquare s)) :
    ∃ α : simplicialRightCone K ⟶ arrows X,
      α ≫ arrowEndpoint X 1 = q ∧ joinedEdge v ≫ α = s ∧ IsCartesianTransformation α := by
  let p := arrowEndpoint X 1
  let a := markedInterval hp s ((isCartesianEdge_arrowTarget_iff_isLimitDiagram s).2 hs)
  let i := sharp.map (joinedEdge v)
  let b := (sharpHomEquiv (sharp.obj (simplicialRightCone K)) X).symm q
  have sq : CommSq a i (naturalHom p hp) b := ⟨hom_ext h.symm⟩
  obtain ⟨lift⟩ := ((rlp_markedAnodyne_naturalHom hp) i
    (markedAnodyne_sharp_map_of_rightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (rightAnodyne_joinedEdge v)))).sq_hasLift sq
      |>.exists_lift
  exact ⟨lift.l.hom, congrArg Hom.hom lift.fac_right, congrArg Hom.hom lift.fac_left,
    (isCartesianTransformation_iff_cartesianEdges _).2 (fun e ↦ lift.l.map_mem (Set.mem_univ e))⟩

private abbrev isIsoArrow {X : SSet.{u}} (x : (arrows X) _⦋0⦌) : Prop :=
  IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge x))

private theorem isIsoArrow_of_cartesian {X : SSet.{u}} [X.Quasicategory]
    {s : I ⟶ arrows X} (hs : IsCartesianEdge (arrowEndpoint X 1) s)
    (h : isIsoArrow (s.app (op ⦋0⦌) (endVertex 1))) :
    isIsoArrow (s.app (op ⦋0⦌) (endVertex 0)) :=
  (isTruncatedMorphism_neg_two_iff_isIso _).1
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram s).1 hs |>.isTruncatedMorphism_of_pullback
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 h))

private def turn {T X : SSet.{u}} (α : T ⟶ arrows X) : I ⟶ (ihom T).obj X :=
  curry ((β_ T I).hom ≫ uncurry α)

private theorem isIso_homMk_of_same_edge {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (e : X.Edge x y) (e' : X.Edge x' y') (h : e.edge = e'.edge) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔ IsIso (SSet.HomotopyCategory.homMk e') := by
  have hx : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  have hy : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst x' y'
  rw [show e = e' from SSet.Edge.ext h]

private theorem equivalenceEdge_map_iff {A B : SSet.{u}} (g : A ⟶ B) (e : I ⟶ A) :
    IsEquivalenceEdge (e ≫ g) ↔
      IsIso ((SSet.mapHomotopyCategory g).map (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' (SSet.yonedaEquiv e)))) := by
  rw [mapHomotopyCategory_map_homMk]
  exact isIso_homMk_of_same_edge _ _ (by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp])

private theorem isEquivalenceEdge_turn {T X : SSet.{u}} [X.Quasicategory] (α : T ⟶ arrows X) :
    IsEquivalenceEdge (turn α) ↔ ∀ v : T _⦋0⦌, isIsoArrow (α.app (op ⦋0⦌) v) := by
  unfold IsEquivalenceEdge
  rw [PointwiseIsomorphisms.isIso_homMk_iff]
  refine forall_congr' fun v ↦ ?_
  apply isIso_homMk_of_same_edge
  rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge]
  have hleft : turn α ≫ PointwiseIsomorphisms.evaluation T X v =
      lift (SSet.const v) (𝟙 I) ≫ uncurry (turn α) := by
    simp only [uncurry_eq, PointwiseIsomorphisms.evaluation, ← Category.assoc,
      lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  rw [← SSet.yonedaEquiv_comp, hleft, turn, uncurry_curry, ← Category.assoc]
  have hswap : lift (SSet.const v) (𝟙 I) ≫ (β_ T I).hom =
      lift (𝟙 I) (SSet.const v) := by apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hswap]
  have hv : SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) v) = SSet.const v ≫ α := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  change _ = SSet.yonedaEquiv
    (lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I) ≫
      uncurry (SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) v)))
  rw [hv, uncurry_natural_left, ← Category.assoc]
  rfl

private theorem turn_pre {A T X : SSet.{u}} (a : A ⟶ T) (α : T ⟶ arrows X) :
    turn (a ≫ α) = turn α ≫ (pre a).app X := by
  apply uncurry_injective
  rw [turn, turn, uncurry_pre_app, uncurry_curry, uncurry_curry, uncurry_natural_left]
  simp only [← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem turn_vertex {T X : SSet.{u}} (α : T ⟶ arrows X) (j : Fin 2) :
    (functionSpaceVertexEquiv T X).symm ((turn α).app (op ⦋0⦌) (endVertex j)) =
      α ≫ arrowEndpoint X j := by
  apply (functionSpaceVertexEquiv T X).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  have hv : SSet.yonedaEquiv.symm ((turn α).app (op ⦋0⦌) (endVertex j)) =
      SSet.const (endVertex j) ≫ turn α := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  rw [hv]
  change SSet.const (endVertex j) ≫ turn α = functionSpaceDiagramPoint (α ≫ arrowEndpoint X j)
  apply uncurry_injective
  have hq := uncurry_functionSpaceDiagramPoint (α ≫ arrowEndpoint X j) (Δ[0] : SSet.{u})
  rw [show SSet.const (stdSimplex.obj₀Equiv.symm 0) = 𝟙 (Δ[0] : SSet.{u}) from
    stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hq
  have ha : α ≫ arrowEndpoint X j = leftCylinderEndpoint j T ≫ uncurry α := by
    rw [← curry_arrowEndpoint, curry_uncurry]
  rw [uncurry_natural_left, turn, uncurry_curry, hq, ha]
  simp only [← Category.assoc]
  congr 1


private theorem mapEquivalenceEdge {A B : SSet.{u}} (g : A ⟶ B) {e : I ⟶ A}
    (he : IsEquivalenceEdge e) : IsEquivalenceEdge (e ≫ g) := by
  let : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv e))) := he
  exact (equivalenceEdge_map_iff g e).2 (Functor.map_isIso (SSet.mapHomotopyCategory g) _)

private theorem reflectEquivalenceEdge {A B : SSet.{u}} (g : A ⟶ B) {e : I ⟶ A}
    [(SSet.mapHomotopyCategory g).ReflectsIsomorphisms]
    (he : IsEquivalenceEdge (e ≫ g)) : IsEquivalenceEdge e := by
  have := (equivalenceEdge_map_iff g e).1 he
  exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory g)

private theorem reflectEquivalenceEdge_full {A : SSet.{u}} [A.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory) {e : I ⟶ (fullSubcategory A P : SSet.{u})}
    (he : IsEquivalenceEdge (e ≫ (fullSubcategory A P).ι)) : IsEquivalenceEdge e := by
  let : (SSet.mapHomotopyCategory (fullSubcategory A P).ι).ReflectsIsomorphisms :=
    (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  exact reflectEquivalenceEdge _ he

private theorem reflectEquivalenceEdge_trivial {A B : SSet.{u}} (g : A ⟶ B)
    (h : trivialKanFibrations g) {e : I ⟶ A} (he : IsEquivalenceEdge (e ≫ g)) :
    IsEquivalenceEdge e := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g
    (categoricalEquivalence_of_rlp_monomorphisms h)
  let : (SSet.mapHomotopyCategory g).ReflectsIsomorphisms :=
    ((SimplicialMap.isGeometricEquivalence_iff g).1 eq).1.ordinary.some.reflectsIsomorphisms
  exact reflectEquivalenceEdge g he

private theorem evaluateFamily {A T X : SSet.{u}} (a : T ⟶ (ihom A).obj X)
    (v : T _⦋0⦌) :
    (functionSpaceVertexEquiv A X).symm (a.app (op ⦋0⦌) v) =
      lift (𝟙 A) (SSet.const v) ≫ uncurry a := by
  have hv : SSet.yonedaEquiv.symm (a.app (op ⦋0⦌) v) = SSet.const v ≫ a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  change lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
    uncurry (SSet.yonedaEquiv.symm (a.app (op ⦋0⦌) v)) = _
  rw [hv, uncurry_natural_left, ← Category.assoc]
  rfl

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_at_apex_of_colimits {K X : SSet.{u}} [K.Quasicategory] [X.Quasicategory]
    (α : simplicialRightCone K ⟶ arrows X)
    (hColim : ∀ t : Fin 2, IsColimitDiagram (α ≫ arrowEndpoint X t))
    (hBase : ∀ v : K _⦋0⦌,
      isIsoArrow ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) v)) :
    isIsoArrow ((simplicialRightConePoint.app K ≫ α).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) := by
  let Q := simplicialJoin K (Δ[0] : SSet.{u})
  let P := rightConeBaseObjects K
  let j := (fullSubcategory Q P).ι
  let p := terminal.from X
  let G := terminal.from Q
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := X) G
  let e' := FullInclusionKanExtension.terminalSectionSpaceIso (D := X) (j ≫ G)
  let A := turn α
  let B := A ≫ e.inv
  have hBe : B ≫ e.hom = A := by
    dsimp only [B]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.of_isIso _⟩
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  have hColimVertex (v : I _⦋0⦌) :
      IsColimitDiagram ((strictSectionVertexEquiv p G (B.app (op ⦋0⦌) v)).val) := by
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hv : (strictSectionVertexEquiv p G (B.app (op ⦋0⦌) (endVertex t))).val =
        α ≫ arrowEndpoint X t := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      change lift (SSet.const (endVertex t)) (𝟙 Q) ≫
        (β_ I Q).hom ≫ uncurry (B ≫ e.hom) = _
      rw [hBe, ← Category.assoc]
      have hswap : lift (SSet.const (endVertex t)) (𝟙 Q) ≫ (β_ I Q).hom =
          lift (𝟙 Q) (SSet.const (endVertex t)) := by apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hswap, ← evaluateFamily]
      exact turn_vertex α t
    exact hv.symm ▸ hColim t
  let a := Subcomplex.lift B (show Subcomplex.range B ≤ pointwiseExtensions P p G from by
    apply range_le_fullSubcategory_of_vertices
    intro v
    apply (mem_fullSubcategory_obj_zero _ _).1
    apply (mem_pointwiseExtensions_vertex P p G _).2
    let z := (strictSectionVertexEquiv p G (B.app (op ⦋0⦌) v))
    have hz : IsPointwiseRelativeLeftKanExtension P
        ((rightConeBaseIso K).inv ≫ simplicialRightConeDiagram.app K ≫ z.val)
        p G z.val :=
      (isPointwiseRelativeLeftKanExtension_rightCone_iff (K := K) p _ G z.val rfl z.property).2
        ((isRelativeColimitDiagram_terminal_iff _).2 (hColimVertex v))
    have hj : (rightConeBaseIso K).inv ≫ simplicialRightConeDiagram.app K = j :=
      rightConeBaseIso_inv_diagram K
    rw [← Category.assoc, hj] at hz
    exact hz)
  let r := pointwiseRestriction P p G
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_pointwiseRestriction P p G ((quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance)
  have hA : IsEquivalenceEdge (A ≫ (pre j).app X) := by
    rw [← turn_pre, isEquivalenceEdge_turn]
    intro v
    rw [show j = (rightConeBaseIso K).inv ≫ simplicialRightConeDiagram.app K from
      (rightConeBaseIso_inv_diagram K).symm, Category.assoc]
    exact hBase ((rightConeBaseIso K).inv.app (op ⦋0⦌) v)
  have hEq : ((a ≫ r) ≫ (commaColimitDiagrams P p G).ι) ≫ e'.hom = A ≫ (pre j).app X := by
    rw [Category.assoc, Category.assoc, pointwiseRestriction_ι_assoc, ← Category.assoc,
      show a ≫ (pointwiseExtensions P p G).ι = B from Subcomplex.lift_ι _ _]
    change B ≫ sectionSpaceRestriction j p G ≫ e'.hom = A ≫ (pre j).app X
    rw [FullInclusionKanExtension.terminalSectionSpaceIso_restriction, ← Category.assoc]
    exact congrArg (· ≫ (pre j).app X) hBe
  have hBaseSec := reflectEquivalenceEdge_trivial e'.hom
    (by rw [trivialKanFibrations_eq_rlp_monomorphisms]; exact MorphismProperty.rlp_of_isIso _ _)
    (hEq.symm ▸ hA)
  let : (sectionSpace p ((fullSubcategory (simplicialJoin K Δ[0]) P).ι ≫ G)).Quasicategory := by
    let : InnerFibration e'.hom := ⟨innerFibrations.of_isIso _⟩
    exact quasicategory_of_innerFibration e'.hom
  have ha := reflectEquivalenceEdge_trivial r hr
    (reflectEquivalenceEdge_full (commaColimitObjects P p G) hBaseSec)
  have hTurn : IsEquivalenceEdge (turn α) := by
    change IsEquivalenceEdge A
    rw [← hBe, ← show a ≫ (pointwiseExtensions P p G).ι = B from Subcomplex.lift_ι _ _]
    exact mapEquivalenceEdge _ (mapEquivalenceEdge _ ha)
  exact (isEquivalenceEdge_turn α).1 hTurn
    ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

set_option backward.isDefEq.respectTransparency false in
private theorem joinedEdge_at_zero {K : SSet.{u}} (v : Point ⟶ K) :
    SSet.const (endVertex 0) ≫ joinedEdge v = v ≫ simplicialRightConeDiagram.app K := by
  rw [← stdSimplex.δ_one_eq_const]
  have h : stdSimplex.δ (1 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact (congrArg SSet.stdSimplex.map (by decide :
      SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
  rw [joinedEdge, ← Category.assoc, h, simplicialJoinInl_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joinedEdge_at_one {K : SSet.{u}} (v : Point ⟶ K) :
    SSet.const (endVertex 1) ≫ joinedEdge v = simplicialRightConePoint.app K := by
  rw [← stdSimplex.δ_zero_eq_const]
  have h : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact (congrArg SSet.stdSimplex.map (by decide :
      SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
  rw [joinedEdge, ← Category.assoc, h]
  exact (simplicialJoinInr_naturality v (𝟙 (Δ[0] : SSet.{u}))).trans (Category.id_comp _)

private theorem app_joinedEdge_at_zero {K : SSet.{u}} (v : Point ⟶ K) :
    (joinedEdge v).app (op ⦋0⦌) (endVertex 0) =
      (simplicialRightConeDiagram.app K).app (op ⦋0⦌) (SSet.yonedaEquiv v) := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (joinedEdge_at_zero v)).trans (SSet.yonedaEquiv_comp _ _))

private theorem app_joinedEdge_at_one {K : SSet.{u}} (v : Point ⟶ K) :
    (joinedEdge v).app (op ⦋0⦌) (endVertex 1) =
      (simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  have h := congrArg SSet.yonedaEquiv (joinedEdge_at_one v)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  have e : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h' := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (simplicialRightConePoint.app K)
  rw [Category.id_comp, e] at h'
  exact h.trans h'

private theorem index_nerveQuasicategory : index.{u}.Quasicategory := by
  let : (simplexCategoryNerve.{u}).Quasicategory := inferInstanceAs ((nerve _).Quasicategory)
  exact quasicategory_op

set_option backward.isDefEq.respectTransparency false in
private theorem index_opNerveVertex (a : AsSmall.{u} SimplexCategory) :
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      (nerveVertex (Opposite.op a)) = SSet.opObjEquiv.symm (nerveVertex a) := by
  apply SSet.opObjEquiv.injective
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (SSet.opObjEquiv ((nerveOpIso _).hom.app (op ⦋0⦌)
      (nerveVertex (Opposite.op a)))).obj 0 = _
  rw [nerveOpIso_hom_app_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_edge_to_degreeZero (v : index.{u} _⦋0⦌) :
    ∃ d : I ⟶ index.{u}, d.app (op ⦋0⦌) (endVertex 0) = v ∧
      d.app (op ⦋0⦌) (endVertex 1) = SSet.yonedaEquiv degreeZeroPoint := by
  obtain ⟨a, ha⟩ := nerveVertex_surjective (SSet.opObjEquiv v)
  let p : (AsSmall.up (C := SimplexCategory)).obj ⦋0⦌ ⟶ a :=
    (AsSmall.up (C := SimplexCategory)).map (SimplexCategory.const ⦋0⦌ ((AsSmall.down).obj a) 0)
  let e : (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) _⦋1⦌ := ComposableArrows.mk₁ p.op
  let d := SSet.yonedaEquiv.symm e ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  refine ⟨d, ?_, ?_⟩
  · have hd : stdSimplex.δ (1 : Fin 2) ≫ d =
        SSet.yonedaEquiv.symm (nerveVertex (Opposite.op a)) ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).hom := by
      dsimp only [d]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (fun x ↦ SSet.yonedaEquiv.symm x ≫ _) (ComposableArrows.ext₀ rfl)
    rw [stdSimplex.δ_one_eq_const] at hd
    have hy := congrArg SSet.yonedaEquiv hd
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply, index_opNerveVertex, ha, Equiv.symm_apply_apply] at hy
    exact hy
  · have hd : stdSimplex.δ (0 : Fin 2) ≫ d =
        SSet.yonedaEquiv.symm (nerveVertex (Opposite.op ((AsSmall.up (C := SimplexCategory)).obj ⦋0⦌))) ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).hom := by
      dsimp only [d]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (fun x ↦ SSet.yonedaEquiv.symm x ≫ _) (ComposableArrows.ext₀ rfl)
    rw [stdSimplex.δ_zero_eq_const] at hd
    have hy := congrArg SSet.yonedaEquiv hd
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply, index_opNerveVertex] at hy
    change d.app (op ⦋0⦌) (endVertex 1) = SSet.yonedaEquiv degreeZeroPoint.{u}
    rw [degreeZeroPoint, SSet.yonedaEquiv_const]
    exact hy

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 6.2.3.16.** An equivalence can be detected by pulling back
along an effective epimorphism. The source and target conclusions are the
vertical edges of the specified coherent square.

The only colimits required are indexed by the opposite simplex nerve.
The effective epimorphism is presented by the original augmented Čech colimit diagram. -/
theorem isIso_of_effectiveEpimorphism_pullback {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hs : IsLimitDiagram (arrowCoherentSquare s))
    (hCover : HasEffectiveCechNerve (s ≫ arrowEndpoint X 1))
    (hIso : IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))) :
    IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) := by
  obtain ⟨V, _, hV, hAug⟩ := hCover
  let q : simplicialRightCone index.{u} ⟶ X := augmentedSimplicialObjectConeEquiv X V
  let p := arrowEndpoint X 1
  have hp : IsCartesianFibration p := hUniv.1
  change joinedEdge degreeZeroPoint ≫ q = s ≫ arrowEndpoint X 1 at hAug
  obtain ⟨α, hα, hOriginal, hCart⟩ := extend_cartesian_cone hp q degreeZeroPoint s hAug hs
  have hq : IsColimitDiagram (α ≫ arrowEndpoint X 1) := hα.symm ▸ hV.2
  have hq' : IsColimitDiagram (α ≫ arrowEndpoint X 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColim).1 hUniv α hCart hq
  have hc : ∀ t : Fin 2, IsColimitDiagram (α ≫ arrowEndpoint X t) := by
    intro t
    fin_cases t
    · exact hq'
    · exact hq
  have h0 : isIsoArrow ((simplicialRightConeDiagram.app index ≫ α).app (op ⦋0⦌)
      (SSet.yonedaEquiv degreeZeroPoint)) := by
    have h := congrArg (fun a : I ⟶ arrows X ↦ a.app (op ⦋0⦌) (endVertex 0)) hOriginal
    change α.app (op ⦋0⦌) ((joinedEdge degreeZeroPoint).app (op ⦋0⦌) (endVertex 0)) = _ at h
    rw [app_joinedEdge_at_zero] at h
    exact h.symm ▸ hIso
  have hBase (v : index.{u} _⦋0⦌) :
      isIsoArrow ((simplicialRightConeDiagram.app index ≫ α).app (op ⦋0⦌) v) := by
    obtain ⟨d, hsrc, htgt⟩ := exists_edge_to_degreeZero v
    have hcart := (isCartesianTransformation_iff_cartesianEdges α).1 hCart
      (d ≫ simplicialRightConeDiagram.app index)
    rw [Category.assoc] at hcart
    have ht : isIsoArrow ((d ≫ simplicialRightConeDiagram.app index ≫ α).app (op ⦋0⦌)
        (endVertex 1)) := by
      change isIsoArrow ((simplicialRightConeDiagram.app index ≫ α).app (op ⦋0⦌) (d.app _ _))
      rwa [htgt]
    have hh := isIsoArrow_of_cartesian hcart ht
    change isIsoArrow ((simplicialRightConeDiagram.app index ≫ α).app (op ⦋0⦌) (d.app _ _)) at hh
    rwa [hsrc] at hh
  let : index.{u}.Quasicategory := index_nerveQuasicategory
  have hf := isIso_at_apex_of_colimits α hc hBase
  have h := congrArg (fun a : I ⟶ arrows X ↦ a.app (op ⦋0⦌) (endVertex 1)) hOriginal
  change α.app (op ⦋0⦌) ((joinedEdge degreeZeroPoint).app (op ⦋0⦌) (endVertex 1)) = _ at h
  rw [app_joinedEdge_at_one] at h
  exact h ▸ hf

end

end HigherToposTheory
