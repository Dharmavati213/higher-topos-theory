module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
public import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Evaluation of the Yoneda map

The functor of [HTT §5.1.3, printed p. 320](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338)
is obtained by currying the two-variable realization–singular Hom. Its evaluation
at an original vertex in the contravariant variable is the nerve of the enriched
Hom from the corresponding realization–singular object, with its original
postcomposition action.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev O := NativeCoherentOpposite.O
private abbrev N := simplicialNerveFunctor.{u}

private abbrev spaceUnit (A : SSet.{u}) : A ⟶ N.obj (realizationSingularCategory A) :=
  topologicalCoherentRealizationAdjunction.unit.app A

/-- The actual curried Yoneda simplicial map of HTT §5.1.3. -/
def printedYonedaEmbedding (A : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj A ⟶ (ihom (SSet.uliftFunctor.{u + 1, u}.obj A.op)).obj spaces.{u} :=
  curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} A.op A ≫ printedYonedaMap A)

/-- The original vertex, lifted into the opposite indexing shape of presheaves. -/
abbrev printedYonedaEvaluationVertex {A : SSet.{u}} (x : A _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}.obj A.op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm x)

/-- The realization–singular object of an original vertex. -/
abbrev printedYonedaObject {A : SSet.{u}} (x : A _⦋0⦌) : realizationSingularCategory A :=
  LeanFormalizations.Quasicategories.RightMappingComparison.vertex
    coherentRealization coherentRealizationObjectsIso x

set_option backward.isDefEq.respectTransparency false in
/-- The topological realization–singular unit sends an original vertex to its
original object under the coherent nerve's vertex identification. -/
theorem printedYonedaObject_unit {A : SSet.{u}} (x : A _⦋0⦌) :
    coherentNerveVertexEquiv (realizationSingularCategory A)
      ((topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x) =
      printedYonedaObject x := by
  let t := topologicalCoherentRealization.obj A
  let v := (topUnit A).app (op ⦋0⦌) x
  have h : topologicalNerveVertexEquiv t v =
      LeanFormalizations.Quasicategories.RightMappingComparison.vertex
        coherentRealization coherentRealizationObjectsIso x := by
    rw [← topologicalCoherentRealizationCounit_obj, ←
      LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map coherentRealization
        coherentRealizationObjectsIso (topUnit A)]
    exact congrArg (fun g : t ⟶ t ↦ g.obj (printedYonedaObject x))
      (topologicalCoherentRealizationAdjunction.left_triangle_components A)
  exact h

/-- The enriched Hom out of the original vertex, acting on its target variable. -/
def printedYonedaEvaluationLabel {A : SSet.{u}} (x : A _⦋0⦌) :
    EnrichedFunctor SSet.{u} (realizationSingularCategory A) KanCat.{u} :=
  (SimplicialCategoryProduct.pair
      (constantLabel (realizationSingularCategory A) (O (realizationSingularCategory A))
        (op (printedYonedaObject x))) (𝟙 (realizationSingularCategory A))).comp SSet.{u}
    (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A))

private theorem liftedProduct_apply {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a : (SSet.uliftFunctor.{u + 1, u}.obj X).obj d) (b : (SSet.uliftFunctor.{u + 1, u}.obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y).app d ⟨a, b⟩ = ULift.up (a.down, b.down) := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{u + 1, u} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{u + 1, u} X Y) d) ⟨a, b⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeUnit_constant (A : SSet.{u}) (x : A _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{u}).obj d) :
    ((opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom).app d
      ((SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op).app d s)) =
      constantLabel (cosimplicialThickening.obj d.unop) (O (realizationSingularCategory A))
        (op (printedYonedaObject x)) := by
  have h := LeanFormalizations.Quasicategories.opFunctor_map_const_vertex x
  let e := SSet.stdSimplex.opIso (⦋0⦌)
  have hs : (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op) ≫
      opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom =
      e.inv ≫ opFunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A) ≫ spaceUnit A) ≫
        (reversedNerveIso (realizationSingularCategory A)).hom := by
    rw [Functor.map_comp, h]
    simp [e]
  change ((SSet.const (opObjEquiv.symm x) ≫ opFunctor.map (spaceUnit A) ≫
    (reversedNerveIso (realizationSingularCategory A)).hom).app d) s = _
  rw [hs]
  -- The result is independent of the input to the one-point simplicial set.
  change (reversedNerveIso (realizationSingularCategory A)).hom.app d
    (opObjEquiv.symm ((spaceUnit A).app d
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A).app d
        (opObjEquiv (e.inv.app d s))))) = _
  rw [topUnit_const]
  change (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
    (enrichedOppositeFunctor (constantLabel _ _ (printedYonedaObject x))) = _
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [constantLabel, EnrichedOver.constant, enrichedOppositeFunctor, eHomEquiv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the curried Yoneda map at an original vertex is precisely the
fixed-source enriched Hom nerve, as an equality of simplicial maps. -/
theorem printedYonedaEmbedding_evaluation {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      SSet.uliftFunctor.{u + 1, u}.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel x) := by
  rw [comp_evalAtVertex, printedYonedaEmbedding, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (printedYonedaMap A).app d
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} A.op A).app d
        ⟨(SSet.const (printedYonedaEvaluationVertex x)).app d s, s⟩) =
    ((spaceUnit A).app d s.down).comp SSet.{u} (printedYonedaEvaluationLabel x)
  rw [liftedProduct_apply, printedYonedaMap_simplex]
  let a : (Δ[0] : SSet.{u}).obj d := (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))).app d s.down
  change (SimplicialCategoryProduct.pair
      ((opFunctor.map (spaceUnit A) ≫ (reversedNerveIso _).hom).app d
        ((SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op).app d a))
      ((spaceUnit A).app d s.down)).comp SSet.{u} _ = _
  rw [oppositeUnit_constant]
  let B := realizationSingularCategory A
  let D := cosimplicialThickening.obj d.unop
  let F : D ⟶ B := (spaceUnit A).app d s.down
  let T := coherentTwoVariableHom B (rsKan A)
  let G : B ⟶ SimplicialCategoryProduct.obj (O B) B :=
    SimplicialCategoryProduct.pair (constantLabel B (O B) (op (printedYonedaObject x))) (𝟙 B)
  have hPair : SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F =
      F ≫ G := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · change SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F ≫
          SimplicialCategoryProduct.π₁ (O B) B = (F ≫ G) ≫ SimplicialCategoryProduct.π₁ (O B) B
      rw [SimplicialCategoryProduct.pair_π₁, Category.assoc]
      dsimp only [G]
      rw [SimplicialCategoryProduct.pair_π₁]
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun i j ↦ ?_)
      let z : O B := op (printedYonedaObject x)
      simp only [eqToHom_refl, Category.comp_id]
      let e := eId SSet.{u} z
      change SemiCartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ e =
        F.map i j ≫ SemiCartesianMonoidalCategory.toUnit (F.obj i ⟶[SSet.{u}] F.obj j) ≫ e
      rw [SemiCartesianMonoidalCategory.comp_toUnit_assoc]
    · change SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F ≫
          SimplicialCategoryProduct.π₂ (O B) B = (F ≫ G) ≫ SimplicialCategoryProduct.π₂ (O B) B
      rw [SimplicialCategoryProduct.pair_π₂, Category.assoc]
      dsimp only [G]
      rw [SimplicialCategoryProduct.pair_π₂, Category.comp_id]
  change (SimplicialCategoryProduct.pair (constantLabel D (O B) (op (printedYonedaObject x))) F).comp
    SSet.{u} T = F.comp SSet.{u} (G.comp SSet.{u} T)
  rw [hPair]
  exact EnrichedFunctor.comp_assoc F G T

/-- Given any simplicial parameter, evaluate the actual map of right mapping
spaces by postcomposing its join extension. The resulting family is exactly the
one from the fixed-source enriched Hom nerve, including its two endpoints. -/
theorem printedYonedaRightMappingFamily_evaluation {A : SSet.{u}} (x : A _⦋0⦌)
    {T : SSet.{u + 1}} (a b : (SSet.uliftFunctor.{u + 1, u}.obj A) _⦋0⦌)
    (f : T ⟶ rightMappingSpace a b) :
    (rightMappingSpaceHomEquiv T
      ((printedYonedaEmbedding A).app (op ⦋0⦌) a)
      ((printedYonedaEmbedding A).app (op ⦋0⦌) b)
      (f ≫ rightMappingSpaceMap (printedYonedaEmbedding A) a b)).val ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      (rightMappingSpaceHomEquiv T a b f).val ≫
        (SSet.uliftFunctor.{u + 1, u}.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
          liftedSimplicialNerveMap (printedYonedaEvaluationLabel x)) := by
  rw [rightMappingSpaceMap_homEquiv, Category.assoc, printedYonedaEmbedding_evaluation]

/-- The space at a target object in the fixed-source restriction is its
enriched Hom from the original source. -/
theorem printedYonedaEvaluationLabel_obj {A : SSet.{u}} (x : A _⦋0⦌)
    (y : realizationSingularCategory A) :
    ((printedYonedaEvaluationLabel x).obj y).obj = (printedYonedaObject x ⟶[SSet.{u}] y) := by
  rfl

/-- The identity of the original realization–singular object, as a vertex
of its simplicial endomorphism space. -/
abbrev printedYonedaIdentity {A : SSet.{u}} (x : A _⦋0⦌) :
    (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject x) _⦋0⦌ :=
  (eId SSet.{u} (printedYonedaObject x)).app (op ⦋0⦌) PUnit.unit

/-- The actual enriched Hom action of the fixed-source restriction on a
map from the original vertex. The two value spaces are written as enriched Homs. -/
def printedYonedaEvaluationOnHom {A : SSet.{u}} (x : A _⦋0⦌)
    (y : realizationSingularCategory A) :
    (printedYonedaObject x ⟶[SSet.{u}] y) ⟶
      (ihom (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject x)).obj
        (printedYonedaObject x ⟶[SSet.{u}] y) :=
  (printedYonedaEvaluationLabel x).map (printedYonedaObject x) y

set_option backward.isDefEq.respectTransparency false in
/-- Enriched postcomposition in the fixed-source Yoneda restriction sends
the literal original identity to the input map, in every simplicial degree. -/
theorem printedYonedaEvaluationLabel_identity {A : SSet.{u}} (x : A _⦋0⦌)
    (y : realizationSingularCategory A) :
    printedYonedaEvaluationOnHom x y ≫
      evalAtVertex (printedYonedaIdentity x) (printedYonedaObject x ⟶[SSet.{u}] y) = 𝟙 _ := by
  let a := printedYonedaObject x
  let B := realizationSingularCategory A
  let f := (SimplicialCategoryProduct.pair (constantLabel B (O B) (op a)) (𝟙 B)).map a y
  change (f ≫ MonoidalClosed.curry (homAction (B := B) (op a, a) (op a, y))) ≫
    evalAtVertex (printedYonedaIdentity x) (a ⟶[SSet.{u}] y) = 𝟙 _
  rw [comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro g
  have hConst :
      (SSet.const (printedYonedaIdentity x) : (a ⟶[SSet.{u}] y) ⟶
        (a ⟶[SSet.{u}] a)).app d g = idAt a d := by
    have h := ConcreteCategory.congr_hom
      ((eId SSet.{u} a).naturality (d.unop.const ⦋0⦌ 0).op) PUnit.unit
    exact h.symm
  change cmp (x := a) (y := a) (z := y) (idAt a d)
      (cmp (x := a) (y := a) (z := y) ((SSet.const (printedYonedaIdentity x)).app d g) g) = g
  rw [hConst, id_cmp, id_cmp]

/-- The literal presheaf vertex of the curried printed Yoneda map. -/
abbrev printedYonedaVertex {A : SSet.{u}} (x : A _⦋0⦌) :=
  (printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up x)

/-- The presheaf at the literal vertex of the curried printed Yoneda map. -/
def printedYonedaPresheaf {A : SSet.{u}} (x : A _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}.obj A.op) ⟶ spaces.{u} :=
  (SSet.functionSpaceVertexEquiv _ _).symm (printedYonedaVertex x)

/-- Viewing the presheaf map as a function-space vertex gives the original
vertex of the curried printed embedding. -/
theorem printedYonedaPresheaf_asVertex {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaVertex x =
      SSet.functionSpaceVertexEquiv _ _ (printedYonedaPresheaf x) := by
  exact (Equiv.apply_symm_apply _ _).symm

private abbrev L := SSet.uliftFunctor.{u + 1, u}

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaPresheaf_eq_restriction {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaPresheaf x =
      lift (𝟙 _) (SSet.const (ULift.up x)) ≫ Functor.LaxMonoidal.μ L A.op A ≫
        printedYonedaMap A := by
  let B := L.obj A.op
  let q := lift (𝟙 B) (SSet.const (Y := (Δ[0] : SSet.{u + 1})) (SSet.yonedaEquiv (𝟙 Δ[0])))
  have h := uncurry_functionSpaceDiagramPoint (printedYonedaPresheaf x) (Δ[0] : SSet.{u + 1})
  rw [show (SSet.const (X := (Δ[0] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
  change uncurry (SSet.yonedaEquiv.symm
    (functionSpaceVertexEquiv _ _ (printedYonedaPresheaf x))) = fst B Δ[0] ≫ _ at h
  rw [printedYonedaPresheaf, Equiv.apply_symm_apply] at h
  have h' := congrArg (fun f ↦ q ≫ f) h
  rw [← Category.assoc q, CartesianMonoidalCategory.lift_fst, Category.id_comp] at h'
  rw [printedYonedaPresheaf, ← h', ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
    printedYonedaEmbedding, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- The actual lifted realization–singular unit on the presheaf indexing
shape, with values in the opposite of the lifted coherent nerve. -/
def printedYonedaPresheafPresentation (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}.obj A.op) ⟶
      (simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory A))).op :=
  L.map (opFunctor.map (spaceUnit A)) ≫
    opFunctor.map (coherentYonedaLiftNerveIso (realizationSingularCategory A)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaPresheafPresentation_op (A : SSet.{u}) :
    opFunctor.map (printedYonedaPresheafPresentation A) ≫ (opFunctorCompOpFunctorIso.app _).hom =
      L.map ((opFunctorCompOpFunctorIso.app A).hom ≫ spaceUnit A) ≫
        (coherentYonedaLiftNerveIso (realizationSingularCategory A)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- As a simplicial map on the original opposite index, the literal
presheaf vertex is the coherent nerve of the enriched representable. -/
theorem printedYonedaPresheaf_eq {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaPresheaf x =
      coherentCovariantYonedaDiagram (printedYonedaPresheafPresentation A)
        (printedYonedaObject x) (fun b ↦
          singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj A) b
            (printedYonedaObject x)) := by
  let B := realizationSingularCategory A
  let a := printedYonedaObject x
  let h (b : B) := rsKan A b a
  let e := simplicialNerveOppositeIso KanCat.{u}
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  apply opFunctor.map_injective
  apply (cancel_mono e.hom).1
  rw [coherentCovariantYonedaDiagram_op, printedYonedaPresheafPresentation_op, Category.assoc,
    liftedRepresentableNerve]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let t := opObjEquiv s
  let w : A.op.obj d := t.down
  let G := presheafLabel a h
  let F := (spaceUnit A).app d (opObjEquiv w)
  let c : (Δ[0] : SSet.{u}).obj d := (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))).app d w
  change (e.app d).toEquiv (opObjEquiv.symm ((printedYonedaPresheaf x).app d t)) = F.comp SSet.{u} G
  rw [← Equiv.eq_symm_apply]
  apply opObjEquiv.injective
  change (printedYonedaPresheaf x).app d t = opObjEquiv (e.inv.app d (F.comp SSet.{u} G))
  rw [printedYonedaPresheaf_eq_restriction]
  change (printedYonedaMap A).app d ((Functor.LaxMonoidal.μ L A.op A).app d
    ⟨t, (SSet.const (ULift.up x)).app d t⟩) = _
  rw [liftedProduct_apply, printedYonedaMap_simplex]
  change (SimplicialCategoryProduct.pair
      ((opFunctor.map (spaceUnit A) ≫ (reversedNerveIso B).hom).app d w)
      ((spaceUnit A).app d ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A).app d c))).comp SSet.{u} _ = _
  rw [topUnit_const, inverseOppositeNerve_comp]
  exact hom_fixed (rsKan A) a ((reversedNerveIso B).hom.app d (opObjEquiv.symm F))

set_option backward.isDefEq.respectTransparency false in
/-- The lifted presentation sends the original vertex to the original
realization–singular object, viewed in the opposite nerve. -/
theorem printedYonedaPresheafPresentation_vertex {A : SSet.{u}} (x : A _⦋0⦌) :
    (printedYonedaPresheafPresentation A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) =
      coherentCovariantYonedaVertex (printedYonedaObject x) := by
  let B := realizationSingularCategory A
  let v := coherentNerveVertexEquiv (coherentYonedaLift B)
  apply opObjEquiv.injective
  apply v.injective
  change v ((coherentYonedaLiftNerveIso B).hom.app (op ⦋0⦌) (ULift.up ((spaceUnit A).app (op ⦋0⦌) x))) =
    v (v.symm (coherentYonedaLiftObject (printedYonedaObject x)))
  rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
  exact congrArg coherentYonedaLiftObject (printedYonedaObject_unit x)

set_option backward.isDefEq.respectTransparency false in
/-- The value of the literal presheaf at an original indexing vertex is
the realization–singular Hom of the two original objects. -/
theorem printedYonedaPresheaf_vertex {A : SSet.{u}} (x y : A _⦋0⦌) :
    (spaces.vertexEquiv ((printedYonedaPresheaf x).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex y))).obj =
      (printedYonedaObject y ⟶[SSet.{u}] printedYonedaObject x) := by
  rw [printedYonedaPresheaf_eq, coherentCovariantYonedaDiagram_vertex, printedYonedaPresheafPresentation_vertex]
  simp only [coherentCovariantYonedaVertex, Equiv.apply_symm_apply]

/-- The pointed-spaces pullback of the literal printed presheaf is the
pullback of the point undercategory in the opposite realization–singular
presentation. The bases of the two left fibrations coincide. -/
def printedYonedaPresheafPullbackIso {A : SSet.{u}} (x : A _⦋0⦌) :
    Over.mk (pullback.snd (simplicialUndercategoryProjection (SSet.const (X := Δ[0])
      ((printedYonedaPresheafPresentation A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x))))
      (printedYonedaPresheafPresentation A)) ≅
    Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)) :=
  (printedYonedaPresheafPresentation_vertex x).symm ▸
    (printedYonedaPresheaf_eq x).symm ▸
      coherentCovariantYonedaDiagramIso (printedYonedaPresheafPresentation A)
        (printedYonedaObject x) (fun b ↦ rsKan A b (printedYonedaObject x))

/-- The strict point undercategory on the original opposite index. After
reversal this is the strict point overcategory of the original source. -/
abbrev printedYonedaStrictSlice {A : SSet.{u}} (x : A _⦋0⦌) :=
  simplicialUndercategory (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))

/-- The projection of the strict point undercategory to the original
opposite index. -/
abbrev printedYonedaStrictProjection {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaStrictSlice x ⟶ SSet.uliftFunctor.{u + 1, u}.obj A.op :=
  simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))

/-- The literal identity point in the strict slice of the original vertex. -/
def printedYonedaStrictIdentity {A : SSet.{u}} (x : A _⦋0⦌) :
    (Δ[0] : SSet.{u + 1}) ⟶ printedYonedaStrictSlice x :=
  SSet.const (pointUndercategoryIdentity (printedYonedaEvaluationVertex x)) ≫
    (simplicialUndercategoryIsoShared _).inv

/-- The strict slice identity projects to its original opposite vertex. -/
theorem printedYonedaStrictIdentity_projection {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaStrictIdentity x ≫ printedYonedaStrictProjection x =
      SSet.const (printedYonedaEvaluationVertex x) := by
  rw [printedYonedaStrictIdentity, printedYonedaStrictProjection, ← simplicialUndercategoryIsoShared_projection
    (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x)), Category.assoc, Iso.inv_hom_id_assoc]
  exact pointUndercategoryIdentity_comp_projection _

/-- The literal identity in the strict slice has the left-anodyne
restriction property for any quasicategory used as the original index. -/
theorem printedYonedaStrictIdentity_leftAnodyne {A : SSet.{u}} [A.Quasicategory] (x : A _⦋0⦌) :
    leftAnodyneExtensions (printedYonedaStrictIdentity x) := by
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (L.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  exact leftFibrations.llp.comp_mem _ _
    (isInitial_pointUndercategoryIdentity (printedYonedaEvaluationVertex x)).leftAnodyneExtensions_point
    (MorphismProperty.of_isIso _ (simplicialUndercategoryIsoShared _).inv)

private def strictPresentationMap {A : SSet.{u}} (x : A _⦋0⦌) :=
  simplicialUndercategoryChange
    (r := SSet.const (X := Δ[0]) ((printedYonedaPresheafPresentation A).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex x)))
    (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))
    (𝟙 _) (printedYonedaPresheafPresentation A) (by rw [Category.id_comp, SSet.const_comp])

private theorem pointSliceIdentity_extension {C : SSet.{u}} (x : C _⦋0⦌) :
    (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) x) Δ[0]
      (SSet.const (pointUndercategoryIdentity x) ≫ (simplicialUndercategoryIsoShared _).inv)).val =
      SSet.const x := by
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  let e := simplicialUndercategoryIsoShared (SSet.const (X := Δ[0]) x)
  let z := pointUndercategoryIdentity x
  have he : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) z
  have hr := congrArg (fun f ↦ f.right) he
  change ((simplicialUndercategoryIsoShared _).hom.app _ (e.inv.app _ z)).right = z.right at hr
  rw [simplicialUndercategoryIsoShared_hom_app_right] at hr
  exact hr.trans (show z.right = SSet.const x from rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem strictPresentationMap_identity {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaStrictIdentity x ≫ strictPresentationMap x =
      SSet.const (pointUndercategoryIdentity
        ((printedYonedaPresheafPresentation A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x))) ≫
          (simplicialUndercategoryIsoShared _).inv := by
  let a := printedYonedaEvaluationVertex x
  let j := printedYonedaPresheafPresentation A
  apply (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) (j.app (op ⦋0⦌) a)) Δ[0]).injective
  apply Subtype.ext
  rw [strictPresentationMap, simplicialUndercategoryHomEquiv_change, printedYonedaStrictIdentity,
    pointSliceIdentity_extension, pointSliceIdentity_extension, SSet.const_comp, SSet.comp_const]

/-- The strict representable maps over the original base to the classifier
pullback of the actual printed presheaf. This uses ambient change of the
point slice followed by the coherent classifier isomorphism. -/
def printedYonedaStrictToPullback {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaStrictSlice x ⟶ pullback pointedSpacesProjection (printedYonedaPresheaf x) :=
  pullback.lift (strictPresentationMap x) (printedYonedaStrictProjection x)
    (simplicialUndercategoryChange_projection _ _ _ _) ≫ (printedYonedaPresheafPullbackIso x).hom.left

set_option backward.isDefEq.respectTransparency false in
/-- The representable comparison lies over the original opposite base. -/
theorem printedYonedaStrictToPullback_projection {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaStrictToPullback x ≫ pullback.snd pointedSpacesProjection (printedYonedaPresheaf x) =
      printedYonedaStrictProjection x := by
  let q := simplicialUndercategoryProjection (SSet.const (X := Δ[0])
    ((printedYonedaPresheafPresentation A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)))
  have hw : (printedYonedaPresheafPullbackIso x).hom.left ≫
      pullback.snd pointedSpacesProjection (printedYonedaPresheaf x) =
      pullback.snd q (printedYonedaPresheafPresentation A) :=
    Over.w (printedYonedaPresheafPullbackIso x).hom
  rw [printedYonedaStrictToPullback, Category.assoc, hw, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The original identity maps to the identity in the presented point
slice and then to the corresponding point of the actual classifier. -/
theorem printedYonedaStrictToPullback_identity {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x =
      pullback.lift
        (SSet.const (pointUndercategoryIdentity
          ((printedYonedaPresheafPresentation A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x))) ≫
            (simplicialUndercategoryIsoShared _).inv)
        (SSet.const (printedYonedaEvaluationVertex x))
        (by
          rw [← simplicialUndercategoryIsoShared_projection, Category.assoc, Iso.inv_hom_id_assoc,
            pointUndercategoryIdentity_comp_projection, SSet.const_comp]) ≫
        (printedYonedaPresheafPullbackIso x).hom.left := by
  rw [printedYonedaStrictToPullback, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, strictPresentationMap_identity]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, printedYonedaStrictIdentity_projection]

end

end HigherToposTheory
