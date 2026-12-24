module

import HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.InitialObjectDuality
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
The ordinary covariant representable at the target of the walking arrow gives
the strict Kan diagram from the empty space to a point. Its left fibration is
the raised relative nerve. We use its canonical comparison with the pointed
classifier to check the original corepresenting maps and point inclusion.
-/

open CategoryTheory Limits Opposite SSet MorphismProperty
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev A := Fin 2
private abbrev topVertex : A := 1
private abbrev F : A ⥤ SSet.{0} :=
  coyoneda.obj (op topVertex) ⋙ SimplicialObject.const (Type 0)

private theorem F_kan (a : A) : (F.obj a).KanComplex :=
  kanComplex_const (topVertex ⟶ a)

private abbrev liftSetFixture := SSet.uliftFunctor.{1, 0}
private abbrev B := liftSetFixture.obj (nerve A)
private abbrev T := liftSetFixture ⋙ SSet.opFunctor.{1}
private abbrev E₀ := liftSetFixture.obj (relativeNerve F)
private abbrev E := T.obj (relativeNerve F).op
private abbrev baseIso : T.obj (nerve A).op ≅ B := opFunctorCompOpFunctorIso.app B
private abbrev p : E ⟶ B := T.map (opFunctor.map (relativeNerveProjection F)) ≫ baseIso.hom
private abbrev b : B ⟶ spaces.{0} := strictKanDiagramNerve F F_kan

private instance : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance

private theorem p_leftFibration : leftFibrations p :=
  leftFibrations.comp_mem _ _ ((rightFibrations_iff_op_leftFibrations _).1
    (rightFibrations_ulift.{0, 1}
      (relativeNerveToCoherentUnstraightening_rightFibrations F F_kan).1))
    (MorphismProperty.of_isIso _ _)

private def relativeSimplex (n : ℕ) : RelativeNerve.Simplex F n :=
  constantBaseSimplex F topVertex ⦋n⦌ (𝟙 topVertex)

private theorem relativeSimplex_unique {n : ℕ} (x : RelativeNerve.Simplex F n) :
    x = relativeSimplex n := by
  have h (i : Fin (n + 1)) : x.base.obj i = topVertex := by
    let v := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋i.val⦌ 0)
    have f : topVertex ⟶ x.base.obj i := (x.value i).app (op ⦋0⦌) v
    exact le_antisymm (Fin.le_last _) (leOfHom f)
  have hb : x.base = (Functor.const _).obj topVertex :=
    CategoryTheory.Functor.ext h (by intros; apply Subsingleton.elim)
  rw [constantBaseSimplex_unique F topVertex ⦋n⦌ x hb]
  apply congrArg (constantBaseSimplex F topVertex ⦋n⦌)
  exact Subsingleton.elim (α := (topVertex ⟶ topVertex)) _ _


private def E₀_terminal : IsTerminal E₀ := by
  let z (X : SSet.{1}) : X ⟶ E₀ :=
    { app d := ↾fun _ ↦ ULift.up (relativeSimplex d.unop.len)
      naturality := by
        intros
        apply ConcreteCategory.hom_ext
        intro _
        apply ULift.ext
        exact relativeSimplex_unique _ }
  apply IsTerminal.ofUniqueHom z
  intro X m
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact ULift.ext (relativeSimplex_unique (m.app d a).down)

private abbrev compareRight := relativeNerveToCoherentUnstraightening F

private abbrev middle : Over B :=
  Over.mk (T.map (ordinaryOppositeUnstraightening F).hom ≫ baseIso.hom)

set_option backward.isDefEq.respectTransparency false in
private def classifyMiddle : Over.mk p ⟶ middle :=
  Over.homMk (T.map compareRight.left) (by
    change T.map compareRight.left ≫ T.map (ordinaryOppositeUnstraightening F).hom ≫ baseIso.hom = _
    rw [← T.map_comp_assoc, compareRight.w]
    rfl)

private def classifyPointed : middle ≅ leftFibrationClassifierPullback b :=
  Over.isoMk (@asIso SSet.{1} _ _ _ (strictKanDiagramPointedLeftComparison F F_kan)
      (isIso_strictKanDiagramPointedLeftComparison F F_kan))
    (strictKanDiagramPointedLeftComparison_projection F F_kan)

private abbrev classify : Over.mk p ⟶ leftFibrationClassifierPullback b :=
  classifyMiddle ≫ classifyPointed.hom

set_option backward.isDefEq.respectTransparency false in
private theorem classify_categorical : SimplicialMap.IsCategoricalEquivalence classify.left := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences_of_leftFibrations_of_vertexFibers classify p_leftFibration
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  intro v
  let f := classifyMiddle
  let g := vertexFiberMap _ _ f.left f.w v
  have hg : g = ((Over.pullback v).map f).left := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hw : simplicialGeometricWeakEquivalences g :=
    geometric_liftOpposite_vertexFiberMap compareRight
      (relativeNerveToCoherentUnstraightening_pointwise F F_kan) baseIso v
  let G := Over.pullback v ⋙ Over.forget Δ[0]
  have hG : simplicialGeometricWeakEquivalences (G.map f) := by
    change simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left
    exact hg ▸ hw
  have : IsIso (toKanHomotopyCategory.map (G.map f)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hG
  change IsIso (toKanHomotopyCategory.map (G.map (f ≫ classifyPointed.hom)))
  rw [G.map_comp, Functor.map_comp]
  infer_instance

private def E_terminal : IsTerminal E :=
  E₀_terminal.ofIso (opFunctorCompOpFunctorIso.app E₀).symm

private abbrev chosen : E _⦋0⦌ :=
  (opFunctorCompOpFunctorIso.app E₀).inv.app (op ⦋0⦌) (ULift.up (relativeSimplex 0))

private theorem chosen_initial : SimplicialMap.IsHInitial chosen := by
  let : InnerFibration p := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ p_leftFibration)
  let : E.Quasicategory := quasicategory_of_innerFibration p
  apply (SimplicialMap.isHInitial_iff_isInitial chosen).2
  rw [isInitial_iff_boundary]
  intro n f _
  exact ⟨E_terminal.from _, E_terminal.hom_ext _ _⟩

private abbrev endpoint (a : A) : B _⦋0⦌ := ULift.up (nerveEquiv.symm a)

example : p.app (op ⦋0⦌) chosen = endpoint 1 := rfl

-- The classifier has genuinely different fibers at the two ends.
example : IsEmpty ((leftFibrationClassifierValue b (endpoint 0)) _⦋0⦌) := by
  unfold leftFibrationClassifierValue
  rw [coherentCovariantSpacesLabel_vertex]
  simp only [b, endpoint, strictKanDiagramNerve_vertex, spaces.vertexEquiv_ofKan]
  exact ⟨fun x ↦ (by decide : ¬ (1 : A) ≤ 0) (leOfHom x.down)⟩

example : Nonempty ((leftFibrationClassifierValue b (endpoint 1)) _⦋0⦌) := by
  unfold leftFibrationClassifierValue
  rw [coherentCovariantSpacesLabel_vertex]
  simp only [b, endpoint, strictKanDiagramNerve_vertex, spaces.vertexEquiv_ofKan]
  exact ⟨ULift.up (𝟙 topVertex)⟩

example :
    (∀ a : A, IsIso (toKanHomotopyCategory.map
      (leftFibrationClassifierCorepresentingMap chosen classify (endpoint a)))) ∧
      covariantHEquivalences B (leftFibrationPointInclusion p chosen) := by
  have h := corepresentableLeftFibration_tfae_of_categoricalEquivalence p p_leftFibration chosen
    b classify classify_categorical
  have hMaps : ∀ s : B _⦋0⦌,
      IsIso (toKanHomotopyCategory.map (leftFibrationClassifierCorepresentingMap chosen classify s)) :=
    (h.out 1 2).2 chosen_initial
  exact ⟨fun a ↦ hMaps (endpoint a), (h.out 2 3).1 chosen_initial⟩

example :
    toKanHomotopyCategory.map
        (oppositeSimplicialPoint (leftFibrationClassifierValuePoint chosen classify) ≫
          leftFibrationClassifierFiberComparison b (p.app (op ⦋0⦌) chosen)) =
      toKanHomotopyCategory.map (leftFibrationClassifierFiberPoint chosen classify) :=
  leftFibrationClassifierValuePoint_comp_fiberComparison chosen classify

-- The identity diagram of the walking arrow has its ordinary colimit cocone at the target.
private def walkingCocone : Cocone (𝟭 A) where
  pt := topVertex
  ι := { app := fun i ↦ homOfLE (Fin.le_last i), naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def walkingCocone_colimit : IsColimit walkingCocone where
  desc c := c.ι.app topVertex
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

example : IsCorepresentableLeftFibration
    (simplicialUndercategoryProjection (nerveMap (𝟭 A))) := by
  apply (isCorepresentableLeftFibration_simplicialUndercategoryProjection_iff _).2
  let d := nerveMap (𝟭 A)
  let c := (simplicialUndercategoryVertexEquiv d).symm
    ⟨nerveCoconeDiagram walkingCocone, nerveCoconeDiagram_inl walkingCocone⟩
  refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
  change IsColimitDiagram ((simplicialUndercategoryVertexEquiv d)
    ((simplicialUndercategoryVertexEquiv d).symm _)).val
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_nerveCoconeDiagram_iff walkingCocone).2 ⟨walkingCocone_colimit⟩
