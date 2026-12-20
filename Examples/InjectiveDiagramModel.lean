module

import HigherToposTheory.Chapter1.InjectiveDiagramModel
import HigherToposTheory.Chapter1.DiagramGoodCellDescent
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.DiagramCompactPushouts
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.Tactic.FinCases

/-!
In the model on sets with injections as cofibrations and all maps as weak
equivalences, every surjection is a trivial fibration. For a walking-arrow
diagram, a point at the target can force a lifting obstruction at the source.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra
open HigherToposTheory ComposableArrows

namespace HigherToposTheoryExamples

noncomputable section

private abbrev Sets := Type
private abbrev Diagrams := ComposableArrows Sets 1

private def emptyToUnit : PEmpty ⟶ Unit := ↾PEmpty.elim

private theorem surjective_of_emptyToUnit_lift {X Y : Sets} {p : X ⟶ Y}
    (h : HasLiftingProperty emptyToUnit p) : Function.Surjective p := by
  intro y
  let sq : CommSq (↾PEmpty.elim) emptyToUnit p (↾fun _ ↦ y) :=
    ⟨by ext x; exact x.elim⟩
  exact ⟨sq.lift (), ConcreteCategory.congr_hom sq.fac_right ()⟩

private theorem type_lift_of_injective_of_surjective {B C X Y : Sets}
    {i : B ⟶ C} {p : X ⟶ Y} (hi : Function.Injective i) (hp : Function.Surjective p) :
    HasLiftingProperty i p := by
  classical
  refine ⟨fun {a b} sq ↦ ?_⟩
  let l (c : C) : X :=
    if h : ∃ x, i x = c then a h.choose else (hp (b c)).choose
  have hl (x : B) : l (i x) = a x := by
    let h : ∃ t, i t = i x := ⟨x, rfl⟩
    dsimp only [l]
    rw [dite_eq_left h, hi h.choose_spec]
  refine CommSq.HasLift.mk' ⟨↾l, by ext x; exact hl x, ?_⟩
  ext c
  change p (l c) = b c
  by_cases h : ∃ x, i x = c
  · obtain ⟨x, rfl⟩ := h
    rw [hl]
    exact ConcreteCategory.congr_hom sq.w x
  · dsimp only [l]
    rw [dite_eq_right h]
    exact (hp (b c)).choose_spec

private theorem monos_rlp_eq_epis : (monomorphisms Sets).rlp = epimorphisms Sets := by
  ext X Y p
  rw [epimorphisms.iff, CategoryTheory.epi_iff_surjective]
  constructor
  · intro hp
    exact surjective_of_emptyToUnit_lift
      (hp _ (show Mono emptyToUnit from
        (CategoryTheory.mono_iff_injective _).2 (fun x ↦ x.elim)))
  · intro hp B C i hi
    exact type_lift_of_injective_of_surjective
      ((CategoryTheory.mono_iff_injective _).1 hi) hp

@[instance_reducible]
private def setModel : ModelCategory Sets := by
  letI : CategoryWithFibrations Sets := ⟨epimorphisms Sets⟩
  letI : CategoryWithCofibrations Sets := ⟨monomorphisms Sets⟩
  letI : CategoryWithWeakEquivalences Sets := ⟨⊤⟩
  letI : HasFactorization (monomorphisms Sets) (epimorphisms Sets) :=
    ⟨fun {X Y} f ↦ ⟨{
      Z := X ⊕ Y
      i := ↾Sum.inl
      p := ↾Sum.elim f id
      fac := rfl
      hi := (CategoryTheory.ofHom_mono_iff_injective _).2 Sum.inl_injective
      hp := (CategoryTheory.ofHom_epi_iff_surjective _).2 (fun y ↦ ⟨Sum.inr y, rfl⟩) }⟩⟩
  letI : IsWeakFactorizationSystem (monomorphisms Sets) (epimorphisms Sets) := by
    rw [← monos_rlp_eq_epis]
    have : HasFactorization (monomorphisms Sets) (monomorphisms Sets).rlp :=
      monos_rlp_eq_epis.symm ▸ inferInstanceAs
        (HasFactorization (monomorphisms Sets) (epimorphisms Sets))
    exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp ↦ hp i hi)
  letI : IsWeakFactorizationSystem (cofibrations Sets) (trivialFibrations Sets) := by
    change IsWeakFactorizationSystem (monomorphisms Sets) (epimorphisms Sets ⊓ ⊤)
    rw [inf_top_eq]
    infer_instance
  letI : IsWeakFactorizationSystem (trivialCofibrations Sets) (fibrations Sets) := by
    change IsWeakFactorizationSystem (monomorphisms Sets ⊓ ⊤) (epimorphisms Sets)
    rw [inf_top_eq]
    infer_instance
  letI : (weakEquivalences Sets).HasTwoOutOfThreeProperty := by
    change (⊤ : MorphismProperty Sets).HasTwoOutOfThreeProperty
    exact {
      comp_mem := fun _ _ _ _ ↦ trivial
      of_precomp := fun _ _ _ _ ↦ trivial
      of_postcomp := fun _ _ _ _ ↦ trivial }
  exact ModelCategory.mk' _

private abbrev noneDiagram : Diagrams := mk₁ (𝟙 PEmpty)
private abbrev targetDiagram : Diagrams := mk₁ emptyToUnit
private abbrev bothDiagram : Diagrams := mk₁ (𝟙 Unit)

private def addTarget : noneDiagram ⟶ targetDiagram :=
  homMk₁ (𝟙 _) emptyToUnit (by ext x; exact x.elim)

private def addSource : targetDiagram ⟶ bothDiagram :=
  homMk₁ emptyToUnit (𝟙 _) (by ext x; exact x.elim)

private def generator (b : Bool) : Arrow Diagrams :=
  if b then Arrow.mk addSource else Arrow.mk addTarget

private def generators : MorphismProperty Diagrams :=
  ofHoms (fun b : Bool ↦ (generator b).hom)

private instance : IsSmall.{0} generators := isSmall_ofHoms _

private theorem generator_le : generators ≤ (monomorphisms Sets).functorCategory (Fin 2) := by
  rintro _ _ _ ⟨b⟩
  cases b <;> intro j <;> fin_cases j
  · change Mono (𝟙 PEmpty)
    infer_instance
  · exact (CategoryTheory.mono_iff_injective _).2 (fun x ↦ x.elim)
  · exact (CategoryTheory.mono_iff_injective _).2 (fun x ↦ x.elim)
  · change Mono (𝟙 Unit)
    infer_instance

private theorem surjective_target {X Y : Diagrams} {p : X ⟶ Y}
    (hp : generators.rlp p) : Function.Surjective (p.app 1) := by
  intro y
  let top : noneDiagram ⟶ X := homMk₁ (↾PEmpty.elim) (↾PEmpty.elim) (by ext x; exact x.elim)
  let bot : targetDiagram ⟶ Y :=
    homMk₁ (↾PEmpty.elim) (↾fun _ ↦ y) (by ext x; exact x.elim)
  let sq : CommSq top addTarget p bot := ⟨by apply hom_ext₁ <;> (ext x; exact x.elim)⟩
  have : HasLiftingProperty addTarget p := hp _ (ofHoms.mk false)
  exact ⟨sq.lift.app 1 (), ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right 1) ()⟩

private theorem exists_source {X Y : Diagrams} {p : X ⟶ Y} (hp : generators.rlp p)
    (y : Y.left) (x : X.right) (h : p.app 1 x = Y.hom y) :
    ∃ z : X.left, p.app 0 z = y ∧ X.hom z = x := by
  let top : targetDiagram ⟶ X := homMk₁ (↾PEmpty.elim) (↾fun _ ↦ x) (by ext t; exact t.elim)
  let bot : bothDiagram ⟶ Y :=
    homMk₁ (↾fun _ ↦ y) (↾fun _ ↦ Y.hom y) rfl
  let sq : CommSq top addSource p bot := ⟨by
    apply hom_ext₁
    · ext t
      exact t.elim
    · ext t
      exact h⟩
  have : HasLiftingProperty addSource p := hp _ (ofHoms.mk true)
  refine ⟨sq.lift.app 0 (), ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right 0) (), ?_⟩
  exact (ConcreteCategory.congr_hom (naturality' sq.lift 0 1) ()).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left 1) ())

private theorem all_pointwise_monos_lift {X Y : Diagrams} {p : X ⟶ Y}
    (hp : generators.rlp p) :
    ((monomorphisms Sets).functorCategory (Fin 2)).rlp p := by
  classical
  intro U V i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have h₁ : HasLiftingProperty (i.app 1) (p.app 1) :=
    type_lift_of_injective_of_surjective
      ((CategoryTheory.mono_iff_injective _).1 (hi 1)) (surjective_target hp)
  let sq₁ : CommSq (a.app 1) (i.app 1) (p.app 1) (b.app 1) := sq.map ((evaluation _ _).obj 1)
  let h (v : V.obj 0) :=
    exists_source hp (b.app 0 v) (sq₁.lift ((map' V 0 1) v))
      ((ConcreteCategory.congr_hom sq₁.fac_right ((map' V 0 1) v)).trans
        (ConcreteCategory.congr_hom (naturality' b 0 1) v))
  let l (v : V.obj 0) : X.left :=
    if hv : ∃ u : U.obj 0, i.app 0 u = v then a.app 0 hv.choose else (h v).choose
  have hi₀ := (CategoryTheory.mono_iff_injective _).1 (hi 0)
  have hl (u : U.obj 0) : l (i.app 0 u) = a.app 0 u := by
    let hu : ∃ t : U.obj 0, i.app 0 t = i.app 0 u := ⟨u, rfl⟩
    dsimp only [l]
    rw [dite_eq_left hu, hi₀ hu.choose_spec]
  have hl₁ (v : V.obj 0) : p.app 0 (l v) = b.app 0 v := by
    by_cases hv : ∃ u : U.obj 0, i.app 0 u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [hl]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w 0) u
    · dsimp only [l]
      rw [dite_eq_right hv]
      exact (h v).choose_spec.1
  have hl₂ (v : V.obj 0) : X.hom (l v) = sq₁.lift ((map' V 0 1) v) := by
    by_cases hv : ∃ u : U.obj 0, i.app 0 u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [hl]
      exact (ConcreteCategory.congr_hom (naturality' a 0 1) u).symm.trans
        ((ConcreteCategory.congr_hom sq₁.fac_left ((map' U 0 1) u)).symm.trans
          (congrArg sq₁.lift (ConcreteCategory.congr_hom (naturality' i 0 1) u)))
    · dsimp only [l]
      rw [dite_eq_right hv]
      exact (h v).choose_spec.2
  refine CommSq.HasLift.mk' ⟨homMk₁ (↾l) sq₁.lift (by ext v; exact (hl₂ v).symm), ?_, ?_⟩
  · exact hom_ext₁ (by ext u; exact hl u) sq₁.fac_left
  · exact hom_ext₁ (by ext v; exact hl₁ v) sq₁.fac_right

private theorem generators_saturate :
    weakSaturation.{0} generators = (monomorphisms Sets).functorCategory (Fin 2) := by
  let : IsWeaklySaturated.{0} ((monomorphisms Sets).functorCategory (Fin 2)) :=
    { isStableUnderCoproductsOfShape _ := inferInstance
      isStableUnderTransfiniteCompositionOfShape _ := inferInstance }
  apply le_antisymm (weakSaturation_le generator_le)
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  exact fun _ _ i hi _ _ p hp ↦ all_pointwise_monos_lift hp i hi

private local instance : ModelCategory Sets := setModel

private theorem trivialGenerators_saturate :
    weakSaturation.{0} generators = (trivialCofibrations Sets).functorCategory (Fin 2) := by
  change weakSaturation generators = (monomorphisms Sets ⊓ ⊤).functorCategory (Fin 2)
  rw [inf_top_eq]
  exact generators_saturate

@[instance_reducible]
private def diagramModel : ModelCategory Diagrams :=
  injectiveDiagramModelCategoryOfGenerators (Fin 2) Sets generators generators
    generators_saturate trivialGenerators_saturate

private abbrev falseDiagram : Diagrams := mk₁ (↾fun (_ : Unit) ↦ false)
private abbrev trueDiagram : Diagrams := mk₁ (↾fun (_ : Unit) ↦ true)
private abbrev twoAtTarget : Diagrams := mk₁ (↾(PEmpty.elim : PEmpty → Bool))

private def collapse : falseDiagram ⟶ bothDiagram :=
  homMk₁ (𝟙 _) (↾fun _ ↦ ()) rfl

private def inclusion : twoAtTarget ⟶ trueDiagram :=
  homMk₁ (↾PEmpty.elim) (𝟙 _) (by ext x; exact x.elim)

private theorem obstruction : CommSq
    (homMk₁ (↾PEmpty.elim) (𝟙 _) : twoAtTarget ⟶ falseDiagram)
    inclusion collapse (homMk₁ (𝟙 _) (↾fun _ ↦ ()) : trueDiagram ⟶ bothDiagram) :=
  ⟨hom_ext₁ (by ext x; exact x.elim) rfl⟩

private theorem obstruction_no_lift : ¬ obstruction.HasLift := by
  intro h
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app obstruction.fac_left 1) true
  have hn := ConcreteCategory.congr_hom (naturality' obstruction.lift 0 1) ()
  exact Bool.noConfusion (h₁.symm.trans hn)

example :
    letI := diagramModel
    Cofibration inclusion ∧ WeakEquivalence inclusion ∧ WeakEquivalence collapse ∧
      projectiveFibrations (Fin 2) Sets collapse ∧ ¬ Fibration collapse := by
  let := diagramModel
  obtain ⟨hc, hw, hfib⟩ :=
    injectiveDiagramModelCategoryOfGenerators_classes generators generators
      generators_saturate trivialGenerators_saturate
  have hmono : injectiveCofibrations (Fin 2) Sets inclusion := by
    intro j
    fin_cases j
    · exact (CategoryTheory.mono_iff_injective _).2 (fun t ↦ t.elim)
    · change Mono (𝟙 Bool)
      infer_instance
  have hcof : Cofibration inclusion := (cofibration_iff _).2 (hc.symm ▸ hmono)
  have hi : diagramWeakEquivalences (Fin 2) Sets inclusion := fun _ ↦ trivial
  have hwc : WeakEquivalence collapse :=
    (weakEquivalence_iff _).2 (hw.symm ▸ (show diagramWeakEquivalences _ _ collapse from
      fun _ ↦ trivial))
  refine ⟨hcof, (weakEquivalence_iff _).2 (hw.symm ▸ hi), hwc, ?_, ?_⟩
  · intro j
    fin_cases j
    · change Epi (𝟙 Unit)
      infer_instance
    · change Epi (↾fun (_ : Bool) ↦ ())
      exact (CategoryTheory.ofHom_epi_iff_surjective _).2 (fun t ↦ ⟨false, Subsingleton.elim _ t⟩)
  · intro hf
    have hf' : injectiveFibrations (Fin 2) Sets collapse := hfib ▸ hf.mem
    have : HasLiftingProperty inclusion collapse := hf' _ ⟨hmono, hi⟩
    exact obstruction_no_lift inferInstance

private abbrev κ : Cardinal.{0} := Cardinal.aleph 1

private local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private def setGenerators : MorphismProperty Sets := ofHoms (fun _ : Unit ↦ emptyToUnit)

private instance : IsSmall.{0} setGenerators := isSmall_ofHoms _

private theorem setGenerators_saturate : weakSaturation.{0} setGenerators = monomorphisms Sets := by
  have he : setGenerators.rlp = epimorphisms Sets := by
    rw [← monos_rlp_eq_epis]
    apply le_antisymm
    · intro X Y p hp
      have h := surjective_of_emptyToUnit_lift (hp _ ⟨()⟩)
      exact fun _ _ i hi ↦ type_lift_of_injective_of_surjective
        ((CategoryTheory.mono_iff_injective _).1 hi) h
    · apply antitone_rlp
      exact (ofHoms_le_iff _ _).2 fun _ ↦
        (CategoryTheory.mono_iff_injective _).2 (fun x ↦ x.elim)
  have ht : trivialFibrations Sets = epimorphisms Sets := by
    change epimorphisms Sets ⊓ ⊤ = epimorphisms Sets
    exact inf_top_eq (epimorphisms Sets)
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, he, ← ht]
  exact trivialFibrations_llp Sets

private theorem compactSetGenerators : setGenerators ≤ compactArrows (monomorphisms Sets) κ :=
  (ofHoms_le_iff _ _).2 fun _ ↦
    ⟨(CategoryTheory.mono_iff_injective _).2 (fun x ↦ x.elim),
      (hasCardinalLT_of_finite PEmpty κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable,
      (hasCardinalLT_of_finite Unit κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable⟩

private theorem inclusion_mono (j : Fin 2) : Mono (inclusion.app j) := by
  fin_cases j
  · exact (CategoryTheory.mono_iff_injective _).2 (fun x ↦ x.elim)
  · change Mono (𝟙 Bool)
    infer_instance

private def chosenTrees :=
  diagramGoodCellTrees Cardinal.aleph0_lt_aleph_one setGenerators setGenerators_saturate
    compactSetGenerators inclusion inclusion_mono

/-- The original diagram sends a point of a κ-small slice to `true`
through the slice's structure map and its actual target leg. -/
example : ∃ (M : CellTree.GoodPresentation.SmallSlice chosenTrees)
    (b : M.diagram.obj (0 : Fin 2)),
    M.fromSource ≫ M.toTarget = inclusion ∧
      M.toTarget.app (1 : Fin 2) (M.diagram.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) b) = true := by
  let T := chosenTrees
  let : IsCardinalFiltered (SmallLowerSet (T 0).Vertex κ) κ := isCardinalFiltered_smallLowerSet
  let : IsFiltered (SmallLowerSet (T 0).Vertex κ) := isFiltered_of_isCardinalFiltered _ κ
  let : IsConnected (SmallLowerSet (T 0).Vertex κ) := IsFiltered.isConnected _
  let : IsCardinalPresentable Unit κ :=
    (hasCardinalLT_of_finite Unit κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable
  let hc := isColimitOfPreserves (Under.forget (twoAtTarget.obj 0)) (T 0).smallStageIsColimit
  obtain ⟨B, b, hb⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc (𝟙 Unit)
  let empty (j : Fin 2) : SmallLowerSet (T j).Vertex κ :=
    smallLowerClosure (T j).good.predecessors
      (hasCardinalLT_of_finite (↥(∅ : Set (T j).Vertex)) κ Cardinal.aleph0_lt_aleph_one.le)
  let seeds (j : Fin 2) : SmallLowerSet (T j).Vertex κ :=
    Fin.cases B (fun i ↦ empty i.succ) j
  have hFin : HasCardinalLT (Arrow (Fin 2)) κ :=
    (hasCardinalLT_arrow_iff_of_isThin _ κ Cardinal.aleph0_lt_aleph_one.le).2
      (hasCardinalLT_of_finite _ κ Cardinal.aleph0_lt_aleph_one.le)
  obtain ⟨M, hM⟩ := CellTree.GoodPresentation.exists_smallSlice T
    Cardinal.aleph0_lt_aleph_one hFin seeds
  have hBM : B ≤ M.support 0 := hM 0
  let m := CellTree.inclusion (T 0).tree.diagram hBM
  let point : M.diagram.obj 0 := m.right (b ())
  have hm : m ≫ (T 0).smallStageCocone.ι.app (M.support 0) =
      (T 0).smallStageCocone.ι.app B := (T 0).smallStageCocone.w (homOfLE hBM)
  have hp : M.toTarget.app (0 : Fin 2) point = () := by
    have h := ConcreteCategory.congr_hom (congrArg Under.Hom.right hm) (b ())
    exact h.trans (ConcreteCategory.congr_hom hb ())
  let a : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  refine ⟨M, point, M.fromSource_toTarget, ?_⟩
  have hg := ConcreteCategory.congr_hom (M.toTarget.naturality a) point
  change M.toTarget.app (1 : Fin 2) (M.diagram.map a point) =
    trueDiagram.map a (M.toTarget.app (0 : Fin 2) point) at hg
  rw [hg, hp]
  rfl

private def collapseGenerators : MorphismProperty Sets :=
  ofHoms (fun _ : Unit ↦ (↾fun (_ : Bool) ↦ () : Bool ⟶ Unit))

private instance : IsSmall.{0} collapseGenerators := isSmall_ofHoms _

/-- The target component of the original walking-arrow collapse identifies
two points. The bounded pushout presentation still uses this exact collapse
and exhibits a nonmonomorphism in the bounded generating diagram map. -/
example : ∃ (B C : Diagrams) (g : B ⟶ C) (b : B ⟶ falseDiagram) (d : C ⟶ bothDiagram),
    IsCardinalPresentable B κ ∧ IsCardinalPresentable C κ ∧
      IsPushout g b d collapse ∧ ¬ Mono (g.app (1 : Fin 2)) := by
  let S := weakSaturation.{0} collapseGenerators
  have hFin : HasCardinalLT (Arrow (Fin 2)) κ :=
    (hasCardinalLT_arrow_iff_of_isThin _ κ Cardinal.aleph0_lt_aleph_one.le).2
      (hasCardinalLT_of_finite (Fin 2) κ Cardinal.aleph0_lt_aleph_one.le)
  have hUnit : IsCardinalPresentable (Unit : Sets) κ :=
    (hasCardinalLT_of_finite Unit κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable
  have hBool : IsCardinalPresentable (Bool : Sets) κ :=
    (hasCardinalLT_of_finite Bool κ Cardinal.aleph0_lt_aleph_one.le).isCardinalPresentable
  have hc (j : Fin 2) : (compactArrows S κ).pushouts (collapse.app j) := by
    apply (compactArrows S κ).le_pushouts
    fin_cases j
    · change compactArrows S κ (𝟙 (Unit : Sets))
      exact ⟨S.id_mem _, hUnit, hUnit⟩
    · exact ⟨le_weakSaturation collapseGenerators _ ⟨()⟩, hBool, hUnit⟩
  let : IsCardinalLocallyPresentable Diagrams κ :=
    isCardinalLocallyPresentable_functorCategory (Fin 2) κ
  obtain ⟨B, C, g, b, d, hB, hC, _, sq⟩ :=
    exists_boundedDiagram_pushout hFin
      (fun D hD j ↦ by
        let := hD
        exact isCardinalPresentable_eval (Fin 2) κ hFin j D)
      (isCardinalPresentable_of_eval (Fin 2) κ hFin) collapse hc
  refine ⟨B, C, g, b, d, hB, hC, sq, fun h ↦ ?_⟩
  have hm : Mono (collapse.app (1 : Fin 2)) :=
    (monomorphisms Sets).of_isPushout (sq.app (1 : Fin 2)).flip h
  have hi := (CategoryTheory.mono_iff_injective _).1 hm
  exact Bool.false_ne_true (hi (a₁ := false) (a₂ := true) rfl)

/-- Unrestricted diagram generation includes the actual walking-arrow collapse
for the saturation of the singleton family containing the Boolean collapse. -/
example : ∃ (K : MorphismProperty Diagrams) (_ : IsSmall.{0} K),
    weakSaturation.{0} K collapse := by
  obtain ⟨K, _, hK⟩ := exists_diagramWeakSaturationGenerators (Fin 2) collapseGenerators
  refine ⟨K, inferInstance, hK.symm ▸ ?_⟩
  intro j
  fin_cases j
  · exact (weakSaturation.{0} collapseGenerators).id_mem (Unit : Sets)
  · exact le_weakSaturation collapseGenerators _ ⟨()⟩

end

end HigherToposTheoryExamples
