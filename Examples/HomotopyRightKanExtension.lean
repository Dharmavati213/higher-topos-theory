module

import HigherToposTheory.Chapter1.HomotopyRightKanExtension
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Presentable.Type

/-!
Include the left arrow in the walking parallel pair. The extended diagram sends
both arrows to `Bool ⟶ Unit`. The supplied transformation flips the Boolean value
at the source. The comma projection lifts the edge to the left leg, and the right
leg remains a distinct object in the same fiber.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory
open WalkingParallelPair (zero one)
open WalkingParallelPairHom (left right)

namespace HigherToposTheoryExamples

noncomputable section

private local instance : ModelCategory (Type) := trivialModelStructure (Type)

private abbrev f : Fin 2 ⥤ WalkingParallelPair := ComposableArrows.mk₁ left
private abbrev collapse : Bool ⟶ Unit := ↾fun _ ↦ ()
private abbrev G : WalkingParallelPair ⥤ Type := parallelPair collapse collapse
private abbrev F : Fin 2 ⥤ Type := f ⋙ G

private def flip : G ⟶ G where
  app
    | zero => ↾Bool.not
    | one => 𝟙 _
  naturality := by
    rintro _ _ (⟨⟩ | ⟨⟩ | ⟨⟩) <;> rfl

private abbrev α : f ⋙ G ⟶ F := Functor.whiskerLeft f flip
private abbrev coneAt (d : WalkingParallelPair) := (Functor.RightExtension.mk G α).coneAt d

private abbrev start : StructuredArrow zero f :=
  StructuredArrow.mk (Y := 0) (by change zero ⟶ zero; exact 𝟙 zero)
private abbrev chosen : StructuredArrow zero f :=
  StructuredArrow.mk (Y := 1) (by change zero ⟶ one; exact left)
private abbrev other : StructuredArrow zero f :=
  StructuredArrow.mk (Y := 1) (by change zero ⟶ one; exact right)
private abbrev edge : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev transition : start ⟶ chosen := StructuredArrow.homMk edge (by rfl)
private abbrev atOne : StructuredArrow one f :=
  StructuredArrow.mk (Y := 1) (by change one ⟶ one; exact 𝟙 one)

private def isLimitAtZero : IsLimit (coneAt zero) where
  lift s := s.π.app start ≫ ↾Bool.not
  fac s x := by
    obtain ⟨j, g, rfl⟩ := StructuredArrow.mk_surjective x
    fin_cases j
    · change WalkingParallelPairHom zero zero at g
      cases g
      ext b
      exact Bool.not_not _
    · ext b
      exact Subsingleton.elim (α := Unit) _ _
  uniq s m hm := by
    ext b
    have h := ConcreteCategory.congr_hom (hm start) b
    change Bool.not (m b) = s.π.app start b at h
    change m b = Bool.not (s.π.app start b)
    rw [← h, Bool.not_not]

private def isLimitAtOne : IsLimit (coneAt one) where
  lift _ := ↾fun _ ↦ ()
  fac s x := by
    obtain ⟨j, g, rfl⟩ := StructuredArrow.mk_surjective x
    fin_cases j
    · change WalkingParallelPairHom one zero at g
      cases g
    · ext b
      exact Subsingleton.elim (α := Unit) _ _
  uniq _ _ _ := by ext b; exact Subsingleton.elim (α := Unit) _ _

private theorem homotopyLimitOfLimit {d : WalkingParallelPair} (h : IsLimit (coneAt d)) :
    IsHomotopyLimit (coneAt d) := by
  let R : InjectiveFibrantReplacement (StructuredArrow.proj d f ⋙ F) := {
    diagram := StructuredArrow.proj d f ⋙ F
    hom := 𝟙 _
    weakEquivalence x := by change IsIso (𝟙 (F.obj x.right)); infer_instance
    fibrant := by
      intro X Y i hi
      have : IsIso i := (NatTrans.isIso_iff_isIso_app i).2 hi.2
      infer_instance }
  refine ⟨R, (trivialModelStructure_weakEquivalence_iff _ _).2 ?_⟩
  have heq : R.comparison (coneAt d) = (h.conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply limit.hom_ext
    intro x
    simp [R, InjectiveFibrantReplacement.comparison, IsLimit.conePointUniqueUpToIso]
  rw [heq]
  infer_instance

private def generators : MorphismProperty (Type) := ofHoms fun b : Bool ↦
  (if b then Arrow.mk collapse else Arrow.mk (↾PEmpty.elim : PEmpty ⟶ Unit)).hom

private local instance : IsSmall.{0} generators := isSmall_ofHoms _

private theorem generators_rlp : generators.rlp = trivialFibrations (Type) := by
  change generators.rlp = ⊤ ⊓ isomorphisms (Type)
  rw [top_inf_eq]
  ext X Y p
  constructor
  · intro hp
    apply (isIso_iff_bijective p).2
    constructor
    · intro x y h
      have : HasLiftingProperty collapse p := hp _ (show generators collapse from ⟨true⟩)
      let sq : CommSq (↾fun b : Bool ↦ if b then y else x) collapse p (↾fun _ ↦ p x) :=
        ⟨by ext b; cases b <;> simp [h]⟩
      exact (ConcreteCategory.congr_hom sq.fac_left false).symm.trans
        (ConcreteCategory.congr_hom sq.fac_left true)
    · intro y
      have : HasLiftingProperty (↾PEmpty.elim : PEmpty ⟶ Unit) p := hp _ ⟨false⟩
      let sq : CommSq (↾PEmpty.elim) (↾PEmpty.elim) p (↾fun _ : Unit ↦ y) :=
        ⟨by ext x; exact x.elim⟩
      exact ⟨sq.lift (), ConcreteCategory.congr_hom sq.fac_right ()⟩
  · intro hp
    have : IsIso p := hp
    intro _ _ i _
    infer_instance

private def trivialGenerators : MorphismProperty (Type) :=
  ofHoms (fun _ : Empty ↦ 𝟙 (Unit : Type))

private local instance : IsSmall.{0} trivialGenerators := isSmall_ofHoms _

private theorem trivialGenerators_rlp : trivialGenerators.rlp = fibrations (Type) := by
  ext X Y p
  refine ⟨fun _ ↦ trivial, fun _ _ _ i ⟨b⟩ ↦ b.elim⟩

/-- The actual pointwise cones give the homotopy right Kan extension. The lift
over the nonidentity edge lands on the left leg of the two-object target fiber. -/
example : IsHomotopyRightKanExtension α ∧
    (structuredArrow_proj_isCofiberedInSets zero f).lift edge ⟨start, rfl⟩ =
      ⟨⟨chosen, rfl⟩, transition, rfl⟩ ∧
    chosen ≠ other ∧ ¬ IsIso ((StructuredArrow.proj zero f ⋙ F).map transition) ∧
    (coneAt zero).π.app start false = true ∧
    (StructuredArrow.map (T := f) left).obj atOne = chosen := by
  refine ⟨(isHomotopyRightKanExtension_iff generators_rlp trivialGenerators_rlp α).2 ?_,
    IsCofiberedInSets.lift_eq _ _ _ _, ?_, ?_, by rfl, by rfl⟩
  · intro d
    cases d
    · exact homotopyLimitOfLimit isLimitAtZero
    · exact homotopyLimitOfLimit isLimitAtOne
  · intro h
    have hlegs := congrArg (fun x : StructuredArrow zero f ↦ ⟨x.right, x.hom⟩ :
      StructuredArrow zero f → Σ j : Fin 2, zero ⟶ f.obj j) h
    have : left = right := eq_of_heq (Sigma.mk.inj_iff.1 hlegs).2
    cases this
  · change ¬ IsIso collapse
    intro h
    exact Bool.false_ne_true ((isIso_iff_bijective collapse).1 h |>.1 rfl)

end

end HigherToposTheoryExamples
