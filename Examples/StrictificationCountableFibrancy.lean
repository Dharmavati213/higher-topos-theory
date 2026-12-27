module

import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Countable colimits and injective fibrancy

An injectively fibrant simplicial diagram on a countable span can have all
binary labels available at its first finitely many leaves. In the colimit
every leaf has both labels, but a central vertex still has finite support.
This gives an explicit failed lifting square at the colimit.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.WalkingArrowProduct
open scoped Simplicial

namespace HigherToposTheory.Examples.StrictificationCountableFibrancy

noncomputable section

private abbrev C := WidePullbackShape ℕ
private abbrev J := Cᵒᵖ
private abbrev D := J ⥤ SSet.{0}
private abbrev center : J := op none
private abbrev leaf (k : ℕ) : J := op (some k)
private abbrev edge (k : ℕ) : center ⟶ leaf k := Quiver.Hom.op (V := C) (WidePullbackShape.Hom.term k)

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev labels (A : Type) (B : ℕ → Type) (f : ∀ k, A → B k) : D :=
  (WidePullbackShape.wideCospan (op (labelNerve A)) (fun k ↦ op (labelNerve (B k))) (fun k ↦ (labelMap (f k)).op)).leftOp

private def spanNatTrans {F G : D} (a : F.obj center ⟶ G.obj center)
    (b : ∀ k, F.obj (leaf k) ⟶ G.obj (leaf k))
    (h : ∀ k, F.map (edge k) ≫ b k = a ≫ G.map (edge k)) : F ⟶ G where
  app x := match x with
    | ⟨none⟩ => a
    | ⟨some k⟩ => b k
  naturality {x y} f := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    obtain ⟨g, rfl⟩ : ∃ g : y ⟶ x, g.op = f := ⟨f.unop, rfl⟩
    change WidePullbackShape.Hom y x at g
    cases g with
    | id x => change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _); simp
    | term k => exact h k

private theorem labelMap_mono {A B : Type} (f : A → B) (hf : Function.Injective f) :
    Mono (labelMap f) := by
  constructor
  intro Z a b h
  apply label_eq_on_vertices
  intro x
  exact hf (congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app h _) x) 0)

private theorem labelMap_weak {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) :
    WeakEquivalence (labelMap f) := by
  have hc (X : Type) [Nonempty X] : WeakEquivalence (labelMap (fun _ : X ↦ PUnit.unit)) := by
    have h : trivialFibrations SSet.{0} (labelMap (fun _ : X ↦ PUnit.unit)) := by
      rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
      exact labelMap_rlp_monomorphisms (fun y ↦ ⟨Classical.arbitrary X, Subsingleton.elim _ _⟩)
    exact (mem_trivialFibrations_iff _).1 h |>.2
  let := hc A
  let := hc B
  exact weakEquivalence_of_postcomp_of_fac (f := labelMap f)
    (g := labelMap (fun _ : B ↦ PUnit.unit)) (fg := labelMap (fun _ : A ↦ PUnit.unit)) rfl

private theorem extendLabels {U V : SSet.{0}} (m : U ⟶ V) [Mono m]
    {A : Type} [Nonempty A] (a : U ⟶ labelNerve A) : ∃ l : V ⟶ labelNerve A, m ≫ l = a := by
  let p := labelMap (fun _ : A ↦ PUnit.unit)
  let t : V ⟶ labelNerve PUnit := labelLift (fun _ ↦ PUnit.unit)
  let := labelMap_lifts_monos (q := fun _ : A ↦ PUnit.unit)
    (fun y ↦ ⟨Classical.arbitrary A, Subsingleton.elim _ _⟩) m
  let sq : CommSq a m p t := ⟨label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _)⟩
  exact ⟨sq.lift, sq.fac_left⟩

private theorem labelLift_vertex {X : SSet.{0}} {A : Type} (f : X _⦋0⦌ → A) (v : X _⦋0⦌) :
    (labelLift f).app _ v 0 = f v := by
  change f (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = f v
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, X.map_id]
  rfl

private abbrev Bit (n k : ℕ) := { b : Bool // b = true → k < n }
private def zeroBit (n k : ℕ) : Bit n k := ⟨false, fun h ↦ (Bool.false_ne_true h).elim⟩
private def allZero (n : ℕ) : ∀ k, Bit n k := zeroBit n
private instance (n k : ℕ) : Nonempty (Bit n k) := ⟨zeroBit n k⟩
private instance (n : ℕ) : Nonempty (∀ k, Bit n k) := ⟨allZero n⟩

private abbrev stage (n : ℕ) : D := labels (∀ k, Bit n k) (Bit n) (fun k x ↦ x k)
private def includeBit {m n : ℕ} (h : m ≤ n) (k : ℕ) (b : Bit m k) : Bit n k :=
  ⟨b.val, fun hb ↦ (b.property hb).trans_le h⟩

private def stageMap {m n : ℕ} (h : m ≤ n) : stage m ⟶ stage n :=
  spanNatTrans (labelMap (fun x k ↦ includeBit h k (x k))) (fun k ↦ labelMap (includeBit h k))
    (fun _ ↦ rfl)

private abbrev stages : ℕ ⥤ D where
  obj := stage
  map f := stageMap (leOfHom f)
  map_id n := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨_ | k⟩ <;> apply label_eq_on_vertices <;> intro x <;> rfl
  map_comp f g := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨_ | k⟩ <;> apply label_eq_on_vertices <;> intro x <;> rfl

private theorem stages_cofibrations {m n : ℕ} (f : m ⟶ n) :
    injectiveCofibrations J SSet.{0} (stages.map f) := by
  apply (injectiveCofibrations_iff _).2
  rintro ⟨_ | k⟩
  · change Cofibration (labelMap (fun x : ∀ k, Bit m k ↦ fun k ↦ includeBit (leOfHom f) k (x k)))
    exact (SSet.modelCategoryQuillen.cofibration_iff _).2 (labelMap_mono _ (fun x y h ↦
      funext (fun k ↦ Subtype.ext (congrArg (fun z : Bit n k ↦ z.val) (congrFun h k)))))
  · change Cofibration (labelMap (includeBit (leOfHom f) k))
    exact (SSet.modelCategoryQuillen.cofibration_iff _).2 (labelMap_mono _
      (fun x y h ↦ Subtype.ext (congrArg (fun z : Bit n k ↦ z.val) h)))

private theorem stages_weakEquivalences {m n : ℕ} (f : m ⟶ n) :
    diagramWeakEquivalences J SSet.{0} (stages.map f) := by
  apply (diagramWeakEquivalences_iff _).2
  rintro ⟨_ | k⟩
  · exact labelMap_weak (fun x : ∀ k, Bit m k ↦ fun k ↦ includeBit (leOfHom f) k (x k))
  · exact labelMap_weak (includeBit (leOfHom f) k)

private theorem stage_injectiveFibrations (n : ℕ) :
    injectiveFibrations J SSet.{0} (terminal.from (stage n)) := by
  intro U V g hg
  have hMono (j : J) : Mono (g.app j) := (SSet.modelCategoryQuillen.cofibration_iff _).1
    ((injectiveCofibrations_iff g).1 hg.1 j)
  constructor
  intro a b sq
  have hLeaf (k : ℕ) := extendLabels (A := Bit n k) (g.app (leaf k)) (a.app (leaf k))
  choose l hl using hLeaf
  let f (x : (V.obj center) _⦋0⦌) (k : ℕ) : Bit n k := (l k).app _ ((V.map (edge k)).app _ x) 0
  let L : V ⟶ stage n := spanNatTrans (labelLift f) l (fun k ↦ label_eq_on_vertices (fun x ↦ by
    change f x k = (labelLift f).app _ x 0 k
    rw [labelLift_vertex]))
  refine ⟨⟨L, ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply NatTrans.ext
  funext j
  rcases j with ⟨_ | k⟩
  · apply label_eq_on_vertices
    intro x
    apply funext
    intro k
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality (edge k)) (op ⦋0⦌)) x
    have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality (edge k)) (op ⦋0⦌)) x
    have h := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app (hl k) (op ⦋0⦌))
      ((U.map (edge k)).app _ x)) 0
    change (labelLift f).app _ ((g.app center).app _ x) 0 k = (a.app center).app _ x 0 k
    rw [labelLift_vertex]
    change (l k).app _ ((V.map (edge k)).app _ ((g.app center).app _ x)) 0 = _
    change (g.app (leaf k)).app _ ((U.map (edge k)).app _ x) = _ at hn
    exact (congrArg (fun v ↦ (l k).app _ v 0) hn.symm).trans (h.trans (congrFun ha 0))
  · exact hl k

private abbrev allLabels : D := labels (ℕ → Bool) (fun _ ↦ Bool) (fun k x ↦ x k)

private def stageToAllLabels (n : ℕ) : stage n ⟶ allLabels :=
  spanNatTrans (labelMap (fun x : ∀ k, Bit n k ↦ fun k ↦ (x k).val))
    (fun k ↦ labelMap (fun x : Bit n k ↦ x.val)) (fun _ ↦ rfl)

private def allLabelsCocone : Cocone stages where
  pt := allLabels
  ι :=
    { app := stageToAllLabels
      naturality := by
        intro m n f
        apply NatTrans.ext
        funext j
        rcases j with ⟨_ | k⟩ <;> apply label_eq_on_vertices <;> intro x <;> rfl }

private abbrev H := colimit stages
private def read : H ⟶ allLabels := colimit.desc stages allLabelsCocone

private theorem stage_read (n : ℕ) : colimit.ι stages n ≫ read = stageToAllLabels n :=
  colimit.ι_desc _ _

private abbrev testSource : D := labels PUnit (fun _ ↦ Bool) (fun _ _ ↦ false)
private abbrev testTarget : D := labels Bool (fun _ ↦ Bool) (fun _ ↦ id)

private def test : testSource ⟶ testTarget :=
  spanNatTrans (labelMap (fun _ ↦ false)) (fun _ ↦ 𝟙 _) (fun _ ↦ rfl)

private def chooseBit (k : ℕ) (b : Bool) : Bit (k + 1) k := ⟨b, fun _ ↦ Nat.lt_succ_self k⟩

private def zeroAt (n : ℕ) : labelNerve PUnit ⟶ (stage n).obj center :=
  labelMap (fun _ ↦ allZero n)

private def fullLeaf (k : ℕ) : labelNerve Bool ⟶ H.obj (leaf k) :=
  labelMap (chooseBit k) ≫ (colimit.ι stages (k + 1)).app (leaf k)

private theorem fullLeaf_read (k : ℕ) : fullLeaf k ≫ read.app (leaf k) = 𝟙 _ := by
  have h := NatTrans.congr_app (stage_read (k + 1)) (leaf k)
  change (colimit.ι stages (k + 1)).app (leaf k) ≫ read.app (leaf k) = _ at h
  rw [fullLeaf, Category.assoc, h]
  rfl

private def testTop : testSource ⟶ H :=
  spanNatTrans (zeroAt 0 ≫ (colimit.ι stages 0).app center) fullLeaf (fun k ↦ by
    let f : (0 : ℕ) ⟶ k + 1 := homOfLE (Nat.zero_le _)
    have hzero : zeroAt 0 ≫ (stages.map f).app center = zeroAt (k + 1) := rfl
    have hι := NatTrans.congr_app (colimit.w stages f) center
    change _ ≫ _ = _ at hι
    calc
      testSource.map (edge k) ≫ fullLeaf k =
          zeroAt (k + 1) ≫ (stage (k + 1)).map (edge k) ≫ (colimit.ι stages (k + 1)).app (leaf k) := rfl
      _ = zeroAt (k + 1) ≫ (colimit.ι stages (k + 1)).app center ≫ H.map (edge k) := by
        rw [(colimit.ι stages (k + 1)).naturality]
      _ = (zeroAt 0 ≫ (colimit.ι stages 0).app center) ≫ H.map (edge k) := by
        rw [← hzero, Category.assoc, ← Category.assoc ((stages.map f).app center), hι, Category.assoc])

private theorem test_cofibration : injectiveCofibrations J SSet.{0} test := by
  apply (injectiveCofibrations_iff _).2
  rintro ⟨_ | k⟩
  · exact (SSet.modelCategoryQuillen.cofibration_iff _).2
      (labelMap_mono (fun _ : PUnit ↦ false) (fun _ _ _ ↦ Subsingleton.elim _ _))
  · change Cofibration (𝟙 (labelNerve Bool))
    infer_instance

private theorem test_weak : diagramWeakEquivalences J SSet.{0} test := by
  apply (diagramWeakEquivalences_iff _).2
  rintro ⟨_ | k⟩
  · exact labelMap_weak (fun _ : PUnit ↦ false)
  · change WeakEquivalence (𝟙 (labelNerve Bool))
    infer_instance

private theorem colimit_not_injectivelyFibrant : ¬ injectiveFibrations J SSet.{0} (terminal.from H) := by
  intro h
  let := h test ⟨test_cofibration, test_weak⟩
  let sq : CommSq testTop test (terminal.from H) (terminal.from testTarget) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let l := sq.lift
  let v : (testTarget.obj center) _⦋0⦌ := fun _ ↦ true
  let x := (l.app center).app _ v
  let ev := (evaluation J SSet.{0}).obj center ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  have hc := isColimitOfPreserves ev (colimit.isColimit stages)
  obtain ⟨n, z, hz⟩ := Types.jointly_surjective_of_isColimit hc x
  change ((colimit.ι stages n).app center).app _ z = x at hz
  have hLeft (k : ℕ) : l.app (leaf k) = fullLeaf k := by
    have e := NatTrans.congr_app sq.fac_left (leaf k)
    change 𝟙 _ ≫ l.app (leaf k) = fullLeaf k at e
    rwa [Category.id_comp] at e
  have hTrue (k : ℕ) : (read.app center).app _ x 0 k = true := by
    have hl := ConcreteCategory.congr_hom (NatTrans.congr_app (l.naturality (edge k)) (op ⦋0⦌)) v
    change (l.app (leaf k)).app _ v = (H.map (edge k)).app _ x at hl
    have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (read.naturality (edge k)) (op ⦋0⦌)) x
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (fullLeaf_read k) (op ⦋0⦌)) v
    change (read.app (leaf k)).app _ ((fullLeaf k).app _ v) = v at hp
    rw [hLeft k] at hl
    change (read.app (leaf k)).app _ ((H.map (edge k)).app _ x) =
      (allLabels.map (edge k)).app _ ((read.app center).app _ x) at hr
    rw [← hl, hp] at hr
    exact (congrFun hr 0).symm
  exact (Nat.lt_irrefl n) ((z 0 n).property (by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (stage_read n) center)
      (op ⦋0⦌)) z
    change (read.app center).app _ (((colimit.ι stages n).app center).app _ z) = _ at h
    rw [hz] at h
    exact (congrFun (congrFun h 0) n).symm.trans (hTrue n)))


local instance : EnrichedOrdinaryCategory SSet.{0} D :=
  LocalModelStructure.diagramSimplicialEnrichment J

/-- Even a sequence of bifibrant objects connected by trivial cofibrations
can have a nonfibrant colimit in a simplicial model category. Here the
comparison to the terminal diagram fails the explicit countable-span
lifting square. -/
theorem countableColimit_of_bifibrants_loses_fibrancy :
    ∃ (M : ModelCategory D) (F : ℕ ⥤ D), letI := M
      IsSimplicialModelCategory.{0} D ∧
      (∀ n, IsCofibrant (F.obj n) ∧ IsFibrant (F.obj n)) ∧
      (∀ {m n} (f : m ⟶ n), trivialCofibrations D (F.map f)) ∧
      ¬ IsFibrant (colimit F) := by
  let : IsLocallyPresentable.{0} SSet.{0} := KanModelStructure.combinatorial.1
  let : IsSmall.{0} modelCategoryQuillen.I.{0} := KanModelStructure.combinatorial.2.1
  have hI : modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨M, _, _, _, _, hC, hW, hF, _⟩ := exists_injectiveDiagramModelCategory J SSet.{0}
    modelCategoryQuillen.I modelCategoryQuillen.J hI modelCategoryQuillen.fibrations_eq.symm
  let := M
  refine ⟨M, stages, ⟨LocalModelStructure.diagramSimplicialTensorCotensor J,
    LocalModelStructure.isModelCompatible_injective (C := C) M hC hW⟩, fun n ↦ ⟨?_, ?_⟩,
    fun f ↦ ?_, ?_⟩
  · exact LocalModelStructure.isCofibrant_of_injectiveCofibrations J hC _
  · rw [isFibrant_iff, fibration_iff, hF]
    exact stage_injectiveFibrations n
  · exact ⟨hC ▸ stages_cofibrations f, hW ▸ stages_weakEquivalences f⟩
  · rw [isFibrant_iff, fibration_iff, hF]
    exact colimit_not_injectivelyFibrant

end

end HigherToposTheory.Examples.StrictificationCountableFibrancy
