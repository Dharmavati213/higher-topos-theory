module

public import HigherToposTheory.Chapter1.GoodCellTreePresentation
import HigherToposTheory.Chapter1.LowerCellSubtrees
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Descent along the original component trees

The ordinary specialization of the proof of HTT Lemma A.3.3.3 uses small
lower stages of the good trees of the actual components of a natural
transformation. Under a structure map, a compact stage factors into a
small stage of the target tree, and existing comparison squares descend
together with that factorization.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory
namespace CellTree.GoodPresentation

variable {A : Type u} [Category.{v} A] [HasColimitsOfSize.{w,w} A]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] {S : MorphismProperty A}
  {X Y : A} {P : Under X} {Q : Under Y}

variable (T : GoodPresentation S κ Q)

/-- The cocone of small lower colimits ending at the chosen target under the root. -/
noncomputable abbrev smallStageCocone : Cocone (smallLowerSetDiagram T.tree.diagram κ) :=
  (smallLowerSetCocone T.tree.diagram κ).extend T.totalIso.hom

/-- The actual small lower stages recover the original arrow. -/
noncomputable def smallStageIsColimit : IsColimit T.smallStageCocone :=
  (isColimit_smallLowerSetCocone T.tree.diagram κ T.good.predecessors).ofIsoColimit
    (Cocone.ext T.totalIso)

/-- For a change of root by precomposition the same stage legs are colimiting.
The indexing category is connected, so both forgetful functors create these colimits. -/
private noncomputable def smallStageIsColimit_map (a : X ⟶ Y) :
    IsColimit ((Under.map a).mapCocone T.smallStageCocone) := by
  letI : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  letI : IsFiltered (SmallLowerSet T.Vertex κ) := isFiltered_of_isCardinalFiltered _ κ
  letI : IsConnected (SmallLowerSet T.Vertex κ) := IsFiltered.isConnected _
  apply isColimitOfReflects (Under.forget X)
  exact isColimitOfPreserves (Under.forget Y) T.smallStageIsColimit

/-- A map out of a compact object under the source factors through a small
lower stage of the target over the given change of root. -/
theorem exists_stageFactor [IsCardinalPresentable P κ] (a : X ⟶ Y)
    (h : P ⟶ (Under.map a).obj Q) (B : SmallLowerSet T.Vertex κ) :
    ∃ (D : SmallLowerSet T.Vertex κ) (_ : B ≤ D)
      (lift : P ⟶ (Under.map a).obj ((smallLowerSetDiagram T.tree.diagram κ).obj D)),
      lift ≫ (Under.map a).map (T.smallStageCocone.ι.app D) = h := by
  let : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  obtain ⟨D, d, lift, hlift⟩ :=
    IsCardinalPresentable.exists_hom_above_of_isColimit κ (T.smallStageIsColimit_map a) h B
  exact ⟨D, leOfHom d, lift, hlift⟩

/-- A factorization with a previously prescribed map on a compact object
descends as a square using the actual small-stage inclusion. -/
theorem exists_stageSquare {P' : Under X} [IsCardinalPresentable P κ]
    [IsCardinalPresentable P' κ] (a : X ⟶ Y) (B : SmallLowerSet T.Vertex κ)
    (i : P ⟶ P') (h : P' ⟶ (Under.map a).obj Q)
    (g : P ⟶ (Under.map a).obj ((smallLowerSetDiagram T.tree.diagram κ).obj B))
    (comm : g ≫ (Under.map a).map (T.smallStageCocone.ι.app B) = i ≫ h) :
    ∃ (D : SmallLowerSet T.Vertex κ) (b : B ≤ D)
      (lift : P' ⟶ (Under.map a).obj ((smallLowerSetDiagram T.tree.diagram κ).obj D)),
      i ≫ lift = g ≫ (Under.map a).map (inclusion T.tree.diagram b) ∧
      lift ≫ (Under.map a).map (T.smallStageCocone.ι.app D) = h := by
  let : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  obtain ⟨D, d, lift, hh, hlift⟩ :=
    IsCardinalPresentable.exists_of_square κ (T.smallStageIsColimit_map a) i h g comm.symm
  exact ⟨D, leOfHom d, lift, hh, hlift.symm⟩

/-- Fewer than κ equations between maps out of compact objects can be imposed
at a single later lower stage. Each pair may have a different source and a
different change of root. -/
theorem exists_stageEqualities {I : Type w} (hI : HasCardinalLT I κ)
    (B : SmallLowerSet T.Vertex κ)
    {X : I → A} (a : ∀ i, X i ⟶ Y) (P : ∀ i, Under (X i))
    (hP : ∀ i, IsCardinalPresentable (P i) κ)
    (g h : ∀ i, P i ⟶ (Under.map (a i)).obj ((smallLowerSetDiagram T.tree.diagram κ).obj B))
    (eq : ∀ i, g i ≫ (Under.map (a i)).map (T.smallStageCocone.ι.app B) =
      h i ≫ (Under.map (a i)).map (T.smallStageCocone.ι.app B)) :
    ∃ (D : SmallLowerSet T.Vertex κ) (d : B ≤ D), ∀ i,
      g i ≫ (Under.map (a i)).map (inclusion T.tree.diagram d) =
        h i ≫ (Under.map (a i)).map (inclusion T.tree.diagram d) := by
  let : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  have stages (i : I) : ∃ (D : SmallLowerSet T.Vertex κ) (d : B ⟶ D),
      g i ≫ ((smallLowerSetDiagram T.tree.diagram κ) ⋙ Under.map (a i)).map d =
        h i ≫ ((smallLowerSetDiagram T.tree.diagram κ) ⋙ Under.map (a i)).map d := by
    let := hP i
    exact IsCardinalPresentable.exists_eq_of_isColimit' κ (T.smallStageIsColimit_map (a i))
      (g i) (h i) (eq i)
  choose D d hd using stages
  obtain ⟨E, e, b, hb⟩ := IsCardinalFiltered.wideSpan d hI
  refine ⟨E, leOfHom b, fun i ↦ ?_⟩
  let L := (smallLowerSetDiagram T.tree.diagram κ) ⋙ Under.map (a i)
  change g i ≫ L.map b = h i ≫ L.map b
  rw [← hb i, L.map_comp, ← Category.assoc, ← Category.assoc, hd i]

/-- Adding a κ-small difference to a lower stage is an actual pushout of a compact
arrow. The old stage can have any size. -/
theorem inclusion_pushout_of_smallDifference [IsCardinalAccessibleCategory.{w} A κ]
    (G : MorphismProperty A) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hcompact : G ≤ compactArrows S κ) {B E : Set T.Vertex}
    (hB : IsLowerSet B) (hE : IsLowerSet E) (hBE : B ⊆ E)
    (hsmall : HasCardinalLT (↥(E \ B)) κ) :
    (compactArrows S κ).pushouts (inclusion T.tree.diagram hBE).right := by
  have hmem : weakSaturation.{w} G (inclusion T.tree.diagram hBE).right := by
    apply weakSaturation_le (G := compactArrows S κ) (fun _ _ g hg ↦ ?_)
      _ (T.tree.inclusion_mem_weakSaturation hB hE hBE)
    exact hG.symm ▸ hg.1
  obtain ⟨U, V, d, a, b, hU, hV, sq, hd⟩ :=
    exists_compact_pushout_of_under_presentable G κ
      (fun x ↦ (hcompact _ x.property).2.1) (fun x ↦ (hcompact _ x.property).2.2)
      hmem (T.good.presentable_inclusion hB hE hBE hsmall)
  exact (compactArrows S κ).pushouts_mk sq.flip ⟨hG ▸ hd, hU, hV⟩

end CellTree.GoodPresentation

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A]
  [HasColimitsOfSize.{w,w} A] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {S : MorphismProperty A} {F H : J ⥤ A}

/-- Present the actual components of the original natural transformation under
their literal sources, with the same cardinal and generating class throughout. -/
noncomputable def diagramGoodCellTrees [IsCardinalAccessibleCategory.{w} A κ] (hκ : Cardinal.aleph0 < κ)
    (G : MorphismProperty A) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hcompact : G ≤ compactArrows S κ) (f : F ⟶ H) (hf : ∀ j, S (f.app j))
    (j : J) : CellTree.GoodPresentation S κ (Under.mk (f.app j)) :=
  Classical.choice (CellTree.exists_goodCellTree_of_generators hκ G hG hcompact (hf j))

namespace CellTree.GoodPresentation

variable [LocallySmall.{w} A] {f : F ⟶ H}
  (T : ∀ j : J, GoodPresentation S κ (Under.mk (f.app j)))

/-- The actual target structure map of a natural transformation factors on a
chosen κ-small lower stage, retaining the equation over the literal source
structure map. This is the first stage of the diagram-slice construction. -/
theorem exists_diagramStageMap {x y : J} (a : x ⟶ y)
    (B : SmallLowerSet (T x).Vertex κ) (D : SmallLowerSet (T y).Vertex κ) :
    ∃ (E : SmallLowerSet (T y).Vertex κ) (_ : D ≤ E)
      (h : ((smallLowerSetDiagram (T x).tree.diagram κ).obj B).right ⟶
        ((smallLowerSetDiagram (T y).tree.diagram κ).obj E).right),
      ((smallLowerSetDiagram (T x).tree.diagram κ).obj B).hom ≫ h =
        F.map a ≫ ((smallLowerSetDiagram (T y).tree.diagram κ).obj E).hom ∧
      h ≫ ((T y).smallStageCocone.ι.app E).right =
        ((T x).smallStageCocone.ι.app B).right ≫ H.map a := by
  let P := (smallLowerSetDiagram (T x).tree.diagram κ).obj B
  let : IsCardinalPresentable P κ := (T x).good.isCardinalPresentable_restrict B.property
  let h : P ⟶ (Under.map (F.map a)).obj (Under.mk (f.app y)) :=
    Under.homMk (((T x).smallStageCocone.ι.app B).right ≫ H.map a) (by
      rw [← Category.assoc, Under.w]
      exact (f.naturality a).symm)
  obtain ⟨E, hDE, g, hg⟩ := (T y).exists_stageFactor (F.map a) h D
  exact ⟨E, hDE, g.right, Under.w g, congrArg Under.Hom.right hg⟩

/-- Factor all structure maps out of the chosen stages at once. Smallness of
the indexing category gives a common larger support at each target. -/
theorem exists_diagramStageMaps (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (T j).Vertex κ) :
    ∃ (E : ∀ j, SmallLowerSet (T j).Vertex κ) (_ : ∀ j, B j ≤ E j)
      (h : ∀ {x y : J}, (x ⟶ y) →
        (((smallLowerSetDiagram (T x).tree.diagram κ).obj (B x)).right ⟶
        ((smallLowerSetDiagram (T y).tree.diagram κ).obj (E y)).right)),
      ∀ {x y : J} (a : x ⟶ y),
        ((smallLowerSetDiagram (T x).tree.diagram κ).obj (B x)).hom ≫ h a =
          F.map a ≫ ((smallLowerSetDiagram (T y).tree.diagram κ).obj (E y)).hom ∧
        h a ≫ ((T y).smallStageCocone.ι.app (E y)).right =
          ((T x).smallStageCocone.ι.app (B x)).right ≫ H.map a := by
  classical
  let incoming (y : J) := Σ x : J, x ⟶ y
  have size (y : J) : HasCardinalLT (incoming y) κ := hJ.of_injective
    (fun a ↦ Arrow.mk a.2) (by
      rintro ⟨x, a⟩ ⟨x', b⟩ h
      have hx : x = x' := congrArg Comma.left h
      subst x'
      exact congrArg (Sigma.mk x) ((Arrow.mk_inj _ _).1 h))
  choose D hBD g hg using fun (y : J) (a : incoming y) ↦
    exists_diagramStageMap T a.2 (B a.1) (B y)
  let inst (y : J) : IsCardinalFiltered (SmallLowerSet (T y).Vertex κ) κ :=
    isCardinalFiltered_smallLowerSet
  let E (y : J) := IsCardinalFiltered.max (D y) (size y)
  let hDE (y : J) (a : incoming y) : D y a ≤ E y :=
    leOfHom (IsCardinalFiltered.toMax (D y) (size y) a)
  refine ⟨E, fun y ↦ (hBD y ⟨y, 𝟙 y⟩).trans (hDE y ⟨y, 𝟙 y⟩),
    fun {x y} a ↦ g y ⟨x, a⟩ ≫ (inclusion (T y).tree.diagram (hDE y ⟨x, a⟩)).right,
    fun {x y} a ↦ ?_⟩
  let m := inclusion (T y).tree.diagram (hDE y ⟨x, a⟩)
  have hw : m ≫ (T y).smallStageCocone.ι.app (E y) =
      (T y).smallStageCocone.ι.app (D y ⟨x, a⟩) := (T y).smallStageCocone.w (homOfLE (hDE y ⟨x, a⟩))
  constructor
  · exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m.right) (hg y ⟨x, a⟩).1).trans
        ((Category.assoc _ _ _).trans (congrArg (F.map a ≫ ·) (Under.w m)))))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (g y ⟨x, a⟩ ≫ ·) (congrArg Under.Hom.right hw)).trans (hg y ⟨x, a⟩).2)

private abbrev StageFamily := ∀ j, SmallLowerSet (T j).Vertex κ

private noncomputable abbrev stage (j : J) (B : SmallLowerSet (T j).Vertex κ) :=
  (smallLowerSetDiagram (T j).tree.diagram κ).obj B

private noncomputable abbrev transition (j : J) {B E : SmallLowerSet (T j).Vertex κ}
    (h : B ≤ E) := inclusion (T j).tree.diagram h

private noncomputable abbrev stageLeg (j : J) (B : SmallLowerSet (T j).Vertex κ) :=
  (T j).smallStageCocone.ι.app B

omit [LocallySmall.{w} A] in
@[reassoc (attr := simp)]
private theorem transition_stageLeg (j : J) {B E : SmallLowerSet (T j).Vertex κ} (h : B ≤ E) :
    (transition T j h).right ≫ (stageLeg T j E).right = (stageLeg T j B).right :=
  congrArg Under.Hom.right ((T j).smallStageCocone.w (homOfLE h))

omit [LocallySmall.{w} A] in
@[reassoc (attr := simp)]
private theorem transition_root (j : J) {B E : SmallLowerSet (T j).Vertex κ} (h : B ≤ E) :
    (stage T j B).hom ≫ (transition T j h).right = (stage T j E).hom :=
  Under.w _

private structure StageStep (B : StageFamily T) where
  next : StageFamily T
  le_next : ∀ j, B j ≤ next j
  map {x y : J} (a : x ⟶ y) : (stage T x (B x)).right ⟶ (stage T y (next y)).right
  root {x y : J} (a : x ⟶ y) :
    (stage T x (B x)).hom ≫ map a = F.map a ≫ (stage T y (next y)).hom
  leg {x y : J} (a : x ⟶ y) :
    map a ≫ (stageLeg T y (next y)).right = (stageLeg T x (B x)).right ≫ H.map a

attribute [reassoc] StageStep.root StageStep.leg
attribute [local simp] StageStep.root StageStep.root_assoc StageStep.leg StageStep.leg_assoc

private noncomputable def firstStageStep (hJ : HasCardinalLT (Arrow J) κ) (B : StageFamily T) :
    StageStep T B := Classical.choice <| by
  obtain ⟨E, hBE, g, eq⟩ := exists_diagramStageMaps T hJ B
  exact ⟨⟨E, hBE, g, fun a ↦ (eq a).1, fun a ↦ (eq a).2⟩⟩

private structure StageExtension {B : StageFamily T} (m : StageStep T B) where
  step : StageStep T m.next
  unit (j : J) :
    m.map (𝟙 j) ≫ (transition T j (step.le_next j)).right =
      (transition T j ((m.le_next j).trans (step.le_next j))).right
  naturality {x y : J} (a : x ⟶ y) :
    (transition T x (m.le_next x)).right ≫ step.map a =
      m.map a ≫ (transition T y (step.le_next y)).right
  comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z) :
    m.map a ≫ step.map b = m.map (a ≫ b) ≫ (transition T z (step.le_next z)).right

/-- The domains of the comparisons at a target consist of the identity,
the incoming arrows and the composable pairs ending there. -/
private inductive StageRelation (z : J)
  | unit
  | naturality (x : J) (a : x ⟶ z)
  | comp (x y : J) (a : x ⟶ y) (b : y ⟶ z)

private def StageRelation.source {z : J} : StageRelation z → J
  | .unit => z
  | .naturality x _ => x
  | .comp x _ _ _ => x

private def StageRelation.arrow {z : J} (r : StageRelation z) : r.source ⟶ z :=
  match r with
  | .unit => 𝟙 z
  | .naturality _ a => a
  | .comp _ _ a b => a ≫ b

private theorem StageRelation.small (hJ : HasCardinalLT (Arrow J) κ) (z : J) :
    HasCardinalLT (StageRelation z) κ := by
  let e : StageRelation z → Option (Arrow J ⊕ (Arrow J × Arrow J)) := fun
    | .unit => none
    | .naturality _ a => some (.inl (Arrow.mk a))
    | .comp _ _ a b => some (.inr (Arrow.mk a, Arrow.mk b))
  have he : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp [e] at h ⊢
    · rename_i x a x' b
      have hx : x = x' := congrArg Comma.left h
      subst x'
      exact ⟨rfl, heq_of_eq ((Arrow.mk_inj _ _).1 h)⟩
    · rename_i x y a b x' y' a' b'
      have hx : x = x' := congrArg Comma.left h.1
      have hy : y = y' := congrArg Comma.right h.1
      subst x'
      subst y'
      exact ⟨rfl, rfl, heq_of_eq ((Arrow.mk_inj _ _).1 h.1), heq_of_eq ((Arrow.mk_inj _ _).1 h.2)⟩
  let hκ := (Fact.out : κ.IsRegular).aleph0_le
  exact ((hasCardinalLT_option_iff _ κ hκ).2
    ((hasCardinalLT_sum_iff _ _ κ hκ).2 ⟨hJ, hasCardinalLT_prod hκ hJ hJ⟩)).of_injective e he

set_option backward.isDefEq.respectTransparency false in
private noncomputable def extendStageStep (hJ : HasCardinalLT (Arrow J) κ)
    {B : StageFamily T} (m : StageStep T B) : StageExtension T m := Classical.choice <| by
  let n := firstStageStep T hJ m.next
  let left (z : J) (r : StageRelation z) :
      (stage T r.source (B r.source)).right ⟶ (stage T z (n.next z)).right :=
    match r with
    | .unit => m.map (𝟙 z) ≫ (transition T z (n.le_next z)).right
    | .naturality x a => (transition T x (m.le_next x)).right ≫ n.map a
    | .comp _ _ a b => m.map a ≫ n.map b
  let right (z : J) (r : StageRelation z) :
      (stage T r.source (B r.source)).right ⟶ (stage T z (n.next z)).right :=
    match r with
    | .unit => (transition T z ((m.le_next z).trans (n.le_next z))).right
    | .naturality _ a => m.map a ≫ (transition T z (n.le_next z)).right
    | .comp _ _ a b => m.map (a ≫ b) ≫ (transition T z (n.le_next z)).right
  have hLeft (z : J) (r : StageRelation z) :
      (stage T r.source (B r.source)).hom ≫ left z r =
        F.map r.arrow ≫ (stage T z (n.next z)).hom := by
    cases r with
    | unit => simp [left, StageRelation.source, StageRelation.arrow]; rfl
    | naturality x a =>
      change (stage T x (B x)).hom ≫ ((transition T x (m.le_next x)).right ≫ n.map a) = _
      rw [← Category.assoc, transition_root]
      exact n.root a
    | comp x y a b => simp [left, StageRelation.source, StageRelation.arrow, F.map_comp]
  have hRight (z : J) (r : StageRelation z) :
      (stage T r.source (B r.source)).hom ≫ right z r =
        F.map r.arrow ≫ (stage T z (n.next z)).hom := by
    cases r <;> simp [right, StageRelation.source, StageRelation.arrow] <;> rfl
  let l (z : J) (r : StageRelation z) :
      stage T r.source (B r.source) ⟶ (Under.map (F.map r.arrow)).obj (stage T z (n.next z)) :=
    Under.homMk (left z r) (hLeft z r)
  let r (z : J) (q : StageRelation z) :
      stage T q.source (B q.source) ⟶ (Under.map (F.map q.arrow)).obj (stage T z (n.next z)) :=
    Under.homMk (right z q) (hRight z q)
  have hWhole (z : J) (q : StageRelation z) :
      l z q ≫ (Under.map (F.map q.arrow)).map (stageLeg T z (n.next z)) =
        r z q ≫ (Under.map (F.map q.arrow)).map (stageLeg T z (n.next z)) := by
    apply Under.UnderMorphism.ext
    change left z q ≫ (stageLeg T z (n.next z)).right =
      right z q ≫ (stageLeg T z (n.next z)).right
    cases q with
    | unit => simp [left, right, StageRelation.source]
    | naturality x a =>
      dsimp only [left, right]
      rw [Category.assoc, n.leg]
      calc
        _ = ((transition T x (m.le_next x)).right ≫ (stageLeg T x (m.next x)).right) ≫ H.map a :=
          (Category.assoc _ _ _).symm
        _ = (stageLeg T x (B x)).right ≫ H.map a :=
          congrArg (· ≫ H.map a) (transition_stageLeg T x (m.le_next x))
        _ = m.map a ≫ (stageLeg T z (m.next z)).right := (m.leg a).symm
        _ = m.map a ≫ ((transition T z (n.le_next z)).right ≫ (stageLeg T z (n.next z)).right) :=
          congrArg (m.map a ≫ ·) (transition_stageLeg T z (n.le_next z)).symm
        _ = _ := (Category.assoc _ _ _).symm
    | comp x y a b => simp [left, right, Category.assoc, H.map_comp]
  choose E hNE hEq using fun z ↦
    (T z).exists_stageEqualities (StageRelation.small hJ z) (n.next z)
      (fun q ↦ F.map q.arrow) (fun q ↦ stage T q.source (B q.source))
      (fun q ↦ (T q.source).good.isCardinalPresentable_restrict (B q.source).property)
      (l z) (r z) (hWhole z)
  let extra (z : J) := (transition T z (hNE z)).right
  let step : StageStep T m.next :=
    ⟨E, fun z ↦ (n.le_next z).trans (hNE z), fun {x y} a ↦ n.map a ≫ extra y,
      fun a ↦ by simp [extra]; rfl, fun a ↦ by simp [extra, Category.assoc]⟩
  have eq (z : J) (q : StageRelation z) : left z q ≫ extra z = right z q ≫ extra z :=
    congrArg Under.Hom.right (hEq z q)
  have hTrans (z : J) {U V W : SmallLowerSet (T z).Vertex κ} (h : U ≤ V) (k : V ≤ W) :
      (transition T z h).right ≫ (transition T z k).right = (transition T z (h.trans k)).right :=
    congrArg Under.Hom.right (inclusion_comp (T z).tree.diagram h k)
  refine ⟨⟨step, fun z ↦ ?_, fun {x y} a ↦ ?_, fun {x y z} a b ↦ ?_⟩⟩
  · simpa only [step, left, right, Category.assoc, extra, hTrans] using eq z .unit
  · simpa only [step, left, right, Category.assoc, extra, hTrans] using eq y (.naturality x a)
  · simpa only [step, left, right, Category.assoc, extra, hTrans] using eq z (.comp x y a b)

/-- A κ-small slice consists of actual lower stages and a diagram structure
compatible with the source and target of the original natural transformation. -/
structure SmallSlice where
  support (j : J) : SmallLowerSet (T j).Vertex κ
  map {x y : J} (a : x ⟶ y) :
    ((smallLowerSetDiagram (T x).tree.diagram κ).obj (support x)).right ⟶
    ((smallLowerSetDiagram (T y).tree.diagram κ).obj (support y)).right
  map_id (j : J) : map (𝟙 j) = 𝟙 _
  map_comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z) : map (a ≫ b) = map a ≫ map b
  root {x y : J} (a : x ⟶ y) :
    ((smallLowerSetDiagram (T x).tree.diagram κ).obj (support x)).hom ≫ map a =
      F.map a ≫ ((smallLowerSetDiagram (T y).tree.diagram κ).obj (support y)).hom
  leg {x y : J} (a : x ⟶ y) :
    map a ≫ ((T y).smallStageCocone.ι.app (support y)).right =
      ((T x).smallStageCocone.ι.app (support x)).right ≫ H.map a

variable {T} in
/-- The intermediate diagram on the actual lower-stage colimits. -/
@[expose] noncomputable def SmallSlice.diagram (M : SmallSlice T) : J ⥤ A where
  obj j := ((smallLowerSetDiagram (T j).tree.diagram κ).obj (M.support j)).right
  map := M.map
  map_id := M.map_id
  map_comp := M.map_comp

variable {T} in
/-- The original source factors through the slice by the actual root maps. -/
@[expose] noncomputable def SmallSlice.fromSource (M : SmallSlice T) : F ⟶ M.diagram where
  app j := ((smallLowerSetDiagram (T j).tree.diagram κ).obj (M.support j)).hom
  naturality _ _ a := (M.root a).symm

variable {T} in
/-- The map to the original target uses the canonical legs of the component trees. -/
@[expose] noncomputable def SmallSlice.toTarget (M : SmallSlice T) : M.diagram ⟶ H where
  app j := ((T j).smallStageCocone.ι.app (M.support j)).right
  naturality _ _ a := M.leg a

omit [LocallySmall.{w} A] in
variable {T} in
@[simp]
theorem SmallSlice.fromSource_toTarget (M : SmallSlice T) :
    M.fromSource ≫ M.toTarget = f := by
  ext j
  exact Under.w ((T j).smallStageCocone.ι.app (M.support j))

private noncomputable def sliceStages (hJ : HasCardinalLT (Arrow J) κ) (B : StageFamily T) :
    ℕ → (D : StageFamily T) × StageStep T D
  | 0 => ⟨B, firstStageStep T hJ B⟩
  | n + 1 =>
    let z := sliceStages hJ B n
    ⟨z.2.next, (extendStageStep T hJ z.2).step⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary specialization of HTT Lemma A.3.3.15. The chosen small
supports extend simultaneously to an actual small intermediate diagram. -/
theorem exists_smallSlice (hκ : Cardinal.aleph0 < κ) (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (T j).Vertex κ) :
    ∃ M : SmallSlice T, ∀ j, B j ≤ M.support j := by
  let seq := sliceStages T hJ B
  let stages (j : J) (n : ℕ) : Set (T j).Vertex := (seq n).1 j
  have monotone (j : J) : Monotone (stages j) :=
    monotone_nat_of_le_succ (fun n ↦ (seq n).2.le_next j)
  let E (j : J) : SmallLowerSet (T j).Vertex κ :=
    ⟨⟨⋃ n, stages j n, isLowerSet_iUnion (fun n ↦ ((seq n).1 j).val.lower')⟩,
      hasCardinalLT_iUnion _ (by simpa [HasCardinalLT, Cardinal.mk_nat] using hκ)
        (fun n ↦ ((seq n).1 j).property)⟩
  let D (j : J) := stageDiagram (T j).tree.diagram (stages j) (monotone j) ⋙ Under.forget (F.obj j)
  let c (j : J) : Cocone (D j) :=
    (Under.forget (F.obj j)).mapCocone
      (stageCocone (T j).tree.diagram (stages j) (monotone j) (Set.subset_iUnion (stages j)))
  let : IsConnected ℕ := IsFiltered.isConnected _
  let hc (j : J) : IsColimit (c j) := isColimitOfPreserves (Under.forget (F.obj j))
    (isColimit_stageUnionCocone (T j).tree.diagram (stages j) (monotone j))
  let inc (j : J) (n : ℕ) := (c j).ι.app n
  have hInc (j : J) (n : ℕ) :
      (transition T j ((seq n).2.le_next j)).right ≫ inc j (n + 1) = inc j n :=
    (c j).w (homOfLE (Nat.le_succ n))
  have hCompInc (j : J) (n : ℕ) :
      (transition T j (((seq n).2.le_next j).trans ((seq (n+1)).2.le_next j))).right ≫
        inc j (n + 2) = inc j n :=
    (c j).w (homOfLE (Nat.le_add_right n 2))
  have hLeg (j : J) (n : ℕ) : inc j n ≫ (stageLeg T j (E j)).right =
      (stageLeg T j ((seq n).1 j)).right :=
    transition_stageLeg T j (B := (seq n).1 j) (E := E j) (Set.subset_iUnion (stages j) n)
  let mapCocone {x y : J} (a : x ⟶ y) : Cocone (D x) :=
    ⟨(c y).pt, NatTrans.ofSequence (fun n ↦ (seq n).2.map a ≫ inc y (n + 1)) (by
      intro n
      change (transition T x ((seq n).2.le_next x)).right ≫
        ((seq (n + 1)).2.map a ≫ inc y (n + 2)) = ((seq n).2.map a ≫ inc y (n + 1)) ≫ 𝟙 _
      rw [← Category.assoc]
      erw [(extendStageStep T hJ (seq n).2).naturality a,
        Category.assoc, hInc y (n + 1), Category.comp_id])⟩
  let map {x y : J} (a : x ⟶ y) := (hc x).desc (mapCocone a)
  have fac {x y : J} (a : x ⟶ y) (n : ℕ) :
      inc x n ≫ map a = (seq n).2.map a ≫ inc y (n + 1) :=
    (hc x).fac (mapCocone a) n
  refine ⟨⟨E, map, ?_, ?_, ?_, ?_⟩, fun j ↦ Set.subset_iUnion (stages j) 0⟩
  · intro j
    apply (hc j).hom_ext
    intro n
    change inc j n ≫ map (𝟙 j) = inc j n ≫ 𝟙 _
    rw [fac, Category.comp_id, ← hInc j (n + 1), ← Category.assoc,
      (extendStageStep T hJ (seq n).2).unit, hCompInc]
  · intro x y z a b
    apply (hc x).hom_ext
    intro n
    change inc x n ≫ map (a ≫ b) = inc x n ≫ (map a ≫ map b)
    rw [fac, ← Category.assoc, fac, Category.assoc, fac, ← Category.assoc]
    erw [(extendStageStep T hJ (seq n).2).comp a b, Category.assoc, hInc z (n + 1)]
  · intro x y a
    have hRoot (j : J) (n : ℕ) : (stage T j ((seq n).1 j)).hom ≫ inc j n =
        (stage T j (E j)).hom := Under.w (inclusion (T j).tree.diagram (Set.subset_iUnion (stages j) n))
    change (stage T x (E x)).hom ≫ map a = F.map a ≫ (stage T y (E y)).hom
    rw [← hRoot x 0, Category.assoc, fac, ← Category.assoc, (seq 0).2.root,
      Category.assoc]
    exact congrArg (F.map a ≫ ·) (hRoot y 1)
  · intro x y a
    apply (hc x).hom_ext
    intro n
    change inc x n ≫ (map a ≫ (stageLeg T y (E y)).right) =
      inc x n ≫ ((stageLeg T x (E x)).right ≫ H.map a)
    rw [← Category.assoc, fac, Category.assoc, hLeg, ← Category.assoc, hLeg]
    exact (seq n).2.leg a

/-- The specified κ-small seeds need not themselves be lower sets. -/
theorem exists_smallSlice_containing (hκ : Cardinal.aleph0 < κ) (hJ : HasCardinalLT (Arrow J) κ)
    {B : ∀ j, Set (T j).Vertex} (hB : ∀ j, HasCardinalLT (B j) κ) :
    ∃ M : SmallSlice T, ∀ j, B j ⊆ (M.support j).val := by
  let D (j : J) := smallLowerClosure (T j).good.predecessors (hB j)
  obtain ⟨M, hM⟩ := exists_smallSlice T hκ hJ D
  exact ⟨M, fun j ↦ (smallLowerClosure_le_iff _ (hB j) _).1 (hM j)⟩

omit [LocallySmall.{w} A] in
variable {T} in
/-- The original source-to-slice map has compact pushout presentations at
each component, even when the source diagram is large. -/
theorem SmallSlice.fromSource_app_pushouts [IsCardinalAccessibleCategory.{w} A κ]
    (M : SmallSlice T) (G : MorphismProperty A) [IsSmall.{w} G]
    (hG : weakSaturation.{w} G = S) (hcompact : G ≤ compactArrows S κ) (j : J) :
    (compactArrows S κ).pushouts (M.fromSource.app j) := by
  let V := (T j).tree
  let B := (M.support j).val
  have hSize : HasCardinalLT (↥((B : Set (T j).Vertex) \ ∅)) κ :=
    (M.support j).property.of_injective (Set.inclusion Set.sdiff_subset) (Set.inclusion_injective _)
  have hp := (T j).inclusion_pushout_of_smallDifference G hG hcompact
    (B := ∅) (E := B) (by simp [IsLowerSet]) B.lower' (Set.empty_subset _) hSize
  let : IsIso V.emptyColimitIso.inv.right :=
    (Under.forget _).map_isIso V.emptyColimitIso.inv
  change (compactArrows S κ).pushouts ((colimit (restrict V.diagram (B : Set _))).hom)
  rw [← V.emptyColimitIso_inv_inclusion_right]
  exact ((compactArrows S κ).pushouts.cancel_left_of_respectsIso _ _).2 hp

end CellTree.GoodPresentation
end HigherToposTheory
