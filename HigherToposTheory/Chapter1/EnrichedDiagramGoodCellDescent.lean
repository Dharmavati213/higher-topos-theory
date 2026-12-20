module

public import HigherToposTheory.Chapter1.DiagramGoodCellDescent
public import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
public import HigherToposTheory.Chapter1.LowerCellSubtrees

import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Good-cell stages of enriched diagrams

The component good-cell presentations of HTT A.3.3.3 are taken under the
original values of the source diagram. Factoring an action on a lower stage
uses presentability in the under-category after tensoring its root.
-/

public section

open CategoryTheory Category Limits MorphismProperty MonoidalCategory HigherToposTheory.CellTree

universe w u v a h

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  {κ : Cardinal.{w}} [Fact κ.IsRegular]

set_option backward.isDefEq.respectTransparency false in
/-- The two maps expressing the unit law of the action agree after
transposition along the tensor by the monoidal unit. -/
theorem diagramAction_unit (F : EnrichedFunctorCategory V C A) (x : C) :
    (T.tensorParameter (F.toEnrichedFunctor.obj x)).map (eId V x) ≫ T.diagramAction F x x =
      (T.homEquiv (F.toEnrichedFunctor.obj x) (𝟙_ V) (F.toEnrichedFunctor.obj x)).symm
        (eId V (F.toEnrichedFunctor.obj x)) := by
  apply (T.homEquiv _ _ _).injective
  erw [Equiv.apply_symm_apply, T.homEquiv_apply, eHomWhiskerLeft_comp,
    T.unit_tensorParameter_map_assoc, ← T.homEquiv_apply, EnrichedTensors.diagramAction,
    Equiv.apply_symm_apply]
  exact F.toEnrichedFunctor.map_id x

set_option backward.isDefEq.respectTransparency false in
/-- The two ways to act on a double tensor are the two sides of the enriched
composition law. The source supports the full pair of hom parameters. -/
theorem diagramAction_composition (F : EnrichedFunctorCategory V C A) (x y z : C) :
    T.coefficientMap (T.diagramAction F x y) (y ⟶[V] z) ≫ T.diagramAction F y z =
      (T.homEquiv (T.tensor (F.toEnrichedFunctor.obj x) (x ⟶[V] y)) (y ⟶[V] z)
        (F.toEnrichedFunctor.obj z)).symm
        ((T.equiv (F.toEnrichedFunctor.obj x)).symm
          (eComp V x y z ≫ F.toEnrichedFunctor.map x z)) := by
  apply (T.homEquiv _ _ _).injective
  apply (T.equiv (F.toEnrichedFunctor.obj x)).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
    ← eHom_whisker_exchange, ← assoc, ← T.homEquiv_apply, T.equiv_precomp]
  simpa only [EnrichedTensors.diagramAction, Equiv.apply_symm_apply] using
    (F.toEnrichedFunctor.map_comp x y z).symm

private theorem tensorUnder_presentable (K : V)
    [(S.cotensorCoefficient T K).IsCardinalAccessible κ] {X : A}
    (P : Under X) [IsCardinalPresentable P κ] :
    IsCardinalPresentable ((Under.post (T.tensorCoefficient K)).obj P) κ := by
  let adj := S.tensorCotensorAdjunction T K
  let adjUnder := Under.postAdjunctionLeft (X := X) adj
  let : (Under.post (S.cotensorCoefficient T K) ⋙ Under.map (adj.unit.app X)).IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ by
      let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
      let : IsConnected J := IsFiltered.isConnected J
      refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
      apply isColimitOfReflects (Under.forget X)
      let := (S.cotensorCoefficient T K).preservesColimitsOfShape_of_isCardinalAccessible κ J
      exact isColimitOfPreserves (S.cotensorCoefficient T K)
        (isColimitOfPreserves (Under.forget _) hc)⟩
  exact adjUnder.isCardinalPresentable_leftAdjoint_obj κ P

variable [HasColimitsOfSize.{w, w} A] {W : MorphismProperty A}
  {F G : EnrichedFunctorCategory V C A} {f : F ⟶ G}
  (P : ∀ x : C, CellTree.GoodPresentation W κ (Under.mk (component f x)))

private noncomputable abbrev stage (x : C) (B : SmallLowerSet (P x).Vertex κ) :=
  (smallLowerSetDiagram (P x).tree.diagram κ).obj B

private noncomputable abbrev leg (x : C) (B : SmallLowerSet (P x).Vertex κ) :=
  (P x).smallStageCocone.ι.app B

set_option backward.isDefEq.respectTransparency false in
private noncomputable def rootedAction (x y : C) (B : SmallLowerSet (P x).Vertex κ) :
    (Under.post (T.tensorCoefficient (x ⟶[V] y))).obj (stage P x B) ⟶
      (Under.map (T.diagramAction F x y)).obj (Under.mk (component f y)) :=
  Under.homMk (T.coefficientMap (leg P x B).right (x ⟶[V] y) ≫ T.diagramAction G x y) (by
    let L := T.tensorCoefficient (x ⟶[V] y)
    change L.map (stage P x B).hom ≫ (L.map (leg P x B).right ≫ T.diagramAction G x y) =
      T.diagramAction F x y ≫ component f y
    erw [← assoc, ← L.map_comp, Under.w (leg P x B)]
    exact (T.diagramAction_naturality f x y).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The action out of one small good-cell stage factors through a small stage
at the target. The two equations are over the literal source and into the
literal target of the enriched transformation. -/
theorem exists_enrichedStageAction [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (x y : C) (B : SmallLowerSet (P x).Vertex κ) (D : SmallLowerSet (P y).Vertex κ) :
    ∃ (E : SmallLowerSet (P y).Vertex κ) (_ : D ≤ E)
      (m : T.tensor ((smallLowerSetDiagram (P x).tree.diagram κ).obj B).right (x ⟶[V] y) ⟶
        ((smallLowerSetDiagram (P y).tree.diagram κ).obj E).right),
      T.coefficientMap ((smallLowerSetDiagram (P x).tree.diagram κ).obj B).hom (x ⟶[V] y) ≫ m =
        T.diagramAction F x y ≫ ((smallLowerSetDiagram (P y).tree.diagram κ).obj E).hom ∧
      m ≫ ((P y).smallStageCocone.ι.app E).right =
        T.coefficientMap ((P x).smallStageCocone.ι.app B).right (x ⟶[V] y) ≫
          T.diagramAction G x y := by
  let K := x ⟶[V] y
  let H := T.tensorCoefficient K
  let : IsCardinalPresentable (stage P x B) κ := (P x).good.isCardinalPresentable_restrict B.property
  let : IsCardinalPresentable ((Under.post H).obj (stage P x B)) κ :=
    tensorUnder_presentable T S K _
  obtain ⟨E, hDE, m, hm⟩ := (P y).exists_stageFactor
    (T.diagramAction F x y) (rootedAction T P x y B) D
  exact ⟨E, hDE, m.right, Under.w m, congrArg Under.Hom.right hm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Enlarging the input support permits enlargement of the output support
while retaining a prescribed action on the smaller stage. The equation is
imposed in the under-category and holds on the full hom-object tensor. -/
theorem exists_enrichedStageAction_extending [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (x y : C) {B B' : SmallLowerSet (P x).Vertex κ} (b : B ≤ B')
    (D : SmallLowerSet (P y).Vertex κ)
    (m : (Under.post (T.tensorCoefficient (x ⟶[V] y))).obj
          ((smallLowerSetDiagram (P x).tree.diagram κ).obj B) ⟶
        (Under.map (T.diagramAction F x y)).obj ((smallLowerSetDiagram (P y).tree.diagram κ).obj D))
    (hm : m.right ≫ ((P y).smallStageCocone.ι.app D).right =
      T.coefficientMap ((P x).smallStageCocone.ι.app B).right (x ⟶[V] y) ≫ T.diagramAction G x y) :
    ∃ (E : SmallLowerSet (P y).Vertex κ) (d : D ≤ E)
      (n : (Under.post (T.tensorCoefficient (x ⟶[V] y))).obj
            ((smallLowerSetDiagram (P x).tree.diagram κ).obj B') ⟶
          (Under.map (T.diagramAction F x y)).obj ((smallLowerSetDiagram (P y).tree.diagram κ).obj E)),
      T.coefficientMap (inclusion (P x).tree.diagram b).right (x ⟶[V] y) ≫ n.right =
          m.right ≫ (inclusion (P y).tree.diagram d).right ∧
      n.right ≫ ((P y).smallStageCocone.ι.app E).right =
        T.coefficientMap ((P x).smallStageCocone.ι.app B').right (x ⟶[V] y) ≫ T.diagramAction G x y := by
  let L := T.tensorCoefficient (x ⟶[V] y)
  let a := T.diagramAction F x y
  let i := (Under.post L).map (inclusion (P x).tree.diagram b)
  let : IsCardinalPresentable (stage P x B) κ := (P x).good.isCardinalPresentable_restrict B.property
  let : IsCardinalPresentable (stage P x B') κ := (P x).good.isCardinalPresentable_restrict B'.property
  let : IsCardinalPresentable ((Under.post L).obj (stage P x B)) κ :=
    tensorUnder_presentable T S (x ⟶[V] y) (stage P x B)
  let : IsCardinalPresentable ((Under.post L).obj (stage P x B')) κ :=
    tensorUnder_presentable T S (x ⟶[V] y) (stage P x B')
  have hcomm : m ≫ (Under.map a).map (leg P y D) = i ≫ rootedAction T P x y B' := by
    apply Under.UnderMorphism.ext
    change m.right ≫ (leg P y D).right =
      L.map (inclusion (P x).tree.diagram b).right ≫ (L.map (leg P x B').right ≫ T.diagramAction G x y)
    have hb : (inclusion (P x).tree.diagram b).right ≫ (leg P x B').right = (leg P x B).right :=
      congrArg Under.Hom.right ((P x).smallStageCocone.w (homOfLE b))
    calc
      _ = L.map (leg P x B).right ≫ T.diagramAction G x y := hm
      _ = L.map ((inclusion (P x).tree.diagram b).right ≫ (leg P x B').right) ≫
          T.diagramAction G x y := congrArg (fun t ↦ L.map t ≫ T.diagramAction G x y) hb.symm
      _ = _ := by rw [L.map_comp, assoc]
  obtain ⟨E, d, n, hn, hl⟩ := (P y).exists_stageSquare
    (P := (Under.post L).obj (stage P x B)) (P' := (Under.post L).obj (stage P x B'))
    a D i (rootedAction T P x y B') m hcomm
  exact ⟨E, d, n, congrArg Under.Hom.right hn, congrArg Under.Hom.right hl⟩

set_option backward.isDefEq.respectTransparency false in
/-- There is a common larger small support at each target for all the
incoming enriched actions out of the prescribed small stages. -/
theorem exists_enrichedStageActions [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (hC : HasCardinalLT C κ) (B : ∀ x, SmallLowerSet (P x).Vertex κ) :
    ∃ (E : ∀ y, SmallLowerSet (P y).Vertex κ) (_ : ∀ y, B y ≤ E y)
      (m : ∀ x y : C,
        T.tensor ((smallLowerSetDiagram (P x).tree.diagram κ).obj (B x)).right (x ⟶[V] y) ⟶
          ((smallLowerSetDiagram (P y).tree.diagram κ).obj (E y)).right),
      ∀ x y, T.coefficientMap ((smallLowerSetDiagram (P x).tree.diagram κ).obj (B x)).hom
          (x ⟶[V] y) ≫ m x y =
        T.diagramAction F x y ≫ ((smallLowerSetDiagram (P y).tree.diagram κ).obj (E y)).hom ∧
      m x y ≫ ((P y).smallStageCocone.ι.app (E y)).right =
        T.coefficientMap ((P x).smallStageCocone.ι.app (B x)).right (x ⟶[V] y) ≫
          T.diagramAction G x y := by
  classical
  choose D hBD g hg using fun (y x : C) ↦ exists_enrichedStageAction T S P x y (B x) (B y)
  let (y : C) : IsCardinalFiltered (SmallLowerSet (P y).Vertex κ) κ :=
    isCardinalFiltered_smallLowerSet
  let E (y : C) := IsCardinalFiltered.max (D y) hC
  let toE (y x : C) := IsCardinalFiltered.toMax (D y) hC x
  let j (y x : C) := (smallLowerSetDiagram (P y).tree.diagram κ).map (toE y x)
  refine ⟨E, fun y ↦ (hBD y y).trans (leOfHom (toE y y)), fun x y ↦ g y x ≫ (j y x).right,
    fun x y ↦ ⟨?_, ?_⟩⟩
  · exact (assoc _ _ _).symm.trans
      ((congrArg (· ≫ (j y x).right) (hg y x).1).trans
        ((assoc _ _ _).trans (congrArg (T.diagramAction F x y ≫ ·) (Under.w (j y x)))))
  · exact (assoc _ _ _).trans
      ((congrArg (g y x ≫ ·) (congrArg Under.Hom.right ((P y).smallStageCocone.w (toE y x)))).trans
        (hg y x).2)

/-- A small enriched slice is a family of lower stages carrying a single
enriched functor structure. Its two structure maps are the given root and
colimit legs of those stages. -/
structure GoodCellSlice where
  support (x : C) : SmallLowerSet (P x).Vertex κ
  diagram : EnrichedFunctorCategory V C A
  fromSource : F ⟶ diagram
  toTarget : diagram ⟶ G
  identify (x : C) :
    ((smallLowerSetDiagram (P x).tree.diagram κ).obj (support x)).right ≅ diagram.toEnrichedFunctor.obj x
  fromSource_component (x : C) :
    component fromSource x =
      ((smallLowerSetDiagram (P x).tree.diagram κ).obj (support x)).hom ≫ (identify x).hom
  toTarget_component (x : C) :
    component toTarget x = (identify x).inv ≫ ((P x).smallStageCocone.ι.app (support x)).right

theorem GoodCellSlice.fromSource_toTarget (M : GoodCellSlice P) :
    M.fromSource ≫ M.toTarget = f := by
  apply ordinaryComponent_ext
  intro x
  rw [component_comp, M.fromSource_component, M.toTarget_component, assoc, Iso.hom_inv_id_assoc]
  exact Under.w ((P x).smallStageCocone.ι.app (M.support x))

end HigherToposTheory.EnrichedFunctorCategory
