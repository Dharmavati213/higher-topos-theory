module

public import HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
public import HigherToposTheory.Chapter2.TopologicalHomotopyFiberProducts
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter2.TopologicalHomotopyFiberProducts
import all Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Two failures of pullback comparison

[HTT Example 1.2.13.2, printed pp. 46–47](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=64).
Use the self-enrichment of compactly generated weakly Hausdorff spaces.
The homotopy pullback of two point maps is represented by the space of
paths with the prescribed endpoints.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial
open HigherToposTheory.TopologicalCategory
open scoped MonoidalCategory Topology

set_option autoImplicit false

namespace TopologicalHomotopyFiberProductExamples

noncomputable section

abbrev CG := CompactlyGeneratedWeakHausdorff.{0}

/-- The topological category of small CG spaces with the closed self-enrichment. -/
@[expose] def spaces : TopologicalCategory.{0, 1} where
  Obj := CG
  enrichment := MonoidalClosed.enrichedCategorySelf CG

abbrev obj (X : CG) : Underlying spaces := ForgetEnrichment.of CG (C := spaces) X

local notation "⟦" X "⟧ₛ" => obj X

abbrev homValue {X Y : CG} (a : underlyingHomSpace ⟦X⟧ₛ ⟦Y⟧ₛ) :
    C(X.obj, Y.obj) := a

private def arrow {X Y : CG} (a : C(X.obj, Y.obj)) : ⟦X⟧ₛ ⟶ ⟦Y⟧ₛ :=
  ForgetEnrichment.homOf CG (cgHom (ContinuousMap.const _ a))

abbrev hausdorffCG (X : Type) [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [T2Space X] : CG :=
  ⟨CompactlyGenerated.of X, isWeakHausdorff_of_t2 X⟩

@[expose] def generatedCG (X : Type) [t : TopologicalSpace X] [T2Space X] : CG :=
  ⟨{ toTop := @TopCat.of X (TopologicalSpace.compactlyGenerated X)
     is_compactly_generated := compactGeneration_isCompactlyGenerated X },
   @isWeakHausdorff_of_t2 X (TopologicalSpace.compactlyGenerated X)
     (@t2Space_antitone X _ t (compactGeneration_refines X) inferInstance)⟩

private def lift_cg {X : CG} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (f : C(X.obj, Y)) : X ⟶ generatedCG Y :=
  cgHom ⟨f, continuous_into_compactGeneration f⟩

private def forgetGeneration (X : Type) [TopologicalSpace X] [T2Space X] :
    C((generatedCG X).obj, X) :=
  ⟨id, continuous_id_of_le (compactGeneration_refines X)⟩

/-- The domain of the two point maps. -/
abbrev point : Underlying spaces := ⟦cgPoint⟧ₛ

/-- The continuous map from the one-point space with value `z`. -/
def pointMap {Z : CG} (z : Z.obj) : point ⟶ ⟦Z⟧ₛ :=
  arrow (ContinuousMap.const _ z)

def toPoint (X : CG) : ⟦X⟧ₛ ⟶ point :=
  arrow (ContinuousMap.const _ PUnit.unit)

/-- The unit interval as a CG space. -/
abbrev interval : CG := hausdorffCG unitInterval

/-- The compactly generated space of paths in `Z` with prescribed endpoints. -/
@[expose] def paths {Z : CG} [T2Space Z.obj] (x y : Z.obj) : CG :=
  generatedCG {p : C(unitInterval, Z.obj) // p 0 = x ∧ p 1 = y}

private def evaluationPath {Z : CG} [T2Space Z.obj] (x y : Z.obj) :
    C(unitInterval, underlyingHomSpace ⟦paths x y⟧ₛ ⟦Z⟧ₛ) :=
  let P := paths x y
  let pathMap : C(P.obj, C(unitInterval, Z.obj)) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(_, _)).comp (forgetGeneration _)
  cgContinuousMap (cgCurry (X := P) (Z := interval) (Y := Z) (cgHom
    ⟨fun p ↦ pathMap p.1 p.2,
      (pathMap.continuous.comp (cgContinuousMap (CartesianMonoidalCategory.fst P interval)).continuous).eval
        (cgContinuousMap (CartesianMonoidalCategory.snd P interval)).continuous⟩))

/-- The chosen point has the two terminal projections and evaluates a path at time `t`. -/
def representingPoint {Z : CG} [T2Space Z.obj] (x y : Z.obj) :
    homotopyFiberProductSpace (pointMap x) (pointMap y) ⟦paths x y⟧ₛ :=
  ⟨(pointOfUnderlyingHom (toPoint (paths x y)), pointOfUnderlyingHom (toPoint (paths x y)),
      evaluationPath x y),
    by
      apply ContinuousMap.ext
      exact fun p ↦ p.property.1,
    by
      apply ContinuousMap.ext
      exact fun p ↦ p.property.2⟩

/-- The Book comparison induced by evaluation on the prescribed-endpoint path space. -/
abbrev comparison {Z : CG} [T2Space Z.obj] (x y : Z.obj) (W : CG) :=
  homotopyFiberProductComparison (pointMap x) (pointMap y) (representingPoint x y) ⟦W⟧ₛ

theorem comparison_path_apply {Z W : CG} [T2Space Z.obj] (x y : Z.obj)
    (a : underlyingHomSpace ⟦W⟧ₛ ⟦paths x y⟧ₛ) (t : unitInterval) (w : W.obj) :
    homValue ((comparison x y W a).path t) w = (homValue a w).val t := by
  calc
    _ = homValue (evaluationPath x y t) (homValue a w) := rfl
    _ = _ := rfl

private theorem comparison_injective {Z W : CG} [T2Space Z.obj] (x y : Z.obj) :
    Function.Injective (comparison x y W) := by
  intro a b h
  apply ContinuousMap.ext
  intro w
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact congrArg (fun q ↦ homValue (q.path t) w) h

/-- Transpose a continuous family of path-space triples into a family of maps to
the representing object. The point-map coordinates are forced, so the only
data to transpose are the paths. -/
private def liftFamily {Z W K : CG} [T2Space Z.obj] {x y : Z.obj}
    (k : C(K.obj, homotopyFiberProductSpace (pointMap x) (pointMap y) ⟦W⟧ₛ)) :
    K ⟶ cgFunctionSpace W (paths x y) := by
  let timePath : interval ⊗ K ⟶ cgFunctionSpace W Z :=
    cgHom ⟨fun (t, q) ↦ (k q).path t,
      ((continuous_subtype_val.snd.snd.comp k.continuous).comp
        (cgContinuousMap (CartesianMonoidalCategory.snd interval K)).continuous).eval
          (cgContinuousMap (CartesianMonoidalCategory.fst interval K)).continuous⟩
  let swap : interval ⊗ (W ⊗ K) ⟶ W ⊗ (interval ⊗ K) :=
    lift (snd interval (W ⊗ K) ≫ fst W K)
      (lift (fst interval (W ⊗ K)) (snd interval (W ⊗ K) ≫ snd W K))
  let family := cgCurry (swap ≫ cgUncurry timePath)
  let intoPaths : C((W ⊗ K).obj, {p : C(unitInterval, Z.obj) // p 0 = x ∧ p 1 = y}) :=
    ⟨fun q ↦ ⟨cgFunction interval Z (cgContinuousMap family q),
        by
          change homValue ((k q.2).path 0) q.1 = x
          exact congrArg (fun f ↦ homValue f q.1) (k q.2).property.1,
        by
          change homValue ((k q.2).path 1) q.1 = y
          exact congrArg (fun f ↦ homValue f q.1) (k q.2).property.2⟩,
      ((forgetGeneration C(unitInterval, Z.obj)).continuous.comp
        (cgContinuousMap family).continuous).subtype_mk _⟩
  exact cgCurry (lift_cg intoPaths)

private theorem liftFamily_spec {Z W K : CG} [T2Space Z.obj] {x y : Z.obj}
    (k : C(K.obj, homotopyFiberProductSpace (pointMap x) (pointMap y) ⟦W⟧ₛ)) :
    (comparison x y W).comp (cgContinuousMap (liftFamily k)) = k := by
  apply ContinuousMap.ext
  intro q
  apply PathSpacePullback.ext
  · apply ContinuousMap.ext
    exact fun _ ↦ Subsingleton.elim (α := PUnit) _ _
  · apply ContinuousMap.ext
    exact fun _ ↦ Subsingleton.elim (α := PUnit) _ _
  · apply ContinuousMap.ext
    intro t
    apply ContinuousMap.ext
    intro w
    rfl


/-- The prescribed-endpoint path object represents the Book's path-space presheaf.
Every singular simplex of triples lifts uniquely along the comparison. -/
def representedPaths {Z : CG} [T2Space Z.obj] (x y : Z.obj) :
    HomotopyFiberProduct (pointMap x) (pointMap y) ⟦paths x y⟧ₛ where
  point := representingPoint x y
  weakEquivalence W := by
    change IsWeakHomotopyEquivalence (comparison x y (ForgetEnrichment.to CG (C := spaces) W))
    let V : CG := ForgetEnrichment.to CG (C := spaces) W
    let f := TopCat.ofHom (comparison x y V)
    apply (singular_map_weakEquivalence_iff f).mp
    have : IsIso (TopCat.toSSet.map f) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      let A := TopCat.toSSetObjEquiv (TopCat.of (underlyingHomSpace W ⟦paths x y⟧ₛ)) n
      let B := TopCat.toSSetObjEquiv
        (TopCat.of (homotopyFiberProductSpace (pointMap x) (pointMap y) W)) n
      have hmap (a) : B ((TopCat.toSSet.map f).app n a) = (comparison x y V).comp (A a) := rfl
      constructor
      · intro a b h
        apply A.injective
        apply ContinuousMap.ext
        intro z
        exact comparison_injective x y
          (ContinuousMap.congr_fun ((hmap a).symm.trans ((congrArg B h).trans (hmap b))) z)
      · intro b
        let D := Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))
        let : T2Space D :=
          (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.unop.len + 1))).t2Space
        let K := hausdorffCG D
        let k : C(K.obj, homotopyFiberProductSpace (pointMap x) (pointMap y) W) := B b
        let a : C(D, underlyingHomSpace W ⟦paths x y⟧ₛ) :=
          cgContinuousMap (liftFamily (W := V) k)
        refine ⟨A.symm a, B.injective ?_⟩
        rw [hmap]
        exact (congrArg ((comparison x y V).comp) (A.apply_symm_apply a)).trans
          (liftFamily_spec k)
    exact isWeakHomotopyEquivalence_of_isIso (SSet.toTop.map (TopCat.toSSet.map f))

/-- The empty CG space. -/
abbrev emptySpace : CG := hausdorffCG PEmpty

/-- An underlying arrow is determined by its function on points. -/
theorem arrow_ext {X Y : CG} {f g : ⟦X⟧ₛ ⟶ ⟦Y⟧ₛ}
    (h : ∀ x, homValue (pointOfUnderlyingHom f) x = homValue (pointOfUnderlyingHom g) x) :
    f = g := by
  change ForgetEnrichment.homOf CG _ = ForgetEnrichment.homOf CG _
  congr 1
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro p
  cases p
  exact ContinuousMap.ext h

private theorem endpoints_of_cone (s : PullbackCone (pointMap (Z := interval) 0) (pointMap 1))
    (w : (ForgetEnrichment.to CG (C := spaces) s.pt).obj) : False :=
  zero_ne_one (congrArg (fun f ↦ homValue (pointOfUnderlyingHom f) w) s.condition)

/-- The interval endpoint maps have empty strict pullback. -/
@[expose] def intervalStrictCone : PullbackCone (pointMap (Z := interval) 0) (pointMap 1) :=
  PullbackCone.mk (toPoint emptySpace) (toPoint emptySpace)
    (arrow_ext fun x ↦ PEmpty.elim x)

theorem intervalStrictCone_fst : intervalStrictCone.fst = toPoint emptySpace := rfl

theorem intervalStrictCone_snd : intervalStrictCone.snd = toPoint emptySpace := rfl

/-- Any strict cone on the interval endpoints has empty domain. -/
def intervalStrictCone_isLimit : IsLimit intervalStrictCone :=
  PullbackCone.IsLimit.mk _ (fun s ↦ arrow
    ⟨fun w ↦ (endpoints_of_cone s w).elim, continuous_iff_continuousAt.2 fun w ↦ (endpoints_of_cone s w).elim⟩)
    (fun s ↦ arrow_ext fun w ↦ (endpoints_of_cone s w).elim)
    (fun s ↦ arrow_ext fun w ↦ (endpoints_of_cone s w).elim)
    (fun s _ _ _ ↦ arrow_ext fun w ↦ (endpoints_of_cone s w).elim)

/-- The actual canonical comparison from the strict pullback of the interval endpoints. -/
abbrev intervalComparison :=
  (representedPaths (Z := interval) 0 1).fromStrictCone intervalStrictCone

theorem intervalComparison_spec :
    zerothHomotopyMap (comparison (Z := interval) 0 1 emptySpace) intervalComparison =
      ZerothHomotopy.mk (strictConePoint _ _ intervalStrictCone) :=
  (representedPaths (Z := interval) 0 1).fromStrictCone_spec intervalStrictCone

/-- The identity path of the interval lies in the representing path space. -/
def intervalPathWitness : (paths (Z := interval) 0 1).obj :=
  ⟨ContinuousMap.id _, rfl, rfl⟩

/-- Inverting the strict comparison would give a map from the inhabited
representing path space to the empty space. -/
theorem intervalComparison_not_isIso : ¬ IsIso intervalComparison := by
  intro h
  let k := inv intervalComparison
  change ZerothHomotopy (underlyingHomSpace ⟦paths (Z := interval) 0 1⟧ₛ ⟦emptySpace⟧ₛ) at k
  induction k with
  | mk f => exact PEmpty.elim (homValue f intervalPathWitness)


local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

abbrev circle : CG := hausdorffCG (AddCircle (1 : ℝ))

abbrev circleBase : circle.obj := ((0 : ℝ) : AddCircle (1 : ℝ))

/-- Both legs of the circle cospan select its base point. -/
abbrev circlePointMap : point ⟶ ⟦circle⟧ₛ := pointMap circleBase

private theorem homotopyCategory_point_hom_subsingleton (W : HomotopyCategory spaces) :
    Subsingleton (W ⟶ (toHomotopyCategory spaces).obj point) := by
  refine ⟨?_⟩
  intro a b
  change ZerothHomotopy (homSpace (C := spaces) W cgPoint) at a b
  induction a with
  | mk f =>
    induction b with
    | mk g =>
      have h : f = g := ContinuousMap.ext (fun _ ↦ Subsingleton.elim (α := PUnit) _ _)
      exact congrArg ZerothHomotopy.mk h

/-- The point with identity projections is the pullback of the two
identical circle maps in the path-component category. -/
@[expose] def circleHomotopyCategoryCone :
    PullbackCone ((toHomotopyCategory spaces).map circlePointMap)
      ((toHomotopyCategory spaces).map circlePointMap) :=
  PullbackCone.mk (𝟙 _) (𝟙 _) rfl

def circleHomotopyCategoryCone_isLimit : IsLimit circleHomotopyCategoryCone :=
  PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id s.fst)
    (fun s ↦ (homotopyCategory_point_hom_subsingleton s.pt).elim _ _)
    (fun s m _ _ ↦ (homotopyCategory_point_hom_subsingleton s.pt).elim m s.fst)

/-- The actual comparison from the based loop space to the point in the
path-component category. -/
abbrev circleComparison :=
  (representedPaths circleBase circleBase).toHomotopyCategoryPullback
    circleHomotopyCategoryCone_isLimit

theorem circleComparison_fst :
    circleComparison ≫ circleHomotopyCategoryCone.fst =
      classOf (representingPoint circleBase circleBase).left :=
  (representedPaths circleBase circleBase).toHomotopyCategoryPullback_fst
    circleHomotopyCategoryCone_isLimit

theorem circleComparison_snd :
    circleComparison ≫ circleHomotopyCategoryCone.snd =
      classOf (representingPoint circleBase circleBase).right :=
  (representedPaths circleBase circleBase).toHomotopyCategoryPullback_snd
    circleHomotopyCategoryCone_isLimit

/-- The representing object for the two based point maps into the circle. -/
abbrev loopSpace := paths circleBase circleBase

private def circleLoop (n : ℤ) : Path circleBase circleBase :=
  AddCircle.zsmulLoop 1 0 n

/-- The point of the representing space given by the loop of winding number `n`. -/
def loopPoint (n : ℤ) : loopSpace.obj :=
  ⟨(circleLoop n).toContinuousMap, (circleLoop n).source, (circleLoop n).target⟩

/-- Winding number distinguishes the two classes of maps from the point. -/
theorem circleLoopClasses_ne :
    (toHomotopyCategory spaces).map (pointMap (loopPoint 0)) ≠
      (toHomotopyCategory spaces).map (pointMap (loopPoint 1)) := by
  intro h
  obtain ⟨p⟩ := (classOf_eq_iff _ _).mp h
  let ev : C(underlyingHomSpace point ⟦loopSpace⟧ₛ, loopSpace.obj) :=
    ⟨fun f ↦ homValue f PUnit.unit, (continuous_eval_const PUnit.unit).comp
      (continuous_id_of_le (compactGeneration_refines C(cgPoint.obj, loopSpace.obj)))⟩
  let family : C(unitInterval, C(unitInterval, circle.obj)) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(_, _)).comp
      ((forgetGeneration _).comp (ev.comp p.toContinuousMap))
  let H : (circleLoop 0).Homotopy (circleLoop 1) :=
    { toFun := fun (s, t) ↦ family s t
      continuous_toFun := (family.continuous.comp continuous_fst).eval continuous_snd
      map_zero_left := fun t ↦ congrArg (fun f ↦ (ev f).val t) p.source
      map_one_left := fun t ↦ congrArg (fun f ↦ (ev f).val t) p.target
      prop' := by
        intro s t ht
        change (ev (p s)).val t = (circleLoop 0) t
        rcases ht with ht | ht
        · rw [ht, (ev (p s)).property.1, (circleLoop 0).source]
        · rw [Set.mem_singleton_iff.mp ht, (ev (p s)).property.2, (circleLoop 0).target] }
  have hclass := Path.Homotopic.Quotient.eq.mpr (show (circleLoop 0).Homotopic (circleLoop 1) from ⟨H⟩)
  have hw := congrArg (fun q ↦ AddCircle.windingNumber (FundamentalGroup.fromPath q)) hclass
  have : (0 : ℤ) = 1 := by
    simpa only [circleLoop, AddCircle.windingNumber_zsmulLoop] using hw
  exact zero_ne_one this

/-- The two different loop classes have the same composite with the comparison. -/
theorem circleComparison_collapses_loops :
    (toHomotopyCategory spaces).map (pointMap (loopPoint 0)) ≫ circleComparison =
      (toHomotopyCategory spaces).map (pointMap (loopPoint 1)) ≫ circleComparison :=
  (homotopyCategory_point_hom_subsingleton _).elim _ _

/-- The comparison to the pullback in the path-component category is noninvertible. -/
theorem circleComparison_not_isIso : ¬ IsIso circleComparison := by
  intro h
  exact circleLoopClasses_ne ((cancel_mono circleComparison).mp circleComparison_collapses_loops)

end
end TopologicalHomotopyFiberProductExamples
