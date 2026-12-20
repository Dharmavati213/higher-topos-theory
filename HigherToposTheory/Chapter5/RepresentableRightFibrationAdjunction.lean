/-
The last outer horn comparison uses Keima Akasaka's shared proof in
LeanFormalizations/Quasicategories/PointOvercategoryFinal.lean at add9228c.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.SliceEquivalences
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.ConeCylinderComparison
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Representable right fibrations and right adjoints

[HTT §5.2.4, April 2017, printed pp. 350–351](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=368).
Representability is finality in the total simplicial set of a right fibration.
For Lemma 5.2.4.1 we use a cylinder in the actual point slice. The
product-to-join comparison identifies its two restrictions with the two
edges of the source triangle, and both restrictions are trivial Kan fibrations.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A right fibration is representable when its total space has a final vertex. -/
@[expose]
def IsRepresentableRightFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  IsRightFibration p ∧ ∃ e : E _⦋0⦌, IsFinal E e

/-- The projection of the actual overcategory of a vertex is representable. -/
theorem isRepresentableRightFibration_pointOvercategory {D : SSet.{u}} [D.Quasicategory]
    (y : D _⦋0⦌) :
    IsRepresentableRightFibration (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) := by
  let p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  exact ⟨isRightFibration_simplicialOvercategoryProjection p, _,
    (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity y).map_iso
      (simplicialOvercategoryIsoShared p).symm⟩

/-- Postcomposition on the Book point overcategories of a right fibration is a trivial
Kan fibration. The shared comparison respects the actual postcomposition map. -/
theorem trivialKanFibrations_pointOvercategoryPostcomp {E D : SSet.{u}} {p : E ⟶ D}
    (hp : IsRightFibration p) (e : (Δ[0] : SSet.{u}) ⟶ E) :
    trivialKanFibrations (simplicialOvercategoryPostcomp e p) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  let comparison :=
    Arrow.isoMk' (simplicialOvercategoryPostcomp e p)
      (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp e p)
      (simplicialOvercategoryIsoShared e) (simplicialOvercategoryIsoShared (e ≫ p))
      (simplicialOvercategoryIsoShared_postcomp e p).symm
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff comparison).2
    (LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
      ((isRightFibration_iff_rightFibrations p).1 hp) e)

private theorem exists_final_iff_of_trivialKanFibration {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) :
    (∃ x : X _⦋0⦌, IsFinal X x) ↔ ∃ y : Y _⦋0⦌, IsFinal Y y := by
  have lifts := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)
  constructor
  · rintro ⟨x, hx⟩
    let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
    let i := a ≫ f
    have hi : Mono i := stdSimplex.isTerminalObj₀.mono_from _
    let sq : CommSq a i f (𝟙 Y) := ⟨(Category.comp_id _).symm⟩
    obtain ⟨l⟩ := ((lifts i hi).sq_hasLift sq).exists_lift
    let y := f.app (op ⦋0⦌) x
    have hl : l.l.app (op ⦋0⦌) y = x := by
      have eq := congrArg SSet.yonedaEquiv l.fac_left
      simpa only [a, i, y, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using eq
    refine ⟨y, fun n b hb ↦ ?_⟩
    obtain ⟨g, hg⟩ := hx n (b ≫ l.l) (by
      change l.l.app _ (b.app _ (boundaryLastVertex n)) = x
      rw [hb, hl])
    exact ⟨g ≫ f, by rw [← Category.assoc, hg, Category.assoc, l.fac_right, Category.comp_id]⟩
  · rintro ⟨y, hy⟩
    let i := (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
    have hInit : IsInitial (∂Δ[0] : SSet.{u}) :=
      (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).ofIso
        (Subcomplex.eqToIso SSet.boundary_zero.symm)
    let a : (∂Δ[0] : SSet.{u}) ⟶ X := hInit.to _
    let b : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
    let sq : CommSq a i f b := ⟨hInit.hom_ext _ _⟩
    obtain ⟨l⟩ := ((lifts i (inferInstance : Mono i)).sq_hasLift sq).exists_lift
    let x := SSet.yonedaEquiv l.l
    have hl : f.app (op ⦋0⦌) x = y := by
      simpa only [x, b, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using
        congrArg SSet.yonedaEquiv l.fac_right
    refine ⟨x, fun n a' ha' ↦ ?_⟩
    obtain ⟨g, hg⟩ := hy n (a' ≫ f) (by
      change f.app _ (a'.app _ (boundaryLastVertex n)) = y
      rw [ha', hl])
    let sq' : CommSq a' (∂Δ[n + 1]).ι f g := ⟨hg.symm⟩
    obtain ⟨l'⟩ := ((lifts _ (inferInstance : Mono (∂Δ[n + 1]).ι)).sq_hasLift sq').exists_lift
    exact ⟨l'.l, l'.fac_left⟩

/-- It suffices to test preservation of representability on pullbacks of the actual
point overcategories along the given functor. -/
theorem preservesRepresentableRightFibrations_iff_pointOvercategories {C D : SSet.{u}}
    [D.Quasicategory] (F : C ⟶ D) :
    (∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p') ↔
    ∀ y : D _⦋0⦌, IsRepresentableRightFibration
      (pullback.snd (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) F) := by
  constructor
  · intro H y
    exact H (IsPullback.of_hasPullback _ F) (isRepresentableRightFibration_pointOvercategory y)
  · intro H E' E t p' p pb h
    obtain ⟨hp, e, he⟩ := h
    refine ⟨(isRightFibration_iff_rightFibrations p').2
      ((LeanFormalizations.Quasicategories.rightFibrations).of_isPullback pb
        ((isRightFibration_iff_rightFibrations p).1 hp)), ?_⟩
    let a : (Δ[0] : SSet.{u}) ⟶ E := SSet.const e
    let q := simplicialOvercategoryProjection a
    let r := simplicialOvercategoryProjection (a ≫ p)
    let s := simplicialOvercategoryPostcomp a p
    have hs : s ≫ r = q ≫ p := simplicialOvercategoryChange_projection _ _ _ _
    have ht : trivialKanFibrations q :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection e).1 he
    have hu := trivialKanFibrations_pointOvercategoryPostcomp hp a
    let V := pullback q t
    let v : V ⟶ C := pullback.snd q t ≫ p'
    let w : V ⟶ pullback r F := pullback.lift (pullback.fst q t ≫ s) v (by
      dsimp only [v]
      rw [Category.assoc, hs, ← Category.assoc, pullback.condition, Category.assoc,
        Category.assoc, pb.w])
    have pb' : IsPullback w (pullback.fst q t) (pullback.fst r F) s := by
      have outer : IsPullback (w ≫ pullback.snd r F) (pullback.fst q t)
          F (s ≫ r) := by
        rw [show w ≫ pullback.snd r F = v from pullback.lift_snd _ _ _, hs]
        exact (IsPullback.of_hasPullback q t).flip.paste_horiz pb.flip
      exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback r F).flip
    have hw : trivialKanFibrations w := trivialKanFibrations.of_isPullback pb'.flip hu
    have hz : trivialKanFibrations (pullback.snd q t) :=
      trivialKanFibrations.pullback_snd q t ht
    have hR : ∃ z : (pullback r F) _⦋0⦌, IsFinal (pullback r F) z := by
      let test (b : (Δ[0] : SSet.{u}) ⟶ D) : Prop :=
        ∃ z : (pullback (simplicialOvercategoryProjection b) F) _⦋0⦌, IsFinal _ z
      exact (congrArg test (SSet.const_comp e p)).mpr (H _).2
    exact (exists_final_iff_of_trivialKanFibration hz).1
      ((exists_final_iff_of_trivialKanFibration hw).2 hR)

private theorem trivialKanFibrations_intervalPointSlice
    {X : SSet.{u}} (q : X ⟶ Δ[1]) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    trivialKanFibrations (simplicialOvercategoryProjection (y ≫ q)) := by
  have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1
    LeanFormalizations.Quasicategories.isFinal_stdSimplexOne_one
  let test (a : (Δ[0] : SSet.{u}) ⟶ Δ[1]) : Prop :=
    trivialKanFibrations (simplicialOvercategoryProjection a)
  exact (congrArg test hy).mpr h

/-- A coCartesian edge over the interval lifts from a prescribed cone in the actual
point slice at a vertex over the final endpoint. -/
theorem exists_pointOvercategoryEdgeLift_of_isCocartesianEdge
    {X : SSet.{u}} (q : X ⟶ Δ[1]) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (x : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCocartesianEdge q e)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e = x ≫ simplicialOvercategoryProjection y) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory y,
      stdSimplex.δ (1 : Fin 2) ≫ l = x ∧ l ≫ simplicialOvercategoryProjection y = e := by
  let p := simplicialOvercategoryProjection (y ≫ q)
  let r := simplicialOvercategoryPostcomp y q
  let i := stdSimplex.δ (1 : Fin 2)
  have hp := (trivialKanFibrations_eq_rlp_monomorphisms ▸
    trivialKanFibrations_intervalPointSlice q y hy)
  let sq : CommSq (x ≫ r) i p (e ≫ q) := ⟨by
    rw [Category.assoc, simplicialOvercategoryChange_projection, ← Category.assoc, ← hx,
      Category.assoc]⟩
  obtain ⟨l⟩ := ((hp i (inferInstance : Mono i)).sq_hasLift sq).exists_lift
  obtain ⟨g, hg, _, hge⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
    y q x l.l ((isCocartesianEdge_iff_shared _ _).1 he) hx l.fac_right.symm l.fac_left.symm
  exact ⟨g, hg, hge⟩

/-- Over the final endpoint of the interval, edges in the actual point slice
over a coCartesian edge are coCartesian for the point-slice projection. -/
theorem isCocartesianEdge_pointOvercategoryProjection
    {X : SSet.{u}} [X.Quasicategory] (q : X ⟶ Δ[1]) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory y)
    (he : IsCocartesianEdge q (e ≫ simplicialOvercategoryProjection y)) :
    IsCocartesianEdge (simplicialOvercategoryProjection y) e := by
  let r := simplicialOvercategoryPostcomp y q
  let π := simplicialOvercategoryProjection (y ≫ q)
  let p := simplicialOvercategoryProjection y
  have hp := (isRightFibration_iff_rightFibrations p).1 (isRightFibration_simplicialOvercategoryProjection y)
  let : InnerFibration (opFunctor.map p) :=
    (innerFibration_iff _).2
      (LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
        ((LeanFormalizations.Quasicategories.rightFibrations_iff_op_leftFibrations p).1 hp))
  have hπ : IsCocartesianEdge π (e ≫ r) := by
    apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    intro n a b sq _
    have h := trivialKanFibrations_intervalPointSlice q y hy
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact (h _ inferInstance).sq_hasLift sq
  change IsCartesianEdge (opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e)
  apply isCartesianEdge_of_isCartesianEdge_comp _ (opFunctor.map q)
  · rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp]
    exact he
  · have h := isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge y q e
      ((isCocartesianEdge_iff_shared _ _).1 he)
    have h' : IsCocartesianEdge r e := (isCocartesianEdge_iff_shared _ _).2 h
    change IsCartesianEdge (opFunctor.map r) _ at h'
    change IsCartesianEdge (opFunctor.map π) _ at hπ
    have hc := isCartesianEdge_comp (opFunctor.map r) (opFunctor.map π) _ h'
      (by rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp]; exact hπ)
    have w : r ≫ π = p ≫ q := simplicialOvercategoryChange_projection _ _ _ _
    rw [← Functor.map_comp, w, Functor.map_comp] at hc
    exact hc

/-- The source prism in an actual point slice lifts over a prism whose initial vertical
edge is coCartesian. The target point lies over the final vertex of the interval. -/
theorem hasLift_initialPrism_pointOvercategoryProjection
    {X : SSet.{u}} [X.Quasicategory] (q : X ⟶ Δ[1]) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (n : ℕ) {a : (initialPrism (n + 1) : SSet.{u}) ⟶ simplicialOvercategory y}
    {b : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (sq : CommSq a (initialPrism (n + 1)).ι (simplicialOvercategoryProjection y) b)
    (hb : IsCocartesianEdge q (prismVerticalEdge (n + 1) ≫ b)) : sq.HasLift := by
  let p := simplicialOvercategoryProjection y
  have hp := isRightFibration_simplicialOvercategoryProjection y
  let : InnerFibration p := ⟨by
    rintro _ _ _ @⟨m, i, hi, _⟩
    exact hp (m + 1) i hi⟩
  let edge := initialPrismVerticalEdge n ≫ a
  have he : IsCocartesianEdge p edge := by
    apply isCocartesianEdge_pointOvercategoryProjection q y hy
    change IsCocartesianEdge q ((initialPrismVerticalEdge n ≫ a) ≫ p)
    rwa [Category.assoc, sq.w, initialPrismVerticalEdge_ι_assoc]
  exact (isPCocartesianEdge_iff_hasLift_initialPrism p edge).1 he n sq rfl

/-- A prescribed boundary family of cones and its prescribed initial face extend together
over the original base cylinder when its initial vertical edge is coCartesian.
This is the positive-dimensional prism test for the initial comma restriction. -/
theorem exists_pointOvercategoryPrismLift
    {X : SSet.{u}} [X.Quasicategory] (q : X ⟶ Δ[1]) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (n : ℕ) (B : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hB : IsCocartesianEdge q (prismVerticalEdge (n + 1) ≫ B))
    (a : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialOvercategory y)
    (b : (Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory y)
    (ha : a ≫ simplicialOvercategoryProjection y = (boundary (n + 1)).ι ▷ Δ[1] ≫ B)
    (hb : b ≫ simplicialOvercategoryProjection y = SSet.ι₀ ≫ B)
    (hab : SSet.ι₀ ≫ a = (boundary (n + 1)).ι ≫ b) :
    ∃ c : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialOvercategory y,
      (boundary (n + 1)).ι ▷ Δ[1] ≫ c = a ∧ SSet.ι₀ ≫ c = b ∧
      c ≫ simplicialOvercategoryProjection y = B := by
  let S := boundary.{u} (n + 1)
  let T := initialEndpoint.{u}
  let W := (T : SSet.{u})
  let p := simplicialOvercategoryProjection y
  let P := Subcomplex.unionProd.pushoutObjObj S T
  have hEndpoint : T.ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro t
    ext i
    have h := (stdSimplex.mem_face_iff _ _).1 t.property i
    have hv : ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[1]).app (op ⦋m⦌) t) i = 0 := by
      rfl
    rw [hv]
    exact congrArg Fin.val (Finset.mem_singleton.1 h)
  have hIncl (K : SSet.{u}) :
      K ◁ T.ι = fst K W ≫ (SSet.ι₀ (X := K)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [W, SSet.ι₀, hEndpoint, SSet.comp_const]
  let k : (Δ[0] : SSet.{u}) ⟶ W := Subcomplex.lift (SSet.const
    (stdSimplex.obj₀Equiv.symm 0)) (by
      intro d x hx
      obtain ⟨w, rfl⟩ := hx
      apply (stdSimplex.mem_face_iff _ _).2
      intro j
      exact Finset.mem_singleton.2 rfl)
  let t : (Δ[n + 1] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u}) ⊗ W :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ k)
  have ht : t ≫ P.inl ≫ P.ι = SSet.ι₀ := by
    rw [P.inl_ι]
    change t ≫ ((Δ[n + 1] : SSet.{u}) ◁ T.ι) = _
    rw [hIncl, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have w : ((S : SSet.{u}) ◁ T.ι) ≫ a =
      (S.ι ▷ W) ≫ fst _ W ≫ b := by
    rw [hIncl, Category.assoc, hab, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let top := P.isPushout.desc (fst _ W ≫ b) a w.symm
  have htop : top ≫ p = P.ι ≫ B := by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, IsPushout.inl_desc, Category.assoc, hb, ← Category.assoc P.inl,
        P.inl_ι]
      change _ = ((Δ[n + 1] : SSet.{u}) ◁ T.ι) ≫ B
      rw [hIncl, Category.assoc]
    · rw [← Category.assoc, IsPushout.inr_desc, ← Category.assoc P.inr, P.inr_ι]
      exact ha
  let sq : CommSq top P.ι p B := ⟨htop⟩
  obtain ⟨l⟩ := (hasLift_initialPrism_pointOvercategoryProjection q y hy n sq hB).exists_lift
  have hl : P.ι ≫ l.l = top := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · change ((curriedTensor SSet).map S.ι).app Δ[1] ≫ l.l = a
    rw [← P.inr_ι, Category.assoc, hl, IsPushout.inr_desc]
  · rw [← ht, Category.assoc, Category.assoc, hl, IsPushout.inl_desc,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]

namespace IntervalCorrespondence

variable {C D : SSet.{u}} (M : IntervalCorrespondence C D) {F : C ⟶ D}

/-- The literal pullback of the Book point slice along the original functor. -/
abbrev rightComma (F : C ⟶ D) (d : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection d) F

/-- The actual slice of the correspondence at the target vertex, restricted to the
specified source. -/
abbrev mixedComma (d : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection (d ≫ M.targetInclusion)) M.sourceInclusion

private abbrev commaSlice {C D : SSet.{u}} (M : IntervalCorrespondence C D) (d : (Δ[0] : SSet.{u}) ⟶ D) :=
  simplicialOvercategoryProjection (d ≫ M.targetInclusion)

private abbrev terminalComparison (d : (Δ[0] : SSet.{u}) ⟶ D) :=
  Functor.PullbackObjObj.ofHasPullback internalHom (stdSimplex.δ (0 : Fin 2)) (commaSlice M d)

private abbrev transposeCylinder (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) :=
  (β_ (Δ[1] : SSet.{u}) C).hom ≫ H.hom

private theorem transverseEndpoint
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 C) ≫ transposeCylinder M H =
      intervalFace C i ≫ H.hom := by
  rfl

private theorem terminalTransposeEndpoint
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) :
    stdSimplex.δ (0 : Fin 2) ▷ C ≫ transposeCylinder M H =
      snd (Δ[0] : SSet.{u}) C ≫ F ≫ M.targetInclusion := by
  rw [show stdSimplex.δ (0 : Fin 2) ▷ C =
      snd (Δ[0] : SSet.{u}) C ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.comp_const, stdSimplex.δ_zero_eq_const]]
  rw [Category.assoc, transverseEndpoint, H.atTarget]

private abbrev rightConeInTotal (d : (Δ[0] : SSet.{u}) ⟶ D) :
    rightComma F d ⟶ simplicialOvercategory (d ≫ M.targetInclusion) :=
  pullback.fst (simplicialOvercategoryProjection d) F ≫
    simplicialOvercategoryPostcomp d M.targetInclusion

private theorem rightConeInTotal_projection (d : (Δ[0] : SSet.{u}) ⟶ D) :
    rightConeInTotal M (F := F) d ≫ commaSlice M d =
      pullback.snd (simplicialOvercategoryProjection d) F ≫ F ≫ M.targetInclusion := by
  simp only [rightConeInTotal]
  rw [Category.assoc, simplicialOvercategoryChange_projection,
    ← Category.assoc, pullback.condition, Category.assoc]

private def terminalConstraint
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    rightComma F d ⟶ (terminalComparison M d).pt :=
  (terminalComparison M d).isPullback.lift
    (curry (snd (Δ[0] : SSet.{u}) _ ≫ rightConeInTotal M d))
    (pullback.snd _ F ≫ curry (transposeCylinder M H)) (by
      change curry (snd (Δ[0] : SSet.{u}) _ ≫ rightConeInTotal M d) ≫ (ihom (Δ[0] : SSet.{u})).map (commaSlice M d) =
        (pullback.snd _ F ≫ curry (transposeCylinder M H)) ≫
          (pre (stdSimplex.δ (0 : Fin 2))).app M.total
      rw [← curry_natural_right, Category.assoc, rightConeInTotal_projection, Category.assoc,
        curry_pre_app, terminalTransposeEndpoint, ← curry_natural_left,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc])

/-- The pinned product-to-join comparison on the triangle of HTT Lemma 5.2.4.1.
The cone construction uses its right-hand side to model the two restrictions
in the actual point overcategories. -/
private def triangleToCone (K : SSet.{u}) :
    K ⊗ (Δ[2] : SSet.{u}) ⟶ simplicialJoin (K ⊗ (Δ[1] : SSet.{u})) Δ[0] :=
  (K ◁ (simplicialJoinStdIso 1 0).inv) ≫ coneCylinderComparison K Δ[1]

private theorem triangleToCone_bottom (K : SSet.{u}) :
    (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangleToCone K =
      simplicialJoinInl (K ⊗ (Δ[1] : SSet.{u})) Δ[0] := by
  have h : simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso 1 0).hom = stdSimplex.δ (2 : Fin 3) := by
    rw [simplicialJoinStdIso_inl]
    congr 1
    decide
  rw [triangleToCone, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, whiskerLeft_simplicialJoinInl_coneCylinderComparison]

private theorem triangleToCone_apex (K : SSet.{u}) :
    (K ◁ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌)) ≫ triangleToCone K =
      snd K (Δ[0] : SSet.{u}) ≫ simplicialJoinInr (K ⊗ (Δ[1] : SSet.{u})) Δ[0] := by
  rw [triangleToCone, ← MonoidalCategory.whiskerLeft_comp_assoc, ← simplicialJoinStdIso_inr,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_simplicialJoinInr_coneCylinderComparison]

private theorem triangleToCone_side (K : SSet.{u}) (i : Fin 2) :
    (K ◁ stdSimplex.δ (Fin.castSucc i)) ≫ triangleToCone K =
      ((K ◁ (simplicialJoinStdIso 0 0).inv) ≫ coneCylinderComparison K Δ[0]) ≫
        simplicialJoinBifunctor.map ((K ◁ stdSimplex.δ i) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have ha : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i)
      (𝟙 ⦋0⦌) = SimplexCategory.δ (Fin.castSucc i) := by
    fin_cases i <;> decide
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [ha] at h
  erw [SSet.stdSimplex.map_id ⦋0⦌] at h
  have hs : stdSimplex.δ (Fin.castSucc i) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
        (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ i) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ _
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  rw [triangleToCone, ← MonoidalCategory.whiskerLeft_comp_assoc, hs,
    MonoidalCategory.whiskerLeft_comp_assoc, coneCylinderComparison_naturality_right,
    Category.assoc]

/-- A cylinder in the point slice whose projection is the prescribed associated
cylinder and whose terminal face is the prescribed cone in the target. On a probe
these are join maps from the product cylinder joined with the target point. -/
def commaComparison
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u} :=
  pullback (terminalComparison M d).π (terminalConstraint M H d)

/-- The restriction at the terminal face, with values in the actual pullback along the
original functor. -/
def commaToRight (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    commaComparison M H d ⟶ rightComma F d :=
  pullback.snd _ _

/-- The parameter of a cylinder in the actual source. -/
abbrev commaParameter (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (d : (Δ[0] : SSet.{u}) ⟶ D) : commaComparison M H d ⟶ C :=
  commaToRight M H d ≫ pullback.snd _ F

def commaFamily
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    commaComparison M H d ⟶ (ihom (Δ[1] : SSet.{u})).obj (simplicialOvercategory (d ≫ M.targetInclusion)) :=
  pullback.fst _ _

private theorem commaFamily_projection
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    commaFamily M H d ≫ (ihom (Δ[1] : SSet.{u})).map (commaSlice M d) =
      commaParameter M H d ≫ curry (transposeCylinder M H) := by
  have hπ : (terminalComparison M d).π ≫ (terminalComparison M d).snd =
      (ihom (Δ[1] : SSet.{u})).map (commaSlice M d) :=
    (terminalComparison M d).π_snd
  have hB : terminalConstraint M H d ≫ (terminalComparison M d).snd =
      pullback.snd _ F ≫ curry (transposeCylinder M H) :=
    (terminalComparison M d).isPullback.lift_snd _ _ _
  have h := congrArg (· ≫ (terminalComparison M d).snd)
    (pullback.condition (f := (terminalComparison M d).π) (g := terminalConstraint M H d))
  change pullback.fst (terminalComparison M d).π (terminalConstraint M H d) ≫
    (ihom (Δ[1] : SSet.{u})).map (commaSlice M d) =
      (pullback.snd (terminalComparison M d).π (terminalConstraint M H d) ≫
        pullback.snd (simplicialOvercategoryProjection d) F) ≫ curry (transposeCylinder M H)
  simpa only [Category.assoc, hπ, hB] using! h

/-- The cone family over the products with the interval restricts at its terminal face
to the cone in the literal target slice, included into the correspondence. -/
theorem commaFamily_terminal
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    commaFamily M H d ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) _ =
      commaToRight M H d ≫ pullback.fst (simplicialOvercategoryProjection d) F ≫
        simplicialOvercategoryPostcomp d M.targetInclusion := by
  let W := commaComparison M H d
  let j := stdSimplex.δ.{u} (0 : Fin 2)
  let c := rightConeInTotal M (F := F) d
  let k := commaToRight M H d
  let l := commaFamily M H d
  have hw : l ≫ (terminalComparison M d).π = k ≫ terminalConstraint M H d :=
    pullback.condition
  have hπ : (terminalComparison M d).π ≫ (terminalComparison M d).fst =
      (pre j).app (simplicialOvercategory (d ≫ M.targetInclusion)) :=
    (terminalComparison M d).π_fst
  have hB : terminalConstraint M H d ≫ (terminalComparison M d).fst =
      curry (snd (Δ[0] : SSet.{u}) _ ≫ c) :=
    (terminalComparison M d).isPullback.lift_fst _ _ _
  have h : l ≫ (pre j).app _ = k ≫ curry (snd (Δ[0] : SSet.{u}) _ ≫ c) := by
    calc
      _ = (l ≫ (terminalComparison M d).π) ≫ (terminalComparison M d).fst :=
        ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) hπ)).symm
      _ = (k ≫ terminalConstraint M H d) ≫ (terminalComparison M d).fst :=
        congrArg (· ≫ (terminalComparison M d).fst) hw
      _ = _ := (Category.assoc _ _ _).trans (congrArg (k ≫ ·) hB)
  have hm : j ▷ W ≫ uncurry l = snd (Δ[0] : SSet.{u}) W ≫ k ≫ c := by
    have hu := congrArg uncurry h
    rw [uncurry_pre_app, ← curry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc] at hu
    exact hu
  let v : W ⟶ (Δ[0] : SSet.{u}) ⊗ W :=
    lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)
  have hv : v ≫ j ▷ W = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [v, j, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  change l ≫ evalAtVertex _ _ = k ≫ c
  rw [comp_evalAtVertex, ← hv, Category.assoc, hm]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ k ≫ c) (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.id_comp _))

/-- The initial face of the same family, with values in the actual mixed slice. -/
def commaToMixed (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    commaComparison M H d ⟶ mixedComma M d :=
  pullback.lift (commaFamily M H d ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _)
    (commaParameter M H d) (by
      rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, commaFamily_projection,
        Category.assoc, comp_evalAtVertex, uncurry_curry, transverseEndpoint, H.atSource])

/-- The product-to-join comparison on the edge of the triangle. -/
def edgeToPointCone (K : SSet.{u}) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialJoin (K ⊗ (Δ[0] : SSet.{u})) Δ[0] :=
  (K ◁ (simplicialJoinStdIso 0 0).inv) ≫ coneCylinderComparison K Δ[0]

private abbrev coneOfFamily
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {K : SSet.{u}} (k : K ⟶ commaComparison M H d) :
    simplicialJoin (K ⊗ (Δ[1] : SSet.{u})) Δ[0] ⟶ M.total :=
  (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) _
    ((β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry (k ≫ commaFamily M H d))).val

/-- A probe of the join comparison determines a triangle of HTT Lemma 5.2.4.1.
The product-to-join map is the Book's pinned cone-cylinder comparison. -/
def commaTriangle
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {K : SSet.{u}} (k : K ⟶ commaComparison M H d) : K ⊗ (Δ[2] : SSet.{u}) ⟶ M.total :=
  triangleToCone K ≫ coneOfFamily M H d k

/-- The bottom edge is the associated cylinder and the apex is the prescribed
point of the target. -/
theorem commaTriangle_bottom_apex
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {K : SSet.{u}} (k : K ⟶ commaComparison M H d) :
    ((K ◁ stdSimplex.δ (2 : Fin 3)) ≫ commaTriangle M H d k =
      ((k ≫ commaParameter M H d) ▷ (Δ[1] : SSet.{u})) ≫ H.hom) ∧
    ((K ◁ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌)) ≫ commaTriangle M H d k =
      snd K (Δ[0] : SSet.{u}) ≫ d ≫ M.targetInclusion) := by
  constructor
  · rw [commaTriangle, ← Category.assoc, triangleToCone_bottom, coneOfFamily,
      ← simplicialOvercategoryProjection_homEquiv, Category.assoc, ← uncurry_natural_right,
      Category.assoc, commaFamily_projection, ← Category.assoc, uncurry_natural_left,
      uncurry_curry, transposeCylinder,
      ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]
  · rw [commaTriangle, ← Category.assoc, triangleToCone_apex, Category.assoc]
    exact congrArg (snd K (Δ[0] : SSet.{u}) ≫ ·)
      (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) _ _).property

private theorem commaTriangle_side
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {K : SSet.{u}} (k : K ⟶ commaComparison M H d) (i : Fin 2) :
    (K ◁ stdSimplex.δ (Fin.castSucc i)) ≫ commaTriangle M H d k =
      edgeToPointCone K ≫ (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) _
        (fst K (Δ[0] : SSet.{u}) ≫ k ≫ commaFamily M H d ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm i.rev) _)).val := by
  have h : (K ◁ stdSimplex.δ i) ≫ (β_ K (Δ[1] : SSet.{u})).hom =
      fst K (Δ[0] : SSet.{u}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) (𝟙 K) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hv : stdSimplex.δ i = (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) :
          (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
        simpa only [Fin.rev_rev] using stdSimplex_δ_rev.{u} i.rev
      rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc (fst K Δ[0]),
        CartesianMonoidalCategory.lift_fst, hv, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc (fst K Δ[0]),
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
  have hi : (K ◁ stdSimplex.δ i) ≫
      (β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry (k ≫ commaFamily M H d) =
      fst K (Δ[0] : SSet.{u}) ≫ k ≫ commaFamily M H d ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm i.rev) _ := by
    calc
      _ = ((K ◁ stdSimplex.δ i) ≫ (β_ K (Δ[1] : SSet.{u})).hom) ≫
          uncurry (k ≫ commaFamily M H d) := (Category.assoc _ _ _).symm
      _ = _ := by rw [h, Category.assoc, ← comp_evalAtVertex, Category.assoc]
  rw [commaTriangle, ← Category.assoc, triangleToCone_side, Category.assoc, coneOfFamily,
    ← simplicialOvercategoryHomEquiv_naturality, hi]
  rfl

/-- The actual edges of the compared product triangle are the initial cone in the
mixed slice and the terminal cone in the target slice, with the same source parameter. -/
theorem commaTriangle_restrictions
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {K : SSet.{u}} (k : K ⟶ commaComparison M H d) :
    ((K ◁ stdSimplex.δ (1 : Fin 3)) ≫ commaTriangle M H d k =
      edgeToPointCone K ≫ (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) _
        (fst K (Δ[0] : SSet.{u}) ≫ k ≫ commaToMixed M H d ≫ pullback.fst _ _)).val) ∧
    ((K ◁ stdSimplex.δ (0 : Fin 3)) ≫ commaTriangle M H d k =
      edgeToPointCone K ≫ (simplicialOvercategoryHomEquiv d _
        (fst K (Δ[0] : SSet.{u}) ≫ k ≫ commaToRight M H d ≫ pullback.fst _ _)).val ≫
          M.targetInclusion) := by
  constructor
  · have h := commaTriangle_side M H d k 1
    exact h.trans (by
      rw [show (1 : Fin 2).rev = 0 by decide, commaToMixed, pullback.lift_fst])
  · have h := commaTriangle_side M H d k 0
    have hc := simplicialOvercategoryHomEquiv_postcomp d M.targetInclusion
      (fst K (Δ[0] : SSet.{u}) ≫ k ≫ commaToRight M H d ≫ pullback.fst _ _)
    exact h.trans (by
      rw [show (0 : Fin 2).rev = 1 by decide, commaFamily_terminal]
      simpa only [Category.assoc] using congrArg (edgeToPointCone K ≫ ·) hc)

/-- The initial restriction keeps the source parameter. -/
@[reassoc]
theorem commaToMixed_snd
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    commaToMixed M H d ≫ pullback.snd _ M.sourceInclusion = commaParameter M H d :=
  pullback.lift_snd _ _ _

/-- The terminal restriction lifts against all simplicial monomorphisms.
It is a pullback of terminal evaluation for the projection of the actual point slice. -/
theorem trivialKanFibrations_commaToRight [M.total.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D) :
    trivialKanFibrations (commaToRight M H d) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact ((monomorphisms SSet.{u}).rlp).pullback_snd
    (terminalComparison M d).π (terminalConstraint M H d)
    (LeanFormalizations.Quasicategories.rlp_monomorphisms_internalHomComparison_of_rightAnodyne
      LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalEndpoint
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (d ≫ M.targetInclusion)))
      (terminalComparison M d))

private abbrev initialPoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private theorem sourceInclusion_projection :
    M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

private theorem targetInclusion_projection :
    M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

set_option allowUnsafeReducibility true in
attribute [local reducible] HigherToposTheory.simplicialJoinBifunctor
  HigherToposTheory.simplicialJoinInl HigherToposTheory.simplicialJoinInr

open LeanFormalizations.Quasicategories
  (simplicialJoinColor simplicialJoinColor_naturality
   simplicialJoinInl_color simplicialJoinInr_color
   isPullback_simplicialJoinInl_color isPullback_simplicialJoinInr_color
   stdSimplex_hom_ext_on_vertices lastOuterHornFinalEdge lastOuterHornFinalEdge_comp_inclusion
   suffixPointJoinBoundaryIso suffixPointJoinBoundaryIso_hom_ι)

private theorem join_map_to_interval_ext {A B : SSet.{u}} {f g : simplicialJoin A B ⟶ Δ[1]}
    (h₀ : simplicialJoinInl A B ≫ f = simplicialJoinInl A B ≫ g)
    (h₁ : simplicialJoinInr A B ≫ f = simplicialJoinInr A B ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro v
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialJoin A B := SSet.yonedaEquiv.symm v
  suffices a ≫ f = a ≫ g by
    simpa only [a, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using!
      congrArg SSet.yonedaEquiv this
  let i := stdSimplex.obj₀Equiv (SSet.yonedaEquiv (a ≫ simplicialJoinColor A B))
  have ha : a ≫ simplicialJoinColor A B = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with hi | hi
  · have p := isPullback_simplicialJoinInl_color A B
    have w : a ≫ simplicialJoinColor A B = 𝟙 _ ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [Category.id_comp, stdSimplex.δ_one_eq_const]
      simpa only [hi] using ha
    have hl : p.lift a (𝟙 _) w ≫ simplicialJoinInl A B = a := p.lift_fst _ _ _
    rw [← hl]
    simp only [Category.assoc, h₀]
  · have p := isPullback_simplicialJoinInr_color A B
    have w : a ≫ simplicialJoinColor A B = 𝟙 _ ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [Category.id_comp, stdSimplex.δ_zero_eq_const]
      simpa only [hi] using ha
    have hr : p.lift a (𝟙 _) w ≫ simplicialJoinInr A B = a := p.lift_fst _ _ _
    rw [← hr]
    simp only [Category.assoc, h₁]

private theorem intoInterval_eq_joinColor {A B : SSet.{u}} (g : simplicialJoin A B ⟶ Δ[1])
    (h₀ : simplicialJoinInl A B ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : simplicialJoinInr A B ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    g = simplicialJoinColor A B := by
  apply join_map_to_interval_ext
  · rw [h₀, simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · rw [h₁, simplicialJoinInr_color, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem exists_rightConeInTotal [IsIso M.target] {T : SSet.{u}}
    (d : (Δ[0] : SSet.{u}) ⟶ D) (v : T ⟶ C)
    (l : T ⟶ simplicialOvercategory (d ≫ M.targetInclusion))
    (hl : l ≫ commaSlice M d = v ≫ F ≫ M.targetInclusion) :
    ∃ k : T ⟶ rightComma F d, k ≫ pullback.snd _ F = v ∧ k ≫ rightConeInTotal M d = l := by
  let P := (Δ[0] : SSet.{u})
  let a := simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T l
  have h₀ : simplicialJoinInl T P ≫ a.val ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← Category.assoc, ← simplicialOvercategoryProjection_homEquiv, hl,
      Category.assoc, Category.assoc, targetInclusion_projection, SSet.comp_const, SSet.comp_const]
  have h₁ : simplicialJoinInr T P ≫ a.val ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← Category.assoc, a.property, Category.assoc, targetInclusion_projection, SSet.comp_const]
  have ha : a.val ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
    join_map_to_interval_ext (h₀.trans (SSet.comp_const _ _).symm)
      (h₁.trans (SSet.comp_const _ _).symm)
  let c : simplicialJoin T P ⟶ correspondenceFiber M.projection 1 :=
    pullback.lift a.val (stdSimplex.isTerminalObj₀.from _) (ha.trans (SSet.comp_const _ _).symm)
  let w := c ≫ inv M.target
  have hw : w ≫ M.targetInclusion = a.val := by
    change (c ≫ inv M.target) ≫ M.target ≫ pullback.fst _ _ = _
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  have hMono : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 1) : P ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have : Mono M.targetInclusion :=
    mono_comp M.target (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
  have w₁ : simplicialJoinInr T P ≫ w = d := by
    apply (cancel_mono M.targetInclusion).1
    rw [Category.assoc, hw]
    exact a.property
  let x := (simplicialOvercategoryHomEquiv d T).symm ⟨w, w₁⟩
  have hx : x ≫ simplicialOvercategoryProjection d = v ≫ F := by
    apply (cancel_mono M.targetInclusion).1
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, Category.assoc,
      hw, Category.assoc, ← hl, simplicialOvercategoryProjection_homEquiv]
  let k := pullback.lift x v hx
  refine ⟨k, pullback.lift_snd _ _ _, ?_⟩
  apply (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T).injective
  apply Subtype.ext
  change (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T
    (k ≫ pullback.fst _ _ ≫ simplicialOvercategoryPostcomp d M.targetInclusion)).val = a.val
  have hf : k ≫ pullback.fst (simplicialOvercategoryProjection d) F = x :=
    pullback.lift_fst _ _ _
  simpa only [← Category.assoc, hf, simplicialOvercategoryHomEquiv_postcomp, x,
    Equiv.apply_symm_apply] using! hw

private theorem exists_commaFamily [IsIso M.target] {T : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (v : T ⟶ C) (l : (Δ[1] : SSet.{u}) ⊗ T ⟶ simplicialOvercategory (d ≫ M.targetInclusion))
    (hl : l ≫ commaSlice M d = Δ[1] ◁ v ≫ transposeCylinder M H) :
    ∃ a : T ⟶ commaComparison M H d,
      a ≫ commaParameter M H d = v ∧ uncurry (a ≫ commaFamily M H d) = l := by
  let P := (Δ[0] : SSet.{u})
  let j := stdSimplex.δ.{u} (0 : Fin 2)
  let e : T ⟶ (Δ[1] : SSet.{u}) ⊗ T := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T)
  have hv : e ≫ (Δ[1] ◁ v) = v ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [e, SSet.comp_const]
  have h : (e ≫ l) ≫ commaSlice M d = v ≫ F ≫ M.targetInclusion := by
    rw [Category.assoc, hl, ← Category.assoc, hv, Category.assoc, transverseEndpoint, H.atTarget]
  obtain ⟨k, hk, hk'⟩ := exists_rightConeInTotal M d v (e ≫ l) h
  let R := terminalComparison M d
  have hπ : curry l ≫ R.π = k ≫ terminalConstraint M H d := by
    apply R.hom_ext
    · have ha : R.π ≫ R.fst = (pre j).app (simplicialOvercategory (d ≫ M.targetInclusion)) :=
        R.π_fst
      have hb : terminalConstraint M H d ≫ R.fst =
          curry (snd P _ ≫ rightConeInTotal M d) := R.isPullback.lift_fst _ _ _
      have hh : curry l ≫ (pre j).app _ = k ≫ curry (snd P _ ≫ rightConeInTotal M d) := by
        rw [curry_pre_app, ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        apply congrArg curry
        have hj : j ▷ T = snd P T ≫ e := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [P, e, j, SSet.comp_const, stdSimplex.δ_zero_eq_const]
        calc
          _ = (snd P T ≫ e) ≫ l := congrArg (· ≫ l) hj
          _ = snd P T ≫ e ≫ l := Category.assoc _ _ _
          _ = _ := congrArg (snd P T ≫ ·) hk'.symm
      exact ((Category.assoc _ _ _).trans (congrArg (curry l ≫ ·) ha)).trans
        (hh.trans ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)).symm)
    · have ha : R.π ≫ R.snd = (ihom (Δ[1] : SSet.{u})).map (commaSlice M d) := R.π_snd
      have hb : terminalConstraint M H d ≫ R.snd = pullback.snd _ F ≫ curry (transposeCylinder M H) :=
        R.isPullback.lift_snd _ _ _
      have hh : curry l ≫ (ihom (Δ[1] : SSet.{u})).map (commaSlice M d) =
          k ≫ pullback.snd _ F ≫ curry (transposeCylinder M H) := by
        rw [← curry_natural_right, hl, curry_natural_left, ← Category.assoc, hk]
      exact ((Category.assoc _ _ _).trans (congrArg (curry l ≫ ·) ha)).trans
        (hh.trans ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)).symm)
  let a : T ⟶ commaComparison M H d := pullback.lift (curry l) k hπ
  refine ⟨a, ?_, ?_⟩
  · change (pullback.lift (curry l) k hπ ≫ pullback.snd R.π (terminalConstraint M H d)) ≫
      pullback.snd (simplicialOvercategoryProjection d) F = _
    erw [pullback.lift_snd, hk]
  · change uncurry (pullback.lift (curry l) k hπ ≫ pullback.fst R.π
      (terminalConstraint M H d)) = _
    erw [pullback.lift_fst, uncurry_curry]

private theorem commaFamily_ext [IsIso M.target] {T : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {a b : T ⟶ commaComparison M H d}
    (h₁ : a ≫ commaFamily M H d = b ≫ commaFamily M H d)
    (h₂ : a ≫ commaParameter M H d = b ≫ commaParameter M H d) : a = b := by
  apply pullback.hom_ext h₁
  apply pullback.hom_ext _ h₂
  let d' := d ≫ M.targetInclusion
  have hMono : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have : Mono M.targetInclusion :=
    mono_comp M.target (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
  apply (simplicialOvercategoryHomEquiv d T).injective
  apply Subtype.ext
  apply (cancel_mono M.targetInclusion).1
  have hh : (a ≫ commaToRight M H d ≫ pullback.fst _ F) ≫
      simplicialOvercategoryPostcomp d M.targetInclusion =
      (b ≫ commaToRight M H d ≫ pullback.fst _ F) ≫
        simplicialOvercategoryPostcomp d M.targetInclusion := by
    have he := congrArg
      (· ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (simplicialOvercategory d')) h₁
    have ee : commaFamily M H d ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1)
        (simplicialOvercategory d') = commaToRight M H d ≫ rightConeInTotal M d :=
      commaFamily_terminal M H d
    simpa only [Category.assoc, ee, rightConeInTotal] using! he
  have hh' := congrArg (fun f : T ⟶ simplicialOvercategory d' ↦
    (simplicialOvercategoryHomEquiv d' T f).val) hh
  rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_postcomp] at hh'
  simpa only [Category.assoc, commaToRight] using! hh'

private def commaCylinderOn {T : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (a : T ⟶ commaComparison M H d) :
    T ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (d ≫ M.targetInclusion) :=
  (β_ T (Δ[1] : SSet.{u})).hom ≫ uncurry (a ≫ commaFamily M H d)

private theorem commaCylinderOn_initial {T : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (a : T ⟶ commaComparison M H d) :
    SSet.ι₀ ≫ commaCylinderOn M H d a =
      a ≫ commaToMixed M H d ≫ pullback.fst _ _ := by
  have h : (SSet.ι₀ (X := T)) ≫ (β_ T (Δ[1] : SSet.{u})).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
  have hfst : commaToMixed M H d ≫ pullback.fst _ _ =
      commaFamily M H d ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _ :=
    pullback.lift_fst _ _ _
  calc
    _ = (SSet.ι₀ ≫ (β_ T (Δ[1] : SSet.{u})).hom) ≫ uncurry (a ≫ commaFamily M H d) :=
      (Category.assoc _ _ _).symm
    _ = (a ≫ commaFamily M H d) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _ :=
      (congrArg (· ≫ uncurry (a ≫ commaFamily M H d)) h).trans (comp_evalAtVertex _ _).symm
    _ = _ := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hfst.symm)

private theorem commaCylinderOn_projection {T : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (a : T ⟶ commaComparison M H d) :
    commaCylinderOn M H d a ≫ commaSlice M d =
      (a ≫ commaParameter M H d) ▷ (Δ[1] : SSet.{u}) ≫ H.hom := by
  rw [commaCylinderOn, Category.assoc, ← uncurry_natural_right, Category.assoc,
    commaFamily_projection, ← Category.assoc a, uncurry_natural_left, uncurry_curry]
  simp [transposeCylinder, SymmetricCategory.symmetry_assoc]

private theorem commaCylinderOn_naturality {T U : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (i : T ⟶ U) (a : U ⟶ commaComparison M H d) :
    commaCylinderOn M H d (i ≫ a) =
      i ▷ (Δ[1] : SSet.{u}) ≫ commaCylinderOn M H d a := by
  rw [commaCylinderOn, commaCylinderOn, Category.assoc i, uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

private theorem commaCylinderOn_injective {T : SSet.{u}}
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    {a b : T ⟶ commaComparison M H d} (h : commaCylinderOn M H d a = commaCylinderOn M H d b) :
    a ≫ commaFamily M H d = b ≫ commaFamily M H d :=
  uncurry_injective ((cancel_epi (β_ T (Δ[1] : SSet.{u})).hom).1 h)

/-- The initial restriction of the same comparison object is a trivial Kan fibration
when the target is the actual final fiber and the specified cylinder is coCartesian. -/
theorem trivialKanFibrations_commaToMixed [IsIso M.target] [M.total.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    trivialKanFibrations (commaToMixed M H d) := by
  rw [trivialKanFibrations_iff]
  intro n
  constructor
  intro a b sq
  let i := (boundary.{u} n).ι
  let v := b ≫ pullback.snd (commaSlice M d) M.sourceInclusion
  let cone := b ≫ pullback.fst (commaSlice M d) M.sourceInclusion
  let A := commaCylinderOn M H d a
  let B := v ▷ (Δ[1] : SSet.{u}) ≫ H.hom
  have hv : i ≫ v = a ≫ commaParameter M H d := by
    rw [← Category.assoc, ← sq.w, Category.assoc, commaToMixed_snd]
  have hA : A ≫ commaSlice M d = i ▷ (Δ[1] : SSet.{u}) ≫ B := by
    dsimp only [A, B]
    rw [commaCylinderOn_projection, ← hv, comp_whiskerRight_assoc]
  have hcone : cone ≫ commaSlice M d = SSet.ι₀ ≫ B := by
    have hl : cone ≫ commaSlice M d = v ≫ M.sourceInclusion := by
      dsimp only [cone, v]
      rw [Category.assoc, pullback.condition, Category.assoc]
    rw [hl]
    change _ = SSet.ι₀ ≫ v ▷ (Δ[1] : SSet.{u}) ≫ H.hom
    have hFace : (SSet.ι₀ (X := (Δ[n] : SSet.{u}))) ≫ v ▷ (Δ[1] : SSet.{u}) =
        v ≫ SSet.ι₀ := SSet.ι₀_comp v
    rw [← Category.assoc (SSet.ι₀ (X := (Δ[n] : SSet.{u}))), hFace, Category.assoc]
    exact congrArg (v ≫ ·) H.atSource.symm
  have ha : SSet.ι₀ ≫ A = i ≫ cone := by
    dsimp only [A, cone]
    exact (commaCylinderOn_initial M H d a).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst (commaSlice M d) M.sourceInclusion) sq.w).trans
          (Category.assoc _ _ _)))
  have hy : (d ≫ M.targetInclusion) ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Category.assoc, targetInclusion_projection, SSet.comp_const]
  have aux : ∃ c : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialOvercategory (d ≫ M.targetInclusion),
      i ▷ (Δ[1] : SSet.{u}) ≫ c = A ∧ SSet.ι₀ ≫ c = cone ∧ c ≫ commaSlice M d = B := by
    cases n with
    | zero =>
      let e := intervalEdge (SSet.yonedaEquiv v) ≫ H.hom
      have he : snd (Δ[0] : SSet.{u}) Δ[1] ≫ e = B := by
        dsimp only [e, B]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [intervalEdge, Category.assoc, CartesianMonoidalCategory.lift_fst,
            SSet.comp_const, CartesianMonoidalCategory.whiskerRight_fst]
          have hconst : fst (Δ[0] : SSet.{u}) Δ[1] =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hconst, SSet.const_comp]
          have eq : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
            stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          have hh := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) v
          rw [Category.id_comp, eq] at hh
          exact congrArg SSet.const hh
        · simp [intervalEdge]
      have hx : stdSimplex.δ (1 : Fin 2) ≫ e = cone ≫ commaSlice M d := by
        have hs : (SSet.ι₀ (X := (Δ[0] : SSet.{u}))) ≫ snd _ _ = stdSimplex.δ (1 : Fin 2) :=
          (SSet.ι₀_snd _).trans stdSimplex.δ_one_eq_const.symm
        exact ((congrArg (· ≫ e) hs).symm.trans (Category.assoc _ _ _)).trans
          ((congrArg (SSet.ι₀ ≫ ·) he).trans hcone.symm)
      obtain ⟨l, hl₀, hl⟩ := exists_pointOvercategoryEdgeLift_of_isCocartesianEdge M.projection
        (d ≫ M.targetInclusion) hy cone e (hH _) hx
      refine ⟨snd _ _ ≫ l, ?_, ?_, by rw [Category.assoc, hl, he]⟩
      · have hInit : IsInitial (∂Δ[0] : SSet.{u}) :=
          (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).ofIso
            (Subcomplex.eqToIso SSet.boundary_zero.symm)
        exact (hInit.isInitialObj (tensorRight (Δ[1] : SSet.{u})) _).hom_ext _ _
      · have hs : (SSet.ι₀ (X := (Δ[0] : SSet.{u}))) ≫ snd _ _ = stdSimplex.δ (1 : Fin 2) :=
          (SSet.ι₀_snd _).trans stdSimplex.δ_one_eq_const.symm
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l) hs).trans hl₀)
    | succ m =>
      apply exists_pointOvercategoryPrismLift M.projection (d ≫ M.targetInclusion) hy m B _ A cone
        hA hcone ha
      have hEdge : prismVerticalEdge (m + 1) ≫ v ▷ (Δ[1] : SSet.{u}) =
          intervalEdge (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [prismVerticalEdge, intervalEdge, SSet.const_comp]
      dsimp only [B]
      rw [← Category.assoc, hEdge]
      exact hH _
  obtain ⟨c, hc₀, hc₁, hc⟩ := aux
  let l := (β_ (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u})).hom ≫ c
  have hl : l ≫ commaSlice M d = (Δ[1] : SSet.{u}) ◁ v ≫ transposeCylinder M H := by
    dsimp only [l, B, transposeCylinder]
    rw [Category.assoc, hc]
    dsimp only [B]
    rw [BraidedCategory.braiding_naturality_right_assoc]
  obtain ⟨t, ht, ht'⟩ := exists_commaFamily M H d v l hl
  have ht'' : commaCylinderOn M H d t = c := by
    rw [commaCylinderOn, ht']
    dsimp only [l]
    rw [SymmetricCategory.symmetry_assoc]
  refine CommSq.HasLift.mk' ⟨t, ?_, ?_⟩
  · apply commaFamily_ext M H d
    · apply commaCylinderOn_injective M H d
      rw [commaCylinderOn_naturality, ht'', hc₀]
    · rw [Category.assoc, ht, hv]
  · apply pullback.hom_ext
    · rw [Category.assoc, ← commaCylinderOn_initial, ht'', hc₁]
    · rw [Category.assoc, commaToMixed_snd, ht]

private abbrev mixedExtension {T : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (x : T ⟶ M.mixedComma d) :=
  (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T
    (x ≫ pullback.fst _ _)).val

private theorem mixedExtension_color {T : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (x : T ⟶ M.mixedComma d) :
    mixedExtension M d x ≫ M.projection = simplicialJoinColor T Δ[0] := by
  apply intoInterval_eq_joinColor
  · rw [← Category.assoc, ← simplicialOvercategoryProjection_homEquiv, Category.assoc x,
      pullback.condition, Category.assoc, Category.assoc, sourceInclusion_projection, SSet.comp_const, SSet.comp_const]
  · rw [← Category.assoc, (simplicialOvercategoryHomEquiv _ _ _).property,
      Category.assoc, targetInclusion_projection, SSet.comp_const]

private theorem mixedExtension_naturality {T U : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (k : U ⟶ T) (x : T ⟶ M.mixedComma d) :
    mixedExtension M d (k ≫ x) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ mixedExtension M d x := by
  simpa only [mixedExtension, Category.assoc] using
    simplicialOvercategoryHomEquiv_naturality (d ≫ M.targetInclusion) k (x ≫ pullback.fst _ _)

private theorem mixedExtension_injective {T : SSet.{u}} [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) : Function.Injective (mixedExtension M (T := T) d) := by
  intro a b e
  have hab := (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T).injective (Subtype.ext e)
  have : Mono (initialPoint.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono M.sourceInclusion :=
    mono_comp M.source (pullback.fst M.projection initialPoint)
  apply pullback.hom_ext hab
  apply (cancel_mono M.sourceInclusion).1
  have h := congrArg (· ≫ commaSlice M d) hab
  simpa only [Category.assoc, commaSlice, pullback.condition] using h

private theorem exists_mixedExtension {T : SSet.{u}} [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) (a : simplicialJoin T Δ[0] ⟶ M.total)
    (h₁ : simplicialJoinInr T Δ[0] ≫ a = d ≫ M.targetInclusion)
    (h₀ : simplicialJoinInl T Δ[0] ≫ a ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x : T ⟶ M.mixedComma d, mixedExtension M d x = a := by
  let b := (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T).symm ⟨a, h₁⟩
  let c : T ⟶ correspondenceFiber M.projection 0 :=
    pullback.lift (simplicialJoinInl T Δ[0] ≫ a) (stdSimplex.isTerminalObj₀.from T)
      (by rw [Category.assoc, h₀, SSet.comp_const])
  refine ⟨pullback.lift b (c ≫ inv M.source) ?_, ?_⟩
  · rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change simplicialJoinInl T Δ[0] ≫ a = (c ≫ inv M.source) ≫ M.source ≫ pullback.fst _ _
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  · simp only [mixedExtension, pullback.lift_fst, b, Equiv.apply_symm_apply]

/-- The edge into the chosen target represented by a vertex of the actual mixed slice. -/
def mixedCommaEdge (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ M.total :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    mixedExtension M d (SSet.const z)

private theorem suffixJoin_boundary (n : ℕ) :
    (suffixPointJoinBoundaryIso.{u} n).hom ≫ (horn (n + 2) (Fin.last (n + 2))).ι =
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).hom := by
  exact suffixPointJoinBoundaryIso_hom_ι n

private theorem lastOuterHornFinalEdge_join (n : ℕ) :
    lastOuterHornFinalEdge.{u} n =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
        ((SSet.const (boundaryLastVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (suffixPointJoinBoundaryIso (0 + n)).hom := by
  have hv :
      (SSet.const (boundaryLastVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          (SSet.boundary (0 + n + 1)).ι =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (Fin.last (0 + n + 1))) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  apply (cancel_mono (SSet.horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  simp only [Category.assoc, suffixJoin_boundary,
    lastOuterHornFinalEdge_comp_inclusion]
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, hv, Category.id_comp, ← SSet.stdSimplex.map_id]
  erw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem mixedBoundary_edge {n : ℕ} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (b : (∂Δ[0 + n + 1] : SSet.{u}) ⟶ M.mixedComma d) :
    lastOuterHornFinalEdge n ≫ (suffixPointJoinBoundaryIso (0 + n)).inv ≫ mixedExtension M d b =
      M.mixedCommaEdge d (b.app (op ⦋0⦌) (boundaryLastVertex (0 + n))) := by
  rw [lastOuterHornFinalEdge_join, mixedCommaEdge]
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← mixedExtension_naturality, SSet.const_comp]

/-- A Cartesian edge represented by a vertex in the mixed slice gives a final vertex
in that total simplicial set when the specified source is the strict fiber. -/
theorem isFinal_mixedComma_of_isCartesianEdge [IsIso M.source] (d : (Δ[0] : SSet.{u}) ⟶ D)
    (z : (M.mixedComma d) _⦋0⦌)
    (hz : IsCartesianEdge M.projection (M.mixedCommaEdge d z)) : IsFinal (M.mixedComma d) z := by
  intro n
  rw [← Nat.zero_add n]
  intro b hb
  let e := suffixPointJoinBoundaryIso.{u} (0 + n)
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (0 + n + 1) 0
  let g := E.inv ≫ simplicialJoinColor (Δ[0 + n + 1] : SSet.{u}) Δ[0]
  let a := e.inv ≫ mixedExtension M d b
  have w : a ≫ M.projection = (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ g := by
    dsimp only [a, g]
    apply (cancel_epi e.hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, mixedExtension_color]
    rw [← Category.assoc e.hom, suffixJoin_boundary,
      Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinColor_naturality]
  have hEdge : lastOuterHornFinalEdge n ≫ a = M.mixedCommaEdge d z := by
    dsimp only [a]
    rw [mixedBoundary_edge, hb]
  let sq : CommSq a (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι M.projection g := ⟨w⟩
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hz n sq hEdge).exists_lift
  let L := E.hom ≫ l.l
  have hL : simplicialJoinBifunctor.map ((boundary (0 + n + 1)).ι ×ₘ 𝟙 _) ≫ L =
      mixedExtension M d b := by
    dsimp only [L]
    erw [← Category.assoc, ← suffixJoin_boundary,
      Category.assoc, l.fac_left]
    exact Iso.hom_inv_id_assoc e _
  have h₁ : simplicialJoinInr _ _ ≫ L = d ≫ M.targetInclusion := by
    have h := congrArg (simplicialJoinInr (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] ≫ ·) hL
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at h
    exact h.trans (simplicialOvercategoryHomEquiv _ _ _).property
  have h₀ : simplicialJoinInl _ _ ≫ L ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [L]
    rw [Category.assoc, l.fac_right]
    dsimp only [g]
    erw [Iso.hom_inv_id_assoc, simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const]
  obtain ⟨l', hl'⟩ := exists_mixedExtension M d L h₁ h₀
  exact ⟨l', mixedExtension_injective M d (by rw [mixedExtension_naturality, hl', hL])⟩

/-- The edge represented by a mixed cone lies over the nondegenerate interval edge. -/
theorem mixedCommaEdge_over (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌) :
    M.mixedCommaEdge d z ≫ M.projection = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [mixedCommaEdge, Category.assoc, mixedExtension_color,
    LeanFormalizations.Quasicategories.simplicialJoinColor_eq,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    ← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id,
    Category.id_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv_hom_id

private theorem joinPoint_inr (n : ℕ) :
    simplicialJoinInr (Δ[0 + n + 1] : SSet.{u}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso (0 + n + 1) 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫
        stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
          (Fin.last (0 + n + 2)) (Fin.le_last _)) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _
  rw [← Functor.map_comp]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem mixedBoundary_target (n : ℕ) :
    stdSimplex.δ (0 : Fin 2) ≫ lastOuterHornFinalEdge.{u} n ≫
        (suffixPointJoinBoundaryIso (0 + n)).inv =
      simplicialJoinInr (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
    rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  rw [lastOuterHornFinalEdge_join]
  simp only [Category.assoc]
  rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), h,
    ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]),
    simplicialJoinInr_naturality, Category.id_comp]
  exact ((Category.assoc _ _ _).trans
    (congrArg (simplicialJoinInr (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] ≫ ·)
      (suffixPointJoinBoundaryIso (0 + n)).hom_inv_id)).trans (Category.comp_id _)

private theorem mixedCommaEdge_target (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ M.mixedCommaEdge d z = d ≫ M.targetInclusion := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
    rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  rw [mixedCommaEdge, ← Category.assoc, h]
  exact (simplicialOvercategoryHomEquiv _ _ _).property

private theorem baseOfMixedHorn {n : ℕ}
    (g : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h : stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
          (Fin.last (0 + n + 2)) (Fin.le_last _)) ≫ g = 𝟙 _) :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso (0 + n + 1) 0).hom ≫ g =
      simplicialJoinColor (Δ[0 + n + 1] : SSet.{u}) Δ[0] := by
  apply intoInterval_eq_joinColor
  · let b := stdSimplex.preimage g
    have hb : stdSimplex.map b = g := stdSimplex.map_preimage g
    have he := h
    rw [← hb, ← Functor.map_comp, ← stdSimplex.map_id] at he
    have hpen : b.toOrderHom (Fin.last (0 + n + 1)).castSucc = 0 := by
      have eq := stdSimplex.map_injective he
      exact congrArg (fun k : ⦋1⦌ ⟶ ⦋1⦌ ↦ k.toOrderHom 0) eq
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, ← hb, ← Functor.map_comp]
    have hc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[0 + n + 1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.map (SimplexCategory.const ⦋0 + n + 1⦌ ⦋1⦌ 0) := by
      rw [show SimplexCategory.const ⦋0 + n + 1⦌ ⦋1⦌ 0 =
          SimplexCategory.const ⦋0 + n + 1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) by
            ext i
            rfl, Functor.map_comp]
      change _ = stdSimplex.map _ ≫ stdSimplex.δ (1 : Fin 2)
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hc]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0 + n + 1⦌) (Y := ⦋1⦌))
    ext j : 3
    change b.toOrderHom ((AugmentedSimplexCategory.inl' ⦋0 + n + 1⦌ ⦋0⦌).toOrderHom j) = 0
    apply le_antisymm _ (Fin.zero_le _)
    have hj : (AugmentedSimplexCategory.inl' ⦋0 + n + 1⦌ ⦋0⦌).toOrderHom j ≤
        (Fin.last (0 + n + 1)).castSucc := by
      rw [AugmentedSimplexCategory.inl'_eval]
      exact Fin.le_last j
    exact (b.toOrderHom.monotone hj).trans_eq hpen
  · rw [← Category.assoc, joinPoint_inr, Category.assoc, h, Category.comp_id,
      stdSimplex.δ_zero_eq_const]

/-- A final vertex of the mixed slice detects the Cartesian property of the actual
edge it represents. The source is identified with the strict initial fiber. -/
theorem isCartesianEdge_mixedCommaEdge_of_isFinal [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌)
    (hz : IsFinal (M.mixedComma d) z) :
    IsCartesianEdge M.projection (M.mixedCommaEdge d z) := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n a g sq he
  let e := suffixPointJoinBoundaryIso.{u} (0 + n)
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (0 + n + 1) 0
  have hBase : stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
        (Fin.last (0 + n + 2)) (Fin.le_last _)) ≫ g = 𝟙 _ := by
    rw [← lastOuterHornFinalEdge_comp_inclusion, Category.assoc, ← sq.w,
      ← Category.assoc, he, mixedCommaEdge_over]
  have hColor := baseOfMixedHorn g hBase
  have ha : (e.hom ≫ a) ≫ M.projection =
      simplicialJoinColor (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] := by
    rw [Category.assoc, sq.w, ← Category.assoc, suffixJoin_boundary,
      Category.assoc, hColor, simplicialJoinColor_naturality]
  obtain ⟨b, hb⟩ := exists_mixedExtension M d (e.hom ≫ a) (by
    rw [← mixedBoundary_target n, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, he,
      mixedCommaEdge_target]) (by
    rw [ha, simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have hVertex : b.app (op ⦋0⦌) (boundaryLastVertex (0 + n)) = z := by
    have hEdge := mixedBoundary_edge M d b
    rw [hb, Iso.inv_hom_id_assoc, he] at hEdge
    unfold mixedCommaEdge at hEdge
    have hh := (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv).1 hEdge
    have hv := mixedExtension_injective M d hh
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hv.symm
  obtain ⟨L, hL⟩ := hz (0 + n) b hVertex
  refine CommSq.HasLift.mk' ⟨E.inv ≫ mixedExtension M d L, ?_, ?_⟩
  · apply (cancel_epi e.hom).1
    rw [← Category.assoc, ← Category.assoc, suffixJoin_boundary,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← mixedExtension_naturality, hL, hb]
  · apply (cancel_epi E.hom).1
    rw [← Category.assoc, Iso.hom_inv_id_assoc, mixedExtension_color, hColor]

/-- Every edge over the interval with the given target is represented by a vertex
of the mixed slice when the source is the strict initial fiber. -/
theorem exists_mixedCommaEdge [IsIso M.source] (d : (Δ[0] : SSet.{u}) ⟶ D)
    (e : (Δ[1] : SSet.{u}) ⟶ M.total) (he : e ≫ M.projection = 𝟙 _)
    (ht : stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion) :
    ∃ z : (M.mixedComma d) _⦋0⦌, M.mixedCommaEdge d z = e := by
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have h₀ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ E.hom = stdSimplex.δ (1 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  have h₁ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ E.hom = stdSimplex.δ (0 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  obtain ⟨z, hz⟩ := exists_mixedExtension M d (E.hom ≫ e) (by
    rw [← Category.assoc, h₁, ht]) (by
    rw [Category.assoc E.hom, he, Category.comp_id, h₀, stdSimplex.δ_one_eq_const])
  refine ⟨SSet.yonedaEquiv z, ?_⟩
  rw [mixedCommaEdge, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, hz]
  exact E.inv_hom_id_assoc e

/-- A Cartesian lift to the given point is equivalent to a final vertex in the
actual mixed slice with the strict initial fiber as source. -/
theorem exists_cartesianLift_iff_exists_final_mixedComma [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ M.total, e ≫ M.projection = 𝟙 _ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion ∧ IsCartesianEdge M.projection e) ↔
    ∃ z : (M.mixedComma d) _⦋0⦌, IsFinal (M.mixedComma d) z := by
  constructor
  · rintro ⟨e, he, ht, hc⟩
    obtain ⟨z, rfl⟩ := exists_mixedCommaEdge M d e he ht
    exact ⟨z, isFinal_mixedComma_of_isCartesianEdge M d z hc⟩
  · rintro ⟨z, hz⟩
    exact ⟨M.mixedCommaEdge d z, mixedCommaEdge_over M d z, mixedCommaEdge_target M d z,
      isCartesianEdge_mixedCommaEdge_of_isFinal M d z hz⟩

/-- The mixed-lift criterion of HTT Lemma 5.2.4.1 follows from trivial Kan lifting
for the initial restriction of the same cylinder of actual cones. -/
private theorem exists_cartesianLift_iff_rightComma_representable_of_initialRestriction
    [IsIso M.source] [M.total.Quasicategory] [D.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : (Δ[0] : SSet.{u}) ⟶ D)
    (hInitial : trivialKanFibrations (commaToMixed M H d)) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ M.total, e ≫ M.projection = 𝟙 _ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion ∧ IsCartesianEdge M.projection e) ↔
    IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection d) F) := by
  have hr : IsRightFibration (pullback.snd (simplicialOvercategoryProjection d) F) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.pullback_snd _ F
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection d)))
  exact (exists_cartesianLift_iff_exists_final_mixedComma M d).trans
    ((exists_final_iff_of_trivialKanFibration hInitial).symm.trans
      ((exists_final_iff_of_trivialKanFibration (trivialKanFibrations_commaToRight M H d)).trans
        ⟨fun hz ↦ ⟨hr, hz⟩, And.right⟩))

/-- **HTT Lemma 5.2.4.1.** In a correspondence with its two strict endpoint
fibers, the pullback of a point slice along the associated left functor is
representable exactly when the interval edge has a Cartesian lift to that point. -/
theorem exists_cartesianLift_iff_rightComma_representable
    [IsIso M.source] [IsIso M.target] [M.total.Quasicategory] [D.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom))
    (d : (Δ[0] : SSet.{u}) ⟶ D) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ M.total, e ≫ M.projection = 𝟙 _ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion ∧ IsCartesianEdge M.projection e) ↔
    IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection d) F) :=
  exists_cartesianLift_iff_rightComma_representable_of_initialRestriction M H d
    (trivialKanFibrations_commaToMixed M H d hH)

/-- In a correspondence with its two strict endpoint fibers, Cartesian lifting
is equivalent to preservation of representability along the associated left functor. -/
theorem isCartesianFibration_iff_preservesRepresentableRightFibrations
    [IsIso M.source] [IsIso M.target] [InnerFibration M.projection] [D.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    IsCartesianFibration M.projection ↔
      ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
        IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p' := by
  let : M.total.Quasicategory := SSet.quasicategory_of_innerFibration M.projection
  rw [preservesRepresentableRightFibrations_iff_pointOvercategories F]
  constructor
  · intro h y
    let d : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
    apply (exists_cartesianLift_iff_rightComma_representable M H hH d).1
    obtain ⟨e, ht, hb, hc⟩ := h.2 (𝟙 Δ[1]) (d ≫ M.targetInclusion) (by
      rw [Category.comp_id, Category.assoc, targetInclusion_projection, SSet.comp_const,
        stdSimplex.δ_zero_eq_const])
    exact ⟨e, hb, ht, hc⟩
  · intro h
    refine ⟨inferInstance, fun f y hy ↦ ?_⟩
    rcases stdSimplex_one_edge_cases f with hdeg | rfl
    · refine ⟨SSet.const (SSet.yonedaEquiv y), ?_, ?_, isPCartesianEdge_const _ _⟩
      · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hy]
        have hh : stdSimplex.δ (0 : Fin 2) ≫ f =
            (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) :
              (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
        exact ((congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) hh).trans
          (SSet.comp_const _ _)).symm.trans (stdSimplex_edge_eq_of_apply_eq f hdeg).symm
    · rw [Category.comp_id, stdSimplex.δ_zero_eq_const] at hy
      let a : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber M.projection 1 :=
        pullback.lift y (𝟙 _) (hy.trans (Category.id_comp _).symm)
      let d := a ≫ inv M.target
      have hd : d ≫ M.targetInclusion = y := by
        change (a ≫ inv M.target) ≫ M.target ≫ pullback.fst _ _ = y
        rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
      have hh : IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection d) F) := by
        have hdc : d = SSet.const (SSet.yonedaEquiv d) := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        let test (z : (Δ[0] : SSet.{u}) ⟶ D) : Prop :=
          IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection z) F)
        exact (congrArg test hdc).mpr (h _)
      obtain ⟨e, he, ht, hc⟩ := (exists_cartesianLift_iff_rightComma_representable M H hH d).2 hh
      exact ⟨e, ht.trans hd, he, hc⟩

/-- When the exact associated left functor is presented by a correspondence with
strict endpoint fibers, preservation of representability supplies a right adjoint
in the Book's interval-correspondence sense. -/
theorem exists_rightAdjoint_of_preservesRepresentableRightFibrations
    [C.Quasicategory] [D.Quasicategory] [IsIso M.source] [IsIso M.target]
    [InnerFibration M.projection] (hF : M.IsAssociatedLeft F)
    (h : ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p') :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨H, hH⟩ := hF
  have hCart := (isCartesianFibration_iff_preservesRepresentableRightFibrations M H hH).2 h
  obtain ⟨G, hG⟩ := AssociatedRelativeOvercategory.exists_associatedRight_of_cartesian M hCart
  have hLeft : M.IsAssociatedLeft F := ⟨H, hH⟩
  have hc := isCocartesianFibration_of_associatedLeft M hLeft
  exact ⟨G, ⟨M, inferInstance, inferInstance, hCart, hc⟩, hLeft, hG⟩

private theorem exists_final_iff_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    (∃ x : X _⦋0⦌, IsFinal X x) ↔ ∃ y : Y _⦋0⦌, IsFinal Y y := by
  obtain ⟨P, _, _, r, t, _, _, hr, ht⟩ := hf.exists_brownFactorization
  rw [← trivialKanFibrations_eq_rlp_monomorphisms] at hr ht
  exact (exists_final_iff_of_trivialKanFibration hr).symm.trans
    (exists_final_iff_of_trivialKanFibration ht)

private theorem exists_final_pullback_iff_of_categoricalEquivalences
    {C C' D D' E E' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    [D.Quasicategory] [D'.Quasicategory]
    {g : C ⟶ D} {g' : C' ⟶ D'} {p : E ⟶ D} {p' : E' ⟶ D'}
    {c : C ⟶ C'} {d : D ⟶ D'} {e : E ⟶ E'}
    (hp : IsRightFibration p) (hp' : IsRightFibration p')
    (hc : categoricalEquivalences c) (hd : categoricalEquivalences d)
    (he : categoricalEquivalences e) (hg : g ≫ d = c ≫ g')
    (h : p ≫ d = e ≫ p') :
    (∃ x : (pullback p g) _⦋0⦌, IsFinal (pullback p g) x) ↔
      ∃ y : (pullback p' g') _⦋0⦌, IsFinal (pullback p' g') y := by
  let b := (IsPullback.of_hasPullback p g).flip
  let b' := (IsPullback.of_hasPullback p' g').flip
  have hq := quasicategoryIsofibrations_of_isRightFibration hp
  have hq' := quasicategoryIsofibrations_of_isRightFibration hp'
  let : (pullback p g).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback b.flip hq).1
  let : (pullback p' g').Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback b'.flip hq').1
  let m := pullback.map p g p' g' e c d h hg
  exact exists_final_iff_of_categoricalEquivalences
    (categoricalEquivalences_of_pullbackMap b b' hq hq' hg h hc hd he
      (m := m) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _))

/-- A Book adjunction preserves representability under literal pullback along its
left adjoint. The endpoint equivalences act on the actual point-slice pullbacks. -/
theorem preservesRepresentableRightFibrations_of_leftAdjoint {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint F G) :
    ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p' := by
  obtain ⟨A, ⟨H, hH⟩, _⟩ := h
  let M := A.toIntervalCorrespondence
  let : C.Quasicategory := A.sourceQuasicategory
  let : D.Quasicategory := A.targetQuasicategory
  let : InnerFibration M.projection := A.cartesian.1
  let : M.total.Quasicategory := SSet.quasicategory_of_innerFibration M.projection
  let C₀ := correspondenceFiber M.projection 0
  let D₁ := correspondenceFiber M.projection 1
  let : C₀.Quasicategory := (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback M.projection _) A.cartesian.quasicategoryIsofibrations).1
  let : D₁.Quasicategory := (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback M.projection _) A.cartesian.quasicategoryIsofibrations).1
  let N : IntervalCorrespondence C D₁ :=
    { total := M.total
      projection := M.projection
      source := M.source
      target := 𝟙 D₁
      sourceEquivalence := M.sourceEquivalence
      targetEquivalence := categoricalEquivalences.id_mem _ }
  let N₀ : IntervalCorrespondence C₀ D₁ :=
    { total := M.total
      projection := M.projection
      source := 𝟙 C₀
      target := 𝟙 D₁
      sourceEquivalence := categoricalEquivalences.id_mem _
      targetEquivalence := categoricalEquivalences.id_mem _ }
  let : IsIso N.target := inferInstanceAs (IsIso (𝟙 D₁))
  let : IsIso N₀.source := inferInstanceAs (IsIso (𝟙 C₀))
  let H₁ : N.Cylinder N.sourceInclusion ((F ≫ M.target) ≫ N.targetInclusion) :=
    ⟨H.hom, H.over, H.atSource, H.atTarget.trans (by
      change F ≫ M.target ≫ pullback.fst _ _ =
        (F ≫ M.target) ≫ (𝟙 D₁ ≫ pullback.fst _ _)
      rw [Category.id_comp, Category.assoc])⟩
  apply (preservesRepresentableRightFibrations_iff_pointOvercategories F).2
  intro y
  let d : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let a := d ≫ M.target
  let b := a ≫ N.targetInclusion
  have hs : N.sourceInclusion = M.source ≫ N₀.sourceInclusion := by
    change M.source ≫ pullback.fst _ _ = M.source ≫ 𝟙 C₀ ≫ pullback.fst _ _
    rw [Category.id_comp]
  have hzero : ∃ z : (N₀.mixedComma a) _⦋0⦌, IsFinal (N₀.mixedComma a) z := by
    apply (exists_cartesianLift_iff_exists_final_mixedComma N₀ a).1
    obtain ⟨e, ht, hb, hc⟩ := A.cartesian.2 (𝟙 Δ[1]) (a ≫ N₀.targetInclusion) (by
      rw [Category.comp_id, Category.assoc, targetInclusion_projection, SSet.comp_const,
        stdSimplex.δ_zero_eq_const])
    exact ⟨e, hb, ht, hc⟩
  have hsource : ∃ z : (N.mixedComma a) _⦋0⦌, IsFinal (N.mixedComma a) z := by
    have hr := isRightFibration_simplicialOvercategoryProjection b
    apply (exists_final_pullback_iff_of_categoricalEquivalences hr hr M.sourceEquivalence
      (categoricalEquivalences.id_mem M.total) (categoricalEquivalences.id_mem _)
      (g := N.sourceInclusion) (g' := N₀.sourceInclusion)
      ((Category.comp_id _).trans hs) ((Category.comp_id _).trans (Category.id_comp _).symm)).2
    exact hzero
  have hright : ∃ z : (rightComma (F ≫ M.target) a) _⦋0⦌,
      IsFinal (rightComma (F ≫ M.target) a) z :=
    (exists_final_iff_of_trivialKanFibration (trivialKanFibrations_commaToRight N H₁ a)).1
      ((exists_final_iff_of_trivialKanFibration
        (trivialKanFibrations_commaToMixed N H₁ a hH)).2 hsource)
  have hp := isRightFibration_simplicialOvercategoryProjection d
  have hp' := isRightFibration_simplicialOvercategoryProjection a
  refine ⟨(isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.pullback_snd _ F
      ((isRightFibration_iff_rightFibrations _).1 hp)), ?_⟩
  exact (exists_final_pullback_iff_of_categoricalEquivalences hp hp' (categoricalEquivalences.id_mem C)
    M.targetEquivalence (categoricalEquivalences_simplicialOvercategoryPostcomp d M.target
      M.targetEquivalence) (by simp) (simplicialOvercategoryChange_projection _ _ _ _).symm).2 hright

section OppositeCorrespondence

set_option backward.isDefEq.respectTransparency false

private abbrev oppositeProjection {X : SSet.{u}} (q : X ⟶ Δ[1]) :=
  SSet.opFunctor.map q ≫ (stdSimplex.opIso ⦋1⦌).hom

private theorem oppositeFiberPullback {X : SSet.{u}} (q : X ⟶ Δ[1]) (i : Fin 2) :
    IsPullback (SSet.opFunctor.map (pullback.fst q
      (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)))) (SSet.opFunctor.map
      (pullback.snd q (SSet.const (stdSimplex.obj₀Equiv.symm i.rev))) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (oppositeProjection q) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  have h₀ : stdSimplex.map (SimplexCategory.δ i) =
      (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    change stdSimplex.δ i = _
    simpa only [Fin.rev_rev] using stdSimplex_δ_rev.{u} i.rev
  have h₁ : stdSimplex.map (SimplexCategory.δ i.rev) =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := stdSimplex_δ_rev i
  rw [← h₀, ← h₁, ← SimplexCategory.rev_map_δ]
  exact isPullback_oppositeSimplexPullback q (SimplexCategory.δ i)

private def reverseInterval (N : IntervalCorrespondence D.op C.op)
    [IsIso N.source] [IsIso N.target] : IntervalCorrespondence C D where
  total := N.total.op
  projection := oppositeProjection N.projection
  source := (SSet.opFunctorCompOpFunctorIso.app C).inv ≫ SSet.opFunctor.map N.target ≫
    (oppositeFiberPullback N.projection 0).isoPullback.hom
  target := (SSet.opFunctorCompOpFunctorIso.app D).inv ≫ SSet.opFunctor.map N.source ≫
    (oppositeFiberPullback N.projection 1).isoPullback.hom
  sourceEquivalence := categoricalEquivalences.of_isIso _
  targetEquivalence := categoricalEquivalences.of_isIso _

private instance reverseInterval_source_isIso (N : IntervalCorrespondence D.op C.op)
    [IsIso N.source] [IsIso N.target] : IsIso (reverseInterval N).source := by
  dsimp only [reverseInterval]
  infer_instance

private instance reverseInterval_target_isIso (N : IntervalCorrespondence D.op C.op)
    [IsIso N.source] [IsIso N.target] : IsIso (reverseInterval N).target := by
  dsimp only [reverseInterval]
  infer_instance

private theorem reverseInterval_sourceInclusion (N : IntervalCorrespondence D.op C.op)
    [IsIso N.source] [IsIso N.target] :
    (reverseInterval N).sourceInclusion =
      SSet.opFunctorCompOpFunctorIso.inv.app C ≫ SSet.opFunctor.map N.targetInclusion := by
  change (SSet.opFunctorCompOpFunctorIso.inv.app C ≫ SSet.opFunctor.map N.target ≫
    (oppositeFiberPullback N.projection 0).isoPullback.hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, Category.assoc, (oppositeFiberPullback N.projection 0).isoPullback_hom_fst,
    Functor.map_comp]
  rfl

private theorem reverseInterval_targetInclusion (N : IntervalCorrespondence D.op C.op)
    [IsIso N.source] [IsIso N.target] :
    (reverseInterval N).targetInclusion =
      SSet.opFunctorCompOpFunctorIso.inv.app D ≫ SSet.opFunctor.map N.sourceInclusion := by
  change (SSet.opFunctorCompOpFunctorIso.inv.app D ≫ SSet.opFunctor.map N.source ≫
    (oppositeFiberPullback N.projection 1).isoPullback.hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, Category.assoc, (oppositeFiberPullback N.projection 1).isoPullback_hom_fst,
    Functor.map_comp]
  rfl

private abbrev opCylinderProduct (T : SSet.{u}) :=
  CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor T.op (Δ[1] : SSet.{u})

private def reverseCylinderParameter (T : SSet.{u}) :
    T ⊗ (Δ[1] : SSet.{u}) ⟶ (T.op ⊗ (Δ[1] : SSet.{u})).op :=
  lift (fst _ _ ≫ SSet.opFunctorCompOpFunctorIso.inv.app T)
    (snd _ _ ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫ (opCylinderProduct T).inv

@[reassoc]
private theorem reverseCylinderParameter_fst (T : SSet.{u}) :
    reverseCylinderParameter T ≫ SSet.opFunctor.map (fst _ (Δ[1] : SSet.{u})) =
      fst T Δ[1] ≫ SSet.opFunctorCompOpFunctorIso.inv.app T := by

  rw [reverseCylinderParameter, ← CartesianMonoidalCategory.prodComparison_fst]
  change (_ ≫ (opCylinderProduct T).inv) ≫ (opCylinderProduct T).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, CartesianMonoidalCategory.lift_fst]

@[reassoc]
private theorem reverseCylinderParameter_snd (T : SSet.{u}) :
    reverseCylinderParameter T ≫ SSet.opFunctor.map (snd T.op (Δ[1] : SSet.{u})) =
      snd _ _ ≫ (stdSimplex.opIso ⦋1⦌).inv := by

  rw [reverseCylinderParameter, ← CartesianMonoidalCategory.prodComparison_snd]
  change (_ ≫ (opCylinderProduct T).inv) ≫ (opCylinderProduct T).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact CartesianMonoidalCategory.lift_snd _ _

private theorem op_const {U V : SSet.{u}} (y : V _⦋0⦌) :
    SSet.opFunctor.map (SSet.const (X := U) y) = SSet.const (SSet.opObjEquiv.symm y) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem reverseCylinderParameter_face (T : SSet.{u}) (i : Fin 2) :
    intervalFace T i ≫ reverseCylinderParameter T =
      SSet.opFunctorCompOpFunctorIso.inv.app T ≫ SSet.opFunctor.map (intervalFace T.op i.rev) := by
  apply (cancel_mono (opCylinderProduct T).hom).1
  apply CartesianMonoidalCategory.hom_ext
  all_goals simp only [show (opCylinderProduct T).hom =
    CartesianMonoidalCategory.prodComparison SSet.opFunctor T.op Δ[1] from rfl,
    Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
    CartesianMonoidalCategory.prodComparison_snd]
  · refine (Category.assoc (intervalFace T i) _ _).symm.trans ?_
    refine (congrArg (intervalFace T i ≫ ·) (reverseCylinderParameter_fst T)).trans ?_
    rw [CartesianMonoidalCategory.lift_fst_assoc,
      ← Functor.map_comp, intervalFace, CartesianMonoidalCategory.lift_fst, SSet.opFunctor.map_id T.op]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine (Category.assoc (intervalFace T i) _ _).symm.trans ?_
    refine (congrArg (intervalFace T i ≫ ·) (reverseCylinderParameter_snd T)).trans ?_
    rw [CartesianMonoidalCategory.lift_snd_assoc,
      ← Functor.map_comp, intervalFace, CartesianMonoidalCategory.lift_snd, op_const, SSet.comp_const]
    rw [SSet.const_comp]
    fin_cases i <;> rfl

private theorem reverseCylinderParameter_edge {T : SSet.{u}} (x : T _⦋0⦌) :
    intervalEdge x ≫ reverseCylinderParameter T =
      LeanFormalizations.Quasicategories.opEdgeMap (intervalEdge (SSet.opObjEquiv.symm x)) := by
  apply (cancel_mono (opCylinderProduct T).hom).1
  apply CartesianMonoidalCategory.hom_ext
  all_goals simp only [show (opCylinderProduct T).hom =
    CartesianMonoidalCategory.prodComparison SSet.opFunctor T.op Δ[1] from rfl,
    Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
    CartesianMonoidalCategory.prodComparison_snd]
  · refine (Category.assoc (intervalEdge x) _ _).symm.trans ?_
    refine (congrArg (intervalEdge x ≫ ·) (reverseCylinderParameter_fst T)).trans ?_
    rw [CartesianMonoidalCategory.lift_fst_assoc,
      LeanFormalizations.Quasicategories.opEdgeMap, Category.assoc,
      ← Functor.map_comp, intervalEdge, CartesianMonoidalCategory.lift_fst, op_const,
      SSet.comp_const, SSet.const_comp]
    rfl
  · refine (Category.assoc (intervalEdge x) _ _).symm.trans ?_
    refine (congrArg (intervalEdge x ≫ ·) (reverseCylinderParameter_snd T)).trans ?_
    rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
      LeanFormalizations.Quasicategories.opEdgeMap, Category.assoc,
      ← Functor.map_comp, intervalEdge, CartesianMonoidalCategory.lift_snd, SSet.opFunctor.map_id (Δ[1] : SSet.{u}),
      Category.comp_id]

private theorem reverseInterval_associatedLeft (N : IntervalCorrespondence D.op C.op)
    [IsIso N.source] [IsIso N.target] (hN : N.IsAssociatedRight (SSet.opFunctor.map F)) :
    (reverseInterval N).IsAssociatedLeft F := by
  obtain ⟨G, hG⟩ := hN
  refine ⟨⟨reverseCylinderParameter C ≫ SSet.opFunctor.map G.hom, ?_, ?_, ?_⟩, ?_⟩
  · change (reverseCylinderParameter C ≫ SSet.opFunctor.map G.hom) ≫
      (SSet.opFunctor.map N.projection ≫ (stdSimplex.opIso ⦋1⦌).hom) = _
    rw [Category.assoc, ← Functor.map_comp_assoc, G.over, reverseCylinderParameter_snd_assoc,
      Iso.inv_hom_id, Category.comp_id]
  · change intervalFace C 0 ≫ (reverseCylinderParameter C ≫ SSet.opFunctor.map G.hom) =
      (reverseInterval N).sourceInclusion
    have h := congrArg (· ≫ SSet.opFunctor.map G.hom) (reverseCylinderParameter_face C 0)
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, show (0 : Fin 2).rev = 1 by decide,
      G.atTarget] at h
    exact h.trans (reverseInterval_sourceInclusion N).symm
  · change intervalFace C 1 ≫ (reverseCylinderParameter C ≫ SSet.opFunctor.map G.hom) =
      F ≫ (reverseInterval N).targetInclusion
    have h := congrArg (· ≫ SSet.opFunctor.map G.hom) (reverseCylinderParameter_face C 1)
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, show (1 : Fin 2).rev = 0 by decide,
      G.atSource, Functor.map_comp] at h
    have hn : SSet.opFunctorCompOpFunctorIso.inv.app C ≫
        SSet.opFunctor.map (SSet.opFunctor.map F) =
        F ≫ SSet.opFunctorCompOpFunctorIso.inv.app D :=
      (SSet.opFunctorCompOpFunctorIso.inv.naturality F).symm
    calc
      _ = SSet.opFunctorCompOpFunctorIso.inv.app C ≫
          SSet.opFunctor.map (SSet.opFunctor.map F) ≫ SSet.opFunctor.map N.sourceInclusion := by
        simpa only [Category.assoc] using h
      _ = F ≫ (reverseInterval N).targetInclusion := by
        rw [reverseInterval_targetInclusion, ← Category.assoc, hn, Category.assoc]
  · intro x
    change IsCocartesianEdge (oppositeProjection N.projection)
      (intervalEdge x ≫ reverseCylinderParameter C ≫ SSet.opFunctor.map G.hom)
    rw [← Category.assoc, reverseCylinderParameter_edge,
      ← LeanFormalizations.Quasicategories.opEdgeMap_comp]
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_comp
    · exact (isCocartesianEdge_iff_shared _ _).1
        ((isCartesianEdge_iff_isCocartesianEdge_op _ _).1 (hG (SSet.opObjEquiv.symm x)))
    · exact LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
        (rlp_of_isIso _ _) _

/-- Every functor of quasicategories has a coCartesian correspondence with strict endpoints
whose left cylinder presents the original functor. -/
theorem exists_strictAssociatedLeft [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    ∃ M : IntervalCorrespondence C D, IsIso M.source ∧ IsIso M.target ∧
      InnerFibration M.projection ∧ M.IsAssociatedLeft F := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let N := CartesianIntervalCorrespondence.correspondence (SSet.opFunctor.map F)
  let hN := CartesianIntervalCorrespondence.isCartesianFibration_correspondence (SSet.opFunctor.map F)
  let M := reverseInterval N
  have hc : LeanFormalizations.Quasicategories.cocartesianFibrations M.projection :=
    LeanFormalizations.Quasicategories.cocartesianFibrations_comp _ _
      ((LeanFormalizations.Quasicategories.cartesianFibrations_iff_op_cocartesianFibrations _).1
        ((isCartesianFibration_iff_shared _).1 hN))
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)
  exact ⟨M, inferInstance, inferInstance, (SSet.innerFibration_iff _).2 hc.1,
    reverseInterval_associatedLeft N (CartesianIntervalCorrespondence.isAssociatedRight _)⟩

end OppositeCorrespondence

/-- Preservation of representable right fibrations by literal pullback along the
original functor implies the existence of a right adjoint. -/
theorem exists_rightAdjoint_of_pullback_preservesRepresentability
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (h : ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p') :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨M, hS, hT, hp, hF⟩ := exists_strictAssociatedLeft F
  exact exists_rightAdjoint_of_preservesRepresentableRightFibrations M hF h

end IntervalCorrespondence

/-- **HTT Proposition 5.2.4.2.** A functor has a right adjoint in the Book's
interval-correspondence sense exactly when its literal pullbacks preserve
representable right fibrations. -/
theorem exists_rightAdjoint_iff_pullback_preservesRepresentability
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
      ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
        IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p' :=
  ⟨fun ⟨_, h⟩ ↦ IntervalCorrespondence.preservesRepresentableRightFibrations_of_leftAdjoint h,
    IntervalCorrespondence.exists_rightAdjoint_of_pullback_preservesRepresentability F⟩

end

end HigherToposTheory
