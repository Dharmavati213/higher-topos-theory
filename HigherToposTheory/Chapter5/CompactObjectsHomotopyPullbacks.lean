module

public import HigherToposTheory.Chapter5.ColimitsHomotopyPullbacks
public import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter5.PrintedYoneda
import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FilteredStageUnion
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import Mathlib.CategoryTheory.Limits.Types.Filtered
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SliceEquivalences
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Filtered colimits and compact objects in Joyal homotopy pullbacks

[HTT Lemma 5.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=455)
(April 9, 2017, printed pp. 437–438). Colimit existence and preservation follow
from the corresponding assertions on the original undercategories. For
compactness, pull back each of the four original left fibrations to the
principal lower ideals of the cofinal poset and apply functorial Kan
replacement to the resulting strict square. The stage colimit and its
comparison to the apex are formed over the given cone. The printed Yoneda
functor then compares the original point slice with its space-valued
classifier and recovers the source compactness test in large spaces.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial
set_option autoImplicit false

universe u v w

namespace HigherToposTheory

section OriginalComparisons

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B}
  {p : A ⟶ S} {q : B ⟶ S} {κ : Cardinal.{v}}

/-- The original apex admits small `κ`-filtered colimits and the two original
projections preserve them. The cardinal has an independent universe. -/
theorem IsJoyalHomotopyPullback.kappaContinuous_projections [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) :
    IsKappaContinuous a κ ∧ IsKappaContinuous b κ := by
  let : A.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : S.Quasicategory := hp.codomain
  have hcart := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  have colimits {K : SSet.{u}} (hK : IsKappaFiltered K κ) (f : K ⟶ P) :=
    hcart.colimitDiagrams (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK) f
  let apex : HasKappaFilteredColimits P κ :=
    ⟨inferInstance, hp.domain.isRegular, fun hK f ↦ (colimits hK f).2⟩
  have projects {K : SSet.{u}} (hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ P) (hc : IsColimitDiagram c) :
      IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) :=
    ((colimits hK (simplicialRightConeDiagram.app K ≫ c)).1 c rfl).1 hc
  exact ⟨⟨apex, inferInstance, fun hK c hc ↦ (projects hK c hc).1⟩,
    ⟨apex, inferInstance, fun hK c hc ↦ (projects hK c hc).2⟩⟩

/-- Clause (1) of HTT Lemma 5.4.5.7 for the actual Joyal homotopy pullback. -/
theorem IsJoyalHomotopyPullback.hasKappaFilteredColimits [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) :
    HasKappaFilteredColimits P κ :=
  (h.kappaContinuous_projections sq hp hq).1.domain

/-- The colimit argument for a diagram whose simplices are in a smaller
universe than the ambient square. The input shape is filtered before lifting,
and the original ambient categories and projections are used without lifting
or replacing them. -/
theorem IsJoyalHomotopyPullback.colimitDiagrams_ulift
    {X Y Z W : SSet.{max u w}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    [W.Quasicategory] {l : X ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ W} {t : Z ⟶ W}
    (sq : CommSq l r s t) (h : IsJoyalHomotopyPullback sq)
    {K : SSet.{w}} {κ₀ : Cardinal.{v}} (hK : IsKappaFiltered K κ₀)
    (hY : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ f : SSet.uliftFunctor.{u, w}.obj J ⟶ Y,
        ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Y,
          simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c)
    (hZ : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ f : SSet.uliftFunctor.{u, w}.obj J ⟶ Z,
        ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Z,
          simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c)
    (hs : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Y,
        IsColimitDiagram c → IsColimitDiagram (c ≫ s))
    (ht : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Z,
        IsColimitDiagram c → IsColimitDiagram (c ≫ t))
    (f : SSet.uliftFunctor.{u, w}.obj K ⟶ X) :
    (∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj K) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ c = f →
        (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ l) ∧ IsColimitDiagram (c ≫ r))) ∧
    ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj K) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c :=
  ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h).colimitDiagrams
    (hY hK) (hZ hK) (hs hK) (ht hK) f

section MappingDiagrams

variable {C D T : SSet.{u}}

/-- The pullback of the point undercategory along a diagram. Taking the base
to be a right cone gives the left fibration in the proof of HTT 5.4.5.7. -/
abbrev corepresentingLeftFibration (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) : Over T :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection x) c)

theorem isLeftFibration_corepresentingLeftFibration [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    IsLeftFibration (corepresentingLeftFibration x c).hom :=
  (isLeftFibration_iff_leftFibrations _).2
    (LeanFormalizations.Quasicategories.leftFibrations.pullback_snd _ _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection x)))

/-- Postcomposition of the point undercategory induces a map of the actual
left fibrations over the same diagram shape. -/
def corepresentingLeftFibrationMap (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    corepresentingLeftFibration x c ⟶ corepresentingLeftFibration y d :=
  Over.homMk
    (pullback.map _ _ _ _ (simplicialUndercategoryPostcompTo x f hx) (𝟙 T) f
      (simplicialUndercategoryPostcompTo_projection x f hx).symm
      (by simpa only [Category.id_comp] using hc))
    (by simp [corepresentingLeftFibration])

@[reassoc (attr := simp)]
theorem corepresentingLeftFibrationMap_fst (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx hc).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialUndercategoryPostcompTo x f hx := by
  change pullback.map _ _ _ _ _ (𝟙 T) f
    (simplicialUndercategoryPostcompTo_projection x f hx).symm
    (by simpa only [Category.id_comp] using hc) ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- The map of mapping diagrams still lies over the identity on the given base. -/
@[reassoc (attr := simp)]
theorem corepresentingLeftFibrationMap_snd (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx hc).left ≫
      (corepresentingLeftFibration y d).hom = (corepresentingLeftFibration x c).hom :=
  Over.w _

/-- Comparing two ambient quasicategories by a categorical equivalence induces
a categorical equivalence of the original pullbacks of the point slices. -/
theorem categoricalEquivalences_corepresentingLeftFibrationMap
    [C.Quasicategory] [D.Quasicategory] [T.Quasicategory] {f : C ⟶ D}
    (hf : categoricalEquivalences f)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    categoricalEquivalences (corepresentingLeftFibrationMap f hx hc).left := by
  have isofibration {U V : SSet.{u}} {r : U ⟶ V} (hr : IsLeftFibration r) :
      quasicategoryIsofibrations r := by
    let h := (isLeftFibration_iff_leftFibrations r).1 hr
    exact (quasicategoryIsofibrations_iff r).2
      ⟨⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩,
        LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource r h⟩
  have hs : categoricalEquivalences (simplicialUndercategoryPostcompTo x f hx) := by
    subst y
    exact categoricalEquivalences_simplicialUndercategoryChange x f hf
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).flip
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection y) d).flip
    (isofibration (isLeftFibration_simplicialUndercategoryProjection x))
    (isofibration (isLeftFibration_simplicialUndercategoryProjection y))
    (hc.trans (Category.id_comp d).symm)
    (simplicialUndercategoryPostcompTo_projection x f hx).symm
    (categoricalEquivalences.id_mem T) hf hs (by
      rw [Category.comp_id]
      exact corepresentingLeftFibrationMap_snd f hx hc)
    (corepresentingLeftFibrationMap_fst f hx hc)

/-- An inner fibration induces a left fibration on the corepresenting
diagrams over a fixed base. The relative slice comparison is taken with
respect to the inclusion of the empty diagram into the given point. -/
theorem isLeftFibration_corepresentingLeftFibrationMap
    (f : C ⟶ D) [InnerFibration f] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    IsLeftFibration (corepresentingLeftFibrationMap f (x := x) (c := c) rfl rfl).left := by
  let k := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let : Mono k := inferInstanceAs (Mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
  let U := simplicialUndercategoryProjection (k ≫ x)
  let V := simplicialUndercategoryProjection (k ≫ x ≫ f)
  let : IsIso U := isIso_simplicialUndercategoryProjection_of_isInitial
    Subcomplex.isInitialBot (k ≫ x)
  let : IsIso V := isIso_simplicialUndercategoryProjection_of_isInitial
    Subcomplex.isInitialBot (k ≫ x ≫ f)
  let r := simplicialUndercategoryChange (r := k ≫ x ≫ f) (k ≫ x) (𝟙 _) f (by simp)
  let s := simplicialUndercategoryChange (r := k ≫ x ≫ f) (x ≫ f) k (𝟙 _) (by simp)
  let m := simplicialUndercategoryRelativeComparison k x f
  let E := corepresentingLeftFibration x c
  let F := corepresentingLeftFibration (x ≫ f) (c ≫ f)
  let g := (corepresentingLeftFibrationMap f (x := x) (c := c) rfl rfl).left
  have hr : r ≫ V = U ≫ f := simplicialUndercategoryChange_projection _ _ _ _
  have hs : s ≫ V = simplicialUndercategoryProjection (x ≫ f) := by
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ x ≫ f) (x ≫ f) k (𝟙 _) (by simp)
  let j : F.left ⟶ pullback r s :=
    pullback.lift (F.hom ≫ c ≫ inv U) (pullback.fst _ _) (by
      apply (cancel_mono V).1
      simp only [Category.assoc, hr, hs, IsIso.inv_hom_id_assoc]
      exact pullback.condition.symm)
  have hu : m ≫ pullback.fst r s ≫ U = simplicialUndercategoryProjection x := by
    change simplicialUndercategoryRelativeComparison k x f ≫ pullback.fst _ _ ≫ U = _
    rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst]
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ x) x k (𝟙 _) (by simp)
  have hv : m ≫ pullback.snd r s = simplicialUndercategoryPostcompTo x f rfl :=
    simplicialUndercategoryRelativeComparison_snd k x f
  have hw : CommSq g (pullback.fst _ _) j m := by
    constructor
    apply pullback.hom_ext
    · apply (cancel_mono U).1
      simp only [Category.assoc, j, pullback.lift_fst_assoc, IsIso.inv_hom_id,
        Category.comp_id, hu]
      rw [← Category.assoc, show g ≫ F.hom = E.hom from Over.w _, pullback.condition]
      rfl
    · simp only [Category.assoc, j, pullback.lift_snd, g, corepresentingLeftFibrationMap_fst,
        hv]
  let lift (t : PullbackCone j m) : t.pt ⟶ E.left := pullback.lift t.snd (t.fst ≫ F.hom) (by
    have h := congrArg (· ≫ pullback.fst r s ≫ U) t.condition
    simpa only [Category.assoc, j, pullback.lift_fst_assoc, IsIso.inv_hom_id, Category.comp_id,
      hu] using h.symm)
  have hpb : IsPullback g (pullback.fst _ _) j m := by
    refine IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
    · intro t
      apply pullback.hom_ext
      · have h := congrArg (· ≫ pullback.snd r s) t.condition
        simpa only [Category.assoc, j, pullback.lift_snd, hv,
          lift, g, corepresentingLeftFibrationMap_fst, pullback.lift_fst_assoc] using h.symm
      · change lift t ≫ g ≫ F.hom = t.fst ≫ F.hom
        rw [show g ≫ F.hom = E.hom from Over.w _]
        exact pullback.lift_snd _ _ _
    · exact fun t ↦ pullback.lift_fst _ _ _
    · intro t l h₁ h₂
      apply pullback.hom_ext
      · exact h₂.trans (pullback.lift_fst _ _ _).symm
      · change l ≫ E.hom = lift t ≫ E.hom
        rw [show lift t ≫ E.hom = t.fst ≫ F.hom from pullback.lift_snd _ _ _, ← h₁,
          Category.assoc, show g ≫ F.hom = E.hom from Over.w _]
  apply (isLeftFibration_iff_leftFibrations _).2
  exact LeanFormalizations.Quasicategories.leftFibrations.of_isPullback hpb.flip
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryRelativeComparison k x f))

private theorem corepresentingLeftFibrationMap_comp {H : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ H} {j : C ⟶ H} (hj : f ≫ g = j)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {z : (Δ[0] : SSet.{u}) ⟶ H} {c : T ⟶ C} {d : T ⟶ D} {e : T ⟶ H}
    (hx : x ≫ f = y) (hy : y ≫ g = z) (hz : x ≫ j = z)
    (hc : c ≫ f = d) (hd : d ≫ g = e) (he : c ≫ j = e) :
    corepresentingLeftFibrationMap f hx hc ≫ corepresentingLeftFibrationMap g hy hd =
      corepresentingLeftFibrationMap j hz he := by
  have h : simplicialUndercategoryPostcompTo x f hx ≫ simplicialUndercategoryPostcompTo y g hy =
      simplicialUndercategoryPostcompTo x j hz := by
    apply (simplicialUndercategoryHomEquiv z _).injective
    apply Subtype.ext
    let l := simplicialUndercategoryPostcompTo x f hx
    let m := simplicialUndercategoryPostcompTo y g hy
    let n := simplicialUndercategoryPostcompTo x j hz
    let e := (simplicialUndercategoryHomEquiv x _ (𝟙 (simplicialUndercategory x))).val
    calc
      _ = (simplicialUndercategoryHomEquiv z _ ((𝟙 _ ≫ l) ≫ m)).val := by
        rw [Category.id_comp]
      _ = (simplicialUndercategoryHomEquiv y _ (𝟙 _ ≫ l)).val ≫ g :=
        simplicialUndercategoryHomEquiv_postcompTo y g hy (𝟙 _ ≫ l)
      _ = (e ≫ f) ≫ g := congrArg (· ≫ g)
        (simplicialUndercategoryHomEquiv_postcompTo x f hx (𝟙 _))
      _ = e ≫ j := by rw [Category.assoc, hj]
      _ = (simplicialUndercategoryHomEquiv z _ (𝟙 _ ≫ n)).val :=
        (simplicialUndercategoryHomEquiv_postcompTo x j hz (𝟙 _)).symm
      _ = _ := by rw [Category.id_comp]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  apply pullback.hom_ext
  · rw [Category.assoc, corepresentingLeftFibrationMap_fst,
      corepresentingLeftFibrationMap_fst, corepresentingLeftFibrationMap_fst_assoc, h]
  · change (_ ≫ _) ≫ (corepresentingLeftFibration z e).hom =
      _ ≫ (corepresentingLeftFibration z e).hom
    simp only [Category.assoc, corepresentingLeftFibrationMap_snd]

private theorem quasicategory_corepresentingLeftFibration
    [C.Quasicategory] [T.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    (corepresentingLeftFibration x c).left.Quasicategory := by
  let h := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_corepresentingLeftFibration x c)
  let : InnerFibration (corepresentingLeftFibration x c).hom :=
    ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩
  exact quasicategory_of_innerFibration (corepresentingLeftFibration x c).hom

private theorem categoricalFibrations_corepresentingLeftFibrationMap
    [D.Quasicategory] [T.Quasicategory] {f : C ⟶ D} (hf : categoricalFibrations f)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    categoricalFibrations (corepresentingLeftFibrationMap f hx hc).left := by
  subst y d
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1
    (categoricalFibrations_le_quasicategoryIsofibrations f hf)).1
  let h := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_corepresentingLeftFibrationMap f x c)
  let : (corepresentingLeftFibration (x ≫ f) (c ≫ f)).left.Quasicategory :=
    quasicategory_corepresentingLeftFibration _ _
  apply (categoricalFibrations_iff_quasicategoryIsofibrations _).2
  exact (quasicategoryIsofibrations_iff _).2
    ⟨⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩,
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource _ h⟩

end MappingDiagrams

section MappingSquare

variable {T : SSet.{u}}
  {x : (Δ[0] : SSet.{u}) ⟶ P} {xA : (Δ[0] : SSet.{u}) ⟶ A}
  {xB : (Δ[0] : SSet.{u}) ⟶ B} {xS : (Δ[0] : SSet.{u}) ⟶ S}
  {c : T ⟶ P} {cA : T ⟶ A} {cB : T ⟶ B} {cS : T ⟶ S}
  (ha : x ≫ a = xA) (hb : x ≫ b = xB) (hp : xA ≫ p = xS) (hq : xB ≫ q = xS)
  (ca : c ≫ a = cA) (cb : c ≫ b = cB) (cp : cA ≫ p = cS) (cq : cB ≫ q = cS)

include ha hb hp hq ca cb cp cq in
/-- The mapping diagrams on the four images of the given vertex and diagram
form a square, with the maps induced by the given ambient square. -/
theorem corepresentingLeftFibration_commSq (sq : CommSq a b p q) :
    CommSq (corepresentingLeftFibrationMap a ha ca) (corepresentingLeftFibrationMap b hb cb)
      (corepresentingLeftFibrationMap p hp cp) (corepresentingLeftFibrationMap q hq cq) := by
  refine ⟨Over.OverMorphism.ext ?_⟩
  simp only [Over.comp_left]
  apply pullback.hom_ext
  · simpa only [Category.assoc, corepresentingLeftFibrationMap_fst,
      corepresentingLeftFibrationMap_fst_assoc] using
      congrArg (pullback.fst (simplicialUndercategoryProjection x) c ≫ ·)
        (simplicialUndercategoryPostcompTo_commSq sq ha hb hp hq).w
  · change (_ ≫ _) ≫ (corepresentingLeftFibration xS cS).hom =
      (_ ≫ _) ≫ (corepresentingLeftFibration xS cS).hom
    simp only [Category.assoc, corepresentingLeftFibrationMap_snd]

include ha hb hp hq ca cb cp cq in
/-- On a strict pullback, the actual corepresenting left fibrations form a
strict pullback. This applies to the cone itself and to each of its restrictions. -/
theorem corepresentingLeftFibration_isPullback (sq : IsPullback a b p q) :
    IsPullback (corepresentingLeftFibrationMap a ha ca).left
      (corepresentingLeftFibrationMap b hb cb).left (corepresentingLeftFibrationMap p hp cp).left
      (corepresentingLeftFibrationMap q hq cq).left := by
  let U := simplicialUndercategoryPostcompTo_isPullback sq ha hb hp hq
  let A' := corepresentingLeftFibration xA cA
  let B' := corepresentingLeftFibration xB cB
  let p' := (corepresentingLeftFibrationMap p hp cp).left
  let q' := (corepresentingLeftFibrationMap q hq cq).left
  let s := corepresentingLeftFibration_commSq ha hb hp hq ca cb cp cq sq.toCommSq
  let w := CommSq.mk (congrArg Over.Hom.left s.w)
  have fstEq (t : PullbackCone p' q') :
      (t.fst ≫ pullback.fst (simplicialUndercategoryProjection xA) cA) ≫
          simplicialUndercategoryPostcompTo xA p hp =
        (t.snd ≫ pullback.fst (simplicialUndercategoryProjection xB) cB) ≫
          simplicialUndercategoryPostcompTo xB q hq := by
    simpa only [p', q', Category.assoc, corepresentingLeftFibrationMap_fst] using
      congrArg (· ≫ pullback.fst (simplicialUndercategoryProjection xS) cS) t.condition
  have sndEq (t : PullbackCone p' q') : t.fst ≫ A'.hom = t.snd ≫ B'.hom := by
    simpa only [p', q', A', B', Category.assoc, corepresentingLeftFibrationMap_snd] using
      congrArg (· ≫ (corepresentingLeftFibration xS cS).hom) t.condition
  let sliceLift (t : PullbackCone p' q') :=
    U.lift (t.fst ≫ pullback.fst _ _) (t.snd ≫ pullback.fst _ _) (fstEq t)
  have liftBase (t : PullbackCone p' q') :
      sliceLift t ≫ simplicialUndercategoryProjection x = t.fst ≫ (A'.hom ≫ c) := by
    apply sq.hom_ext
    · rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x a ha,
        ← Category.assoc, show sliceLift t ≫ simplicialUndercategoryPostcompTo x a ha =
          t.fst ≫ pullback.fst _ _ from U.lift_fst _ _ _]
      simp only [Category.assoc, ca, pullback.condition]
      rfl
    · rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x b hb,
        ← Category.assoc, show sliceLift t ≫ simplicialUndercategoryPostcompTo x b hb =
          t.snd ≫ pullback.fst _ _ from U.lift_snd _ _ _]
      simp only [Category.assoc, cb, pullback.condition]
      exact congrArg (· ≫ cB) (sndEq t).symm
  let lift (t : PullbackCone p' q') :=
    pullback.lift (sliceLift t) (t.fst ≫ A'.hom) ((liftBase t).trans (Category.assoc _ _ _).symm)
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
  · intro t
    apply pullback.hom_ext
    · simp [lift, sliceLift]
    · change lift t ≫ _ ≫ (corepresentingLeftFibration xA cA).hom = _
      rw [corepresentingLeftFibrationMap_snd]
      exact pullback.lift_snd _ _ _
  · intro t
    apply pullback.hom_ext
    · simp [lift, sliceLift]
    · change lift t ≫ _ ≫ (corepresentingLeftFibration xB cB).hom = _
      rw [corepresentingLeftFibrationMap_snd, show lift t ≫ (corepresentingLeftFibration x c).hom =
        t.fst ≫ A'.hom from pullback.lift_snd _ _ _]
      exact sndEq t
  · intro t m hma hmb
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply U.hom_ext
      · rw [Category.assoc, ← corepresentingLeftFibrationMap_fst a ha ca, ← Category.assoc, hma]
        exact (U.lift_fst _ _ _).symm
      · rw [Category.assoc, ← corepresentingLeftFibrationMap_fst b hb cb, ← Category.assoc, hmb]
        exact (U.lift_snd _ _ _).symm
    · change m ≫ (corepresentingLeftFibration x c).hom = lift t ≫ _
      calc
        _ = (m ≫ (corepresentingLeftFibrationMap a ha ca).left) ≫ A'.hom := by
          rw [Category.assoc, corepresentingLeftFibrationMap_snd]
        _ = t.fst ≫ A'.hom := congrArg (· ≫ A'.hom) hma
        _ = _ := (pullback.lift_snd _ _ _).symm

include ha hb hp hq ca cb cp cq in
/-- For the original Joyal homotopy pullback, the square of mapping diagrams
on a quasicategory is Joyal homotopy Cartesian. In particular this compares
the four original maps after restricting to any vertex of a right cone. -/
theorem IsJoyalHomotopyCartesian.corepresentingLeftFibration
    [A.Quasicategory] [B.Quasicategory] [P.Quasicategory] [S.Quasicategory] [T.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) :
    IsJoyalHomotopyCartesian (corepresentingLeftFibrationMap a ha ca).left
      (corepresentingLeftFibrationMap b hb cb).left (corepresentingLeftFibrationMap p hp cp).left
      (corepresentingLeftFibrationMap q hq cq).left := by
  obtain ⟨A', B', hB', p', q', i, j, hi, hj, hp', ei, ej, egap⟩ := h.exists_replacement
  let : B'.Quasicategory := hB'
  let : InnerFibration p' := ((quasicategoryIsofibrations_iff p').1
    (categoricalFibrations_le_quasicategoryIsofibrations p' hp')).1
  let : A'.Quasicategory := quasicategory_of_innerFibration p'
  let changeA := corepresentingLeftFibrationMap i (x := xA) (c := cA) rfl rfl
  let changeB := corepresentingLeftFibrationMap j (x := xB) (c := cB) rfl rfl
  let k := joyalPullbackGap h.toCommSq i j hi hj
  let changeP := corepresentingLeftFibrationMap k (x := x) (c := c) rfl rfl
  let t := corepresentingLeftFibration_commSq ha hb hp hq ca cb cp cq h.toCommSq
  let sq := CommSq.mk (congrArg Over.Hom.left t.w)
  have fA : (xA ≫ i) ≫ p' = xS := by rw [Category.assoc, hi, hp]
  have fB : (xB ≫ j) ≫ q' = xS := by rw [Category.assoc, hj, hq]
  have dA : (cA ≫ i) ≫ p' = cS := by rw [Category.assoc, hi, cp]
  have dB : (cB ≫ j) ≫ q' = cS := by rw [Category.assoc, hj, cq]
  let left := corepresentingLeftFibrationMap p' fA dA
  let right := corepresentingLeftFibrationMap q' fB dB
  have eA : changeA.left ≫ left.left = (corepresentingLeftFibrationMap p hp cp).left :=
    congrArg Over.Hom.left (corepresentingLeftFibrationMap_comp hi rfl fA hp rfl dA cp)
  have eB : changeB.left ≫ right.left = (corepresentingLeftFibrationMap q hq cq).left :=
    congrArg Over.Hom.left (corepresentingLeftFibrationMap_comp hj rfl fB hq rfl dB cq)
  let : (HigherToposTheory.corepresentingLeftFibration (xB ≫ j) (cB ≫ j)).left.Quasicategory :=
    quasicategory_corepresentingLeftFibration _ _
  refine ⟨sq, _, _, inferInstance, left.left, right.left, changeA.left, changeB.left, eA, eB,
    categoricalFibrations_corepresentingLeftFibrationMap hp' fA dA,
    categoricalEquivalences_corepresentingLeftFibrationMap ei rfl rfl,
    categoricalEquivalences_corepresentingLeftFibrationMap ej rfl rfl, ?_⟩
  have hx1 : (x ≫ k) ≫ pullback.fst p' q' = xA ≫ i := by
    rw [Category.assoc, joyalPullbackGap_fst, ← Category.assoc, ha]
  have hx2 : (x ≫ k) ≫ pullback.snd p' q' = xB ≫ j := by
    rw [Category.assoc, joyalPullbackGap_snd, ← Category.assoc, hb]
  have hc1 : (c ≫ k) ≫ pullback.fst p' q' = cA ≫ i := by
    rw [Category.assoc, joyalPullbackGap_fst, ← Category.assoc, ca]
  have hc2 : (c ≫ k) ≫ pullback.snd p' q' = cB ≫ j := by
    rw [Category.assoc, joyalPullbackGap_snd, ← Category.assoc, cb]
  let strict := corepresentingLeftFibration_isPullback hx1 hx2 fA fB hc1 hc2 dA dB
    (IsPullback.of_hasPullback p' q')
  let : InnerFibration (pullback.snd p' q') := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.pullback_snd _ _ hp'))).1
  let : (pullback p' q').Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  have hk : joyalPullbackGap sq changeA.left changeB.left eA eB =
      changeP.left ≫ strict.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, strict.isoPullback_hom_fst]
      exact (congrArg Over.Hom.left
        ((corepresentingLeftFibrationMap_comp (joyalPullbackGap_fst h.toCommSq i j hi hj)
          rfl hx1 (by rw [← Category.assoc, ha]) rfl hc1 (by rw [← Category.assoc, ca])).trans
          (corepresentingLeftFibrationMap_comp rfl ha rfl (by rw [← Category.assoc, ha])
            ca rfl (by rw [← Category.assoc, ca])).symm)).symm
    · rw [joyalPullbackGap_snd, Category.assoc, strict.isoPullback_hom_snd]
      exact (congrArg Over.Hom.left
        ((corepresentingLeftFibrationMap_comp (joyalPullbackGap_snd h.toCommSq i j hi hj)
          rfl hx2 (by rw [← Category.assoc, hb]) rfl hc2 (by rw [← Category.assoc, cb])).trans
          (corepresentingLeftFibrationMap_comp rfl hb rfl (by rw [← Category.assoc, hb])
            cb rfl (by rw [← Category.assoc, cb])).symm)).symm
  rw [hk]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_corepresentingLeftFibrationMap egap rfl rfl)
    (categoricalEquivalences.of_isIso _)

end MappingSquare

section CorepresentingConeComparison

variable {K C D : SSet.{u}}

/-- The inclusion of the total space over the diagram into the total space
over the original cone of the corepresenting left fibration. -/
def corepresentingConeComparison (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) :
    (Over.map (simplicialRightConeDiagram.app K)).obj
      ((Over.pullback (simplicialRightConeDiagram.app K)).obj (corepresentingLeftFibration x c))
        ⟶ corepresentingLeftFibration x c :=
  (Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app
    (corepresentingLeftFibration x c)

/-- The colimit comparison retains the actual map induced by postcomposition
of the point and of the cone. -/
theorem corepresentingConeComparison_naturality (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : simplicialRightCone K ⟶ C} {d : simplicialRightCone K ⟶ D}
    (hx : x ≫ f = y) (hc : c ≫ f = d) :
    ((Over.pullback (simplicialRightConeDiagram.app K)).map
        (corepresentingLeftFibrationMap f hx hc)).left ≫ (corepresentingConeComparison y d).left =
      (corepresentingConeComparison x c).left ≫ (corepresentingLeftFibrationMap f hx hc).left :=
  congrArg Over.Hom.left ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.naturality _)

/-- Cofinal reindexing preserves and detects the geometric test on the same
corepresenting cone. Both maps in the reindexing square are induced by
restriction of the actual point undercategory. -/
theorem geometric_corepresentingConeComparison_iff_cofinal_restriction
    {L : SSet.{u}} [C.Quasicategory] {i : L ⟶ K} (hi : IsCofinal i)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left ↔
      simplicialGeometricWeakEquivalences
        (corepresentingConeComparison x (simplicialRightConeFunctor.map i ≫ c)).left := by
  let p := simplicialUndercategoryProjection x
  let r := simplicialRightConeFunctor.map i
  let a₀ := simplicialRightConeDiagram.app L
  let b₀ := simplicialRightConeDiagram.app K
  let F := Over.pullback p
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have mapWeak {U V : Over C} (f : U ⟶ V) (hf : IsCofinal f.left) : W (F.map f).left := by
    have hproj := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst V.hom p
      ((isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection x))
    exact simplicialGeometricWeakEquivalences_of_isCofinal
      (hf.of_isPullback_isSmooth (isPullback_overPullbackMap p f).flip
        (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj)))
  have h : i ≫ b₀ = a₀ ≫ r := simplicialRightConeDiagram.naturality i
  let top : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk (r ≫ c) := Over.homMk a₀ rfl
  let bottom : Over.mk (b₀ ≫ c) ⟶ Over.mk c := Over.homMk b₀ rfl
  let left : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk (b₀ ≫ c) :=
    Over.homMk i ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) h).trans (Category.assoc _ _ _)))
  let right : Over.mk (r ≫ c) ⟶ Over.mk c := Over.homMk r rfl
  have hs : left ≫ bottom = top ≫ right := Over.OverMorphism.ext h
  have hF := congrArg (fun (f : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk c) ↦ (F.map f).left) hs
  simp only [F.map_comp, Over.comp_left] at hF
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p c)
    (simplicialRightConeDiagram.app K)) ↔ simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p (r ≫ c)) (simplicialRightConeDiagram.app L))
  rw [geometric_rightConePullbackBaseInclusion_iff p c,
    geometric_rightConePullbackBaseInclusion_iff p (r ≫ c)]
  change W (F.map bottom).left ↔ W (F.map top).left
  calc
    _ ↔ W ((F.map left).left ≫ (F.map bottom).left) :=
      (W.precomp_iff _ _ (mapWeak left hi)).symm
    _ ↔ W ((F.map top).left ≫ (F.map right).left) := by rw [hF]
    _ ↔ _ := W.postcomp_iff _ _ (mapWeak right (isCofinal_simplicialRightCone_map i))

end CorepresentingConeComparison

/-- The geometric test on the actual corepresenting left fibration agrees
with the colimit test for a space-valued cone classifying that fibration. -/
theorem isColimitDiagram_iff_geometric_corepresentingConeComparison
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (x : (Δ[0] : SSet.{u + 1}) ⟶ C) (c : simplicialRightCone K ⟶ C)
    (d : simplicialRightCone K ⟶ spaces.{u})
    (hd : LeftFibrationCovariantZigzag (corepresentingLeftFibration x c)
      (Over.mk (pullback.snd pointedSpacesProjection d))) :
    IsColimitDiagram d ↔ simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let E := corepresentingLeftFibration x c
  have hE := (isLeftFibration_iff_leftFibrations E.hom).1
    (isLeftFibration_corepresentingLeftFibration x c)
  exact (classifiedLeftFibrationColimitConditions_tfae d E.hom hE hd).out 1 3

section ProjectiveComparison

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
attribute [local instance] simplicialGeometricModelCategory

private theorem kanWeakEquivalence_of_categoricalEquivalences {U V : SSet.{u}}
    {f : U ⟶ V} (h : categoricalEquivalences f) : WeakEquivalence f :=
  (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences h))

private theorem categoricalEquivalences_of_kanWeakEquivalence {U V : SSet.{u}}
    [U.KanComplex] [V.KanComplex] {f : U ⟶ V} [WeakEquivalence f] : categoricalEquivalences f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        ((weakEquivalence_iff f).1 inferInstance)))

private theorem categoricalFibrations_of_kanFibration {U V : SSet.{u}}
    (f : U ⟶ V) [Fibration f] : categoricalFibrations f := by
  intro W Z i hi
  let : Mono i := hi.1
  let : WeakEquivalence i := kanWeakEquivalence_of_categoricalEquivalences hi.2
  let : Cofibration i := (cofibration_iff _).2 hi.1
  infer_instance

/-- On Kan complexes the original Joyal homotopy pullback square is a
Kan–Quillen homotopy pullback, with the same legs and common base. -/
theorem IsJoyalHomotopyCartesian.isKanHomotopyPullback
    [A.KanComplex] [B.KanComplex] [S.KanComplex] (h : IsJoyalHomotopyCartesian a b p q) :
    IsHomotopyPullback h.toCommSq := by
  let L := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) p
  let R := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) q
  let : Fibration L.p := (fibration_iff _).2 L.hp
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : L.Z.KanComplex := isFibrant_of_fibration L.p
  let : R.Z.KanComplex := isFibrant_of_fibration R.p
  let : WeakEquivalence L.i := ((mem_trivialCofibrations_iff _).1 L.hi).2
  let : WeakEquivalence R.i := ((mem_trivialCofibrations_iff _).1 R.hi).2
  let E : FibrantCospanResolution p q :=
    { base := S
      left := L.Z
      right := R.Z
      f := L.p
      g := R.p
      k := 𝟙 S
      i := L.i
      j := R.i
      i_f := L.fac.trans (Category.comp_id _).symm
      j_g := R.fac.trans (Category.comp_id _).symm
      fibrant_base := inferInstance
      fibration_f := inferInstance
      fibration_g := inferInstance
      weakEquivalence_k := inferInstance
      weakEquivalence_i := inferInstance
      weakEquivalence_j := inferInstance }
  have hgap : E.comparison h.toCommSq = joyalPullbackGap h.toCommSq L.i R.i L.fac R.fac := by
    apply pullback.hom_ext
    · exact (E.comparison_fst _).trans (joyalPullbackGap_fst _ _ _ _ _).symm
    · exact (E.comparison_snd _).trans (joyalPullbackGap_snd _ _ _ _ _).symm
  refine (isHomotopyPullback_iff h.toCommSq E).2 ?_
  rw [hgap]
  apply kanWeakEquivalence_of_categoricalEquivalences
  exact (isJoyalHomotopyCartesian_iff_of_fibrantCospan h.toCommSq L.i R.i L.fac R.fac
    (categoricalFibrations_of_kanFibration L.p)
    categoricalEquivalences_of_kanWeakEquivalence categoricalEquivalences_of_kanWeakEquivalence).1 h

/-- At each vertex of the given diagram, the four literal mapping-space
maps form a Kan–Quillen homotopy pullback. Restricting the cone here means
precomposition with its vertex map. -/
theorem IsJoyalHomotopyCartesian.corepresentingLeftFibrationAtVertex
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q)
    (x : (Δ[0] : SSet.{u}) ⟶ P) {T : SSet.{u}} (c : T ⟶ P) (t : Δ[0] ⟶ T) :
    IsHomotopyPullback (CommSq.mk (congrArg Over.Hom.left
      (corepresentingLeftFibration_commSq (x := x) (c := t ≫ c) rfl rfl
        (by simp only [Category.assoc, h.w]) rfl rfl rfl
        (by simp only [Category.assoc, h.w]) rfl h.toCommSq).w)) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have kan {D : SSet.{u}} [D.Quasicategory] (a₀ b₀ : (Δ[0] : SSet.{u}) ⟶ D) :
      (HigherToposTheory.corepresentingLeftFibration a₀ b₀).left.KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection a₀)) b₀
  let : (HigherToposTheory.corepresentingLeftFibration (x ≫ a) ((t ≫ c) ≫ a)).left.KanComplex := kan _ _
  let : (HigherToposTheory.corepresentingLeftFibration (x ≫ b) ((t ≫ c) ≫ b)).left.KanComplex := kan _ _
  let : (HigherToposTheory.corepresentingLeftFibration ((x ≫ b) ≫ q) (((t ≫ c) ≫ b) ≫ q)).left.KanComplex :=
    kan _ _
  exact (h.corepresentingLeftFibration (x := x) (c := t ≫ c) rfl rfl
    (by simp only [Category.assoc, h.w]) rfl rfl rfl (by simp only [Category.assoc, h.w])
    rfl).isKanHomotopyPullback

variable {I : Type u} [SmallCategory I]
  {F G H L : I ⥤ SSet.{u}} {f : F ⟶ G} {g : F ⟶ H} {p₀ : G ⟶ L} {q₀ : H ⟶ L}

/-- Objectwise Kan–Quillen tests on the given legs give the projective
Kan–Quillen test on the same square of strict diagrams. -/
theorem isProjectiveKanQuillenHomotopyPullback_of_objectwise
    (sq : CommSq f g p₀ q₀)
    (h : ∀ i : I, IsHomotopyPullback (sq.map ((evaluation I SSet.{u}).obj i))) :
    IsProjectiveKanQuillenHomotopyPullback sq := by
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne p₀ q₀
  apply (isProjectiveKanQuillenHomotopyPullback_iff sq).2
  apply (isProjectiveKanHomotopyPullback_iff_gap sq D).2
  intro i
  let R : FibrantCospanResolution (p₀.app i) (q₀.app i) :=
    { base := D.base.obj i
      left := D.left.obj i
      right := D.right.obj i
      f := D.leftLeg.app i
      g := D.rightLeg.app i
      k := D.baseUnit.app i
      i := D.leftUnit.app i
      j := D.rightUnit.app i
      i_f := NatTrans.congr_app D.left_comm i
      j_g := NatTrans.congr_app D.right_comm i
      fibrant_base := D.kan_base i
      fibration_f := D.fibration_left i
      fibration_g := D.fibration_right i
      weakEquivalence_k := (weakEquivalence_iff _).2 (D.weak_base i)
      weakEquivalence_i := (weakEquivalence_iff _).2 (D.weak_left i)
      weakEquivalence_j := (weakEquivalence_iff _).2 (D.weak_right i) }
  let ev := (evaluation I SSet.{u}).obj i
  let e := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
  have eq : (D.gap sq).app i ≫ e.isoPullback.hom = R.comparison (sq.map ev) := by
    apply pullback.hom_ext
    · rw [Category.assoc, e.isoPullback_hom_fst]
      exact (NatTrans.congr_app (pullback.lift_fst _ _ _) i).trans
        (R.comparison_fst (sq.map ev)).symm
    · rw [Category.assoc, e.isoPullback_hom_snd]
      exact (NatTrans.congr_app (pullback.lift_snd _ _ _) i).trans
        (R.comparison_snd (sq.map ev)).symm
  have hw := (isHomotopyPullback_iff (sq.map ev) R).1 (h i)
  have hcomp : WeakEquivalence ((D.gap sq).app i ≫ e.isoPullback.hom) := eq ▸ hw
  have hgap : WeakEquivalence ((D.gap sq).app i) :=
    weakEquivalence_of_postcomp ((D.gap sq).app i) e.isoPullback.hom
  exact (weakEquivalence_iff _).1 hgap

end ProjectiveComparison

end OriginalComparisons

end HigherToposTheory
end

public noncomputable section

namespace HigherToposTheory

open CategoryTheory Limits MorphismProperty SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)
open scoped Simplicial SSet.modelCategoryQuillen
set_option autoImplicit false

universe u v
attribute [local instance] simplicialGeometricModelCategory

namespace CorepresentingStages

variable {J : Type u} [PartialOrder J]

abbrev lowerIncl (j : J) : Set.Iic j ⥤ J :=
  (show Monotone (fun k : Set.Iic j ↦ k.val) from fun _ _ h ↦ h).functor

abbrev lowerMap {i j : J} (f : i ⟶ j) : Set.Iic i ⥤ Set.Iic j :=
  (show Monotone (fun k : Set.Iic i ↦ (⟨k.val, k.property.trans (leOfHom f)⟩ : Set.Iic j))
    from fun _ _ h ↦ h).functor

abbrev lowerStage (j : J) : Over (nerve J) :=
  Over.mk (nerveMap (lowerIncl j))

abbrev lowerStages (J : Type u) [PartialOrder J] : J ⥤ Over (nerve J) where
  obj := lowerStage
  map f := Over.homMk (nerveMap (lowerMap f)) rfl
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

private def lowerCocone (J : Type u) [PartialOrder J] : Cocone (lowerStages J) where
  pt := Over.mk (𝟙 (nerve J))
  ι :=
    { app j := Over.homMk (nerveMap (lowerIncl j)) (Category.comp_id _)
      naturality i j f := by
        apply Over.OverMorphism.ext
        change nerveMap (lowerMap f) ≫ nerveMap (lowerIncl j) = nerveMap (lowerIncl i) ≫ 𝟙 _
        rw [Category.comp_id]
        rfl }

private def lowerIsColimit [CategoryTheory.IsFiltered J] : IsColimit (lowerCocone J) := by
  apply isColimitOfReflects (Over.forget _)
  apply evaluationJointlyReflectsColimits
  intro n
  apply Types.FilteredColimit.isColimitOf'
  · intro σ
    let top := Fin.last n.unop.len
    let τ : (nerve (Set.Iic (σ.obj top))).obj n :=
      (show Monotone (fun k : Fin (n.unop.len + 1) ↦
        (⟨σ.obj k, leOfHom (σ.map (homOfLE (Fin.le_last k)))⟩ : Set.Iic (σ.obj top)))
        from fun _ _ h ↦ leOfHom (σ.map (homOfLE h))).functor
    refine ⟨σ.obj top, τ, ?_⟩
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
  · intro i σ τ eq
    refine ⟨i, 𝟙 i, ?_⟩
    simp only [CategoryTheory.Functor.map_id, CategoryTheory.types_id_apply]
    let k := LeanFormalizations.Quasicategories.nerveSubsetInclusion (Set.Iic i)
    have hi : Mono (k.app n) := (NatTrans.mono_iff_mono_app k).1 (by dsimp [k]; infer_instance) n
    exact (mono_iff_injective (k.app n)).1 hi eq

variable {T : SSet.{u}} (r : nerve J ⟶ T)

private abbrev stageCocone : Cocone (lowerStages J ⋙ Over.map r) where
  pt := Over.mk r
  ι :=
    { app j := Over.homMk (nerveMap (lowerIncl j)) rfl
      naturality i j f := by
        apply Over.OverMorphism.ext
        change nerveMap (lowerMap f) ≫ nerveMap (lowerIncl j) = nerveMap (lowerIncl i) ≫ 𝟙 _
        rw [Category.comp_id]
        rfl }

private def stageIsColimit [CategoryTheory.IsFiltered J] : IsColimit (stageCocone r) := by
  refine (isColimitOfPreserves (Over.map r) (lowerIsColimit (J := J))).ofIsoColimit ?_
  refine Cocone.ext (Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ r = 𝟙 _ ≫ r
    rfl)) (fun j ↦ ?_)
  apply Over.OverMorphism.ext
  change nerveMap (lowerIncl j) ≫ 𝟙 _ = nerveMap (lowerIncl j)
  exact Category.comp_id _

abbrev stages : WithTerminal J ⥤ Over T :=
  WithTerminal.lift (lowerStages J ⋙ Over.map r)
    (Z := Over.mk (𝟙 T))
    (fun j ↦ Over.homMk (nerveMap (lowerIncl j) ≫ r) (Category.comp_id _))
    (fun i j f ↦ by
      apply Over.OverMorphism.ext
      change nerveMap (lowerMap f) ≫ (nerveMap (lowerIncl j) ≫ r) =
        nerveMap (lowerIncl i) ≫ r
      rw [← Category.assoc]
      rfl)

/-- A strict diagram from the total spaces of the restrictions to the principal
lower ideals. At the added terminal object it uses the entire original cone. -/
abbrev strictCone (E : Over T) : WithTerminal J ⥤ SSet.{u} :=
  stages r ⋙ Over.pullback E.hom ⋙ Over.forget E.left

private abbrev stageTotal (U E : Over T) : SSet.{u} := pullback U.hom E.hom

private def stageMap (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageTotal U E ⟶ stageTotal U E' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by simp only [Category.assoc, CategoryTheory.Over.w, pullback.condition])

@[reassoc (attr := simp)]
private theorem stageMap_fst (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageMap U f ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem stageMap_snd (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageMap U f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f.left := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
private theorem baseMap_fst (E : Over T) {U V : Over T} (f : U ⟶ V) :
    ((Over.pullback E.hom).map f).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem baseMap_snd (E : Over T) {U V : Over T} (f : U ⟶ V) :
    ((Over.pullback E.hom).map f).left ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _

/-- Postcomposition on each stage is the pullback of the specified map over
the original cone. -/
def strictConeMap {E E' : Over T} (f : E ⟶ E') : strictCone r E ⟶ strictCone r E' where
  app j := stageMap ((stages r).obj j) f
  naturality i j g := by
    change ((Over.pullback E.hom).map ((stages r).map g)).left ≫ _ =
      _ ≫ ((Over.pullback E'.hom).map ((stages r).map g)).left
    apply pullback.hom_ext <;> simp

private theorem strictConeMap_comp {E E' E'' : Over T} (f : E ⟶ E') (g : E' ⟶ E'') :
    strictConeMap r (f ≫ g) = strictConeMap r f ≫ strictConeMap r g := by
  ext j : 2
  apply pullback.hom_ext
  · change stageMap _ (f ≫ g) ≫ pullback.fst _ _ = (stageMap _ f ≫ stageMap _ g) ≫ _
    simp
  · change stageMap _ (f ≫ g) ≫ pullback.snd _ _ = (stageMap _ f ≫ stageMap _ g) ≫ _
    simp

variable [CategoryTheory.IsFiltered J]

private abbrev stagePullback (E : Over T) :=
  Over.pullback E.hom ⋙ Over.forget E.left

private def stageTotalCocone (E : Over T) : Cocone (WithTerminal.incl ⋙ strictCone r E) :=
  (stagePullback E).mapCocone (stageCocone r)

private def stageTotalIsColimit (E : Over T) : IsColimit (stageTotalCocone r E) := by
  let : (Over.pullback E.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint E.hom
  exact isColimitOfPreserves (stagePullback E) (stageIsColimit r)

/-- The colimit of the stages over the original diagram is its actual
base restriction. -/
def base (E : Over T) :
    colimit (WithTerminal.incl ⋙ strictCone r E) ≅ pullback E.hom r :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (stageTotalIsColimit r E) ≪≫ pullbackSymmetry r E.hom

@[reassoc]
private theorem base_ι (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom =
      ((Over.pullback E.hom).map ((stageCocone r).ι.app j)).left ≫
        (pullbackSymmetry r E.hom).hom :=
  (colimit.isColimit (WithTerminal.incl ⋙ strictCone r E)).comp_coconePointUniqueUpToIso_hom_assoc
    (stageTotalIsColimit r E) j _

@[reassoc]
private theorem base_ι_fst (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom ≫
      pullback.fst E.hom r = pullback.snd (nerveMap (lowerIncl j) ≫ r) E.hom := by
  rw [base_ι_assoc r E j, pullbackSymmetry_hom_comp_fst]
  exact pullback.lift_snd _ _ _

@[reassoc]
private theorem base_ι_snd (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom ≫
      pullback.snd E.hom r = pullback.fst (nerveMap (lowerIncl j) ≫ r) E.hom ≫
        nerveMap (lowerIncl j) := by
  rw [base_ι_assoc r E j, pullbackSymmetry_hom_comp_snd]
  exact pullback.lift_fst _ _ _

/-- The stage at the new terminal object is isomorphic to the total space of
the original fibration. -/
abbrev apex (E : Over T) : (strictCone r E).obj WithTerminal.star ≅ E.left :=
  let : IsIso (pullback.snd (𝟙 T) E.hom) :=
    (IsPullback.of_hasPullback (𝟙 T) E.hom).isIso_snd_of_isIso
  @asIso _ _ _ _ (pullback.snd (𝟙 T) E.hom) this

/-- The two isomorphisms identify the strict colimit map with the actual
base-to-cone map, including its direction and both endpoints. -/
theorem comparison (E : Over T) :
    withTerminalComparison (strictCone r E) ≫ (apex r E).hom =
      (base r E).hom ≫ pullback.fst E.hom r := by
  apply colimit.hom_ext
  intro j
  rw [ι_withTerminalComparison_assoc, base_ι_fst r E j]
  exact pullback.lift_snd _ _ _

omit [CategoryTheory.IsFiltered J] in
@[reassoc (attr := simp)]
private theorem restrictMap_fst {E E' : Over T} (f : E ⟶ E') :
    ((Over.pullback r).map f).left ≫ pullback.fst E'.hom r =
      pullback.fst E.hom r ≫ f.left := pullback.lift_fst _ _ _

omit [CategoryTheory.IsFiltered J] in
@[reassoc (attr := simp)]
private theorem restrictMap_snd {E E' : Over T} (f : E ⟶ E') :
    ((Over.pullback r).map f).left ≫ pullback.snd E'.hom r =
      pullback.snd E.hom r := pullback.lift_snd _ _ _

/-- Both identifications are natural in the specified map of original left
fibrations. -/
theorem comparison_naturality {E E' : Over T} (f : E ⟶ E') :
    colimMap (Functor.whiskerLeft WithTerminal.incl (strictConeMap r f)) ≫ (base r E').hom =
      (base r E).hom ≫ ((Over.pullback r).map f).left ∧
    (strictConeMap r f).app WithTerminal.star ≫ (apex r E').hom =
      (apex r E).hom ≫ f.left := by
  constructor
  · apply colimit.hom_ext
    intro j
    rw [ι_colimMap_assoc]
    apply pullback.hom_ext
    · simp only [Category.assoc, restrictMap_fst, base_ι_fst_assoc r E j, base_ι_fst r E' j]
      exact stageMap_snd ((stages r).obj (WithTerminal.of j)) f
    · simp only [Category.assoc, restrictMap_snd, base_ι_snd r E j, base_ι_snd r E' j]
      exact stageMap_fst_assoc ((stages r).obj (WithTerminal.of j)) f _
  · exact stageMap_snd ((stages r).obj WithTerminal.star) f

/-- The projective test computes the geometric weak equivalence on the same
base-to-cone inclusion. -/
theorem isProjectiveKanHomotopyColimit_iff_baseInclusion (E : Over T) :
    IsProjectiveKanHomotopyColimit (strictCone r E) ↔
      simplicialGeometricWeakEquivalences (pullback.fst E.hom r) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [isProjectiveKanHomotopyColimit_iff]
  change W _ ↔ W _
  rw [← W.postcomp_iff _ _ (W.of_isIso (apex r E).hom), comparison]
  exact W.precomp_iff _ _ (W.of_isIso (base r E).hom)

section FiberComparison

variable {C D : SSet.{u}}

private def restrictFiber (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    (corepresentingLeftFibration x (t ≫ c)).left ⟶ (corepresentingLeftFibration x c).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t) (by
    rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
private theorem restrictFiber_fst (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    restrictFiber x c t ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem restrictFiber_snd (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    restrictFiber x c t ≫ (corepresentingLeftFibration x c).hom =
      (corepresentingLeftFibration x (t ≫ c)).hom ≫ t := pullback.lift_snd _ _ _

private theorem fiberIsPullback (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    IsPullback (corepresentingLeftFibration x (t ≫ c)).hom (restrictFiber x c t)
      t (corepresentingLeftFibration x c).hom := by
  apply IsPullback.of_bot _ (restrictFiber_snd x c t).symm
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).flip
  rw [restrictFiber_fst]
  exact (IsPullback.of_hasPullback _ _).flip

/-- The original fiber maps to the stage along an actual vertex of that
stage. Its projections are the vertex and the restriction map to the
original total space. -/
private def fiberToStage (U : Over T) (v₀ : (Δ[0] : SSet.{u}) ⟶ U.left)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    (corepresentingLeftFibration x ((v₀ ≫ U.hom) ≫ c)).left ⟶
      stageTotal U (corepresentingLeftFibration x c) :=
  pullback.lift ((corepresentingLeftFibration x ((v₀ ≫ U.hom) ≫ c)).hom ≫ v₀)
    (restrictFiber x c (v₀ ≫ U.hom))
    ((Category.assoc _ v₀ U.hom).trans (restrictFiber_snd x c (v₀ ≫ U.hom)).symm)

private theorem fiberToStage_weak [C.Quasicategory]
    (U : Over T) (v₀ : (Δ[0] : SSet.{u}) ⟶ U.left)
    (hv₀ : IsCofinal v₀) (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    simplicialGeometricWeakEquivalences (fiberToStage U v₀ x c) := by
  let E := corepresentingLeftFibration x c
  let i : Over.mk (v₀ ≫ U.hom) ⟶ U := Over.homMk v₀ rfl
  have hE := (isLeftFibration_iff_leftFibrations E.hom).1
    (isLeftFibration_corepresentingLeftFibration x c)
  have hproj := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst U.hom E.hom hE
  have h := hv₀.of_isPullback_isSmooth (isPullback_overPullbackMap E.hom i).flip
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj))
  have heq : fiberToStage U v₀ x c =
      (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback.hom ≫
        ((Over.pullback E.hom).map i).left := by
    let e := (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback
    apply pullback.hom_ext
    · calc
        _ = (corepresentingLeftFibration x ((v₀ ≫ U.hom) ≫ c)).hom ≫ v₀ :=
          pullback.lift_fst _ _ _
        _ = (e.hom ≫ pullback.fst _ _) ≫ i.left :=
          congrArg (· ≫ v₀) (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback_hom_fst.symm
        _ = _ := by
          simp only [Category.assoc]
          congr 1
          exact (pullback.lift_fst _ _ _).symm
    · calc
        _ = restrictFiber x c (v₀ ≫ U.hom) := pullback.lift_snd _ _ _
        _ = e.hom ≫ pullback.snd _ _ :=
          (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback_hom_snd.symm
        _ = _ := by
          simp only [Category.assoc]
          congr 1
          exact (pullback.lift_snd _ _ _).symm
  rw [heq]
  apply simplicialGeometricWeakEquivalences_of_isCofinal
  exact (isCofinal_of_isIso _).comp h

private theorem restrictFiber_naturality
    (t : (Δ[0] : SSet.{u}) ⟶ T) (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx (by rw [Category.assoc, hc] :
      (t ≫ c) ≫ f = t ≫ d)).left ≫ restrictFiber y d t =
      restrictFiber x c t ≫ (corepresentingLeftFibrationMap f hx hc).left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, restrictFiber_fst, restrictFiber_fst_assoc,
      corepresentingLeftFibrationMap_fst]
  · change _ ≫ _ ≫ (corepresentingLeftFibration y d).hom =
      _ ≫ _ ≫ (corepresentingLeftFibration y d).hom
    simp only [restrictFiber_snd, corepresentingLeftFibrationMap_snd,
      corepresentingLeftFibrationMap_snd_assoc]

/-- The fiber-to-stage comparison commutes with the actual map induced by
postcomposition. -/
private theorem fiberToStage_naturality
    (U : Over T) (v₀ : (Δ[0] : SSet.{u}) ⟶ U.left) (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx (by rw [Category.assoc, hc] :
      ((v₀ ≫ U.hom) ≫ c) ≫ f = (v₀ ≫ U.hom) ≫ d)).left ≫ fiberToStage U v₀ y d =
      fiberToStage U v₀ x c ≫ stageMap U (corepresentingLeftFibrationMap f hx hc) := by
  apply pullback.hom_ext
  · simp only [fiberToStage, Category.assoc, pullback.lift_fst, stageMap_fst,
      corepresentingLeftFibrationMap_snd_assoc]
  · simpa only [fiberToStage, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, stageMap_snd] using
        restrictFiber_naturality (v₀ ≫ U.hom) f hx hc

end FiberComparison

omit [CategoryTheory.IsFiltered J] in
/-- The exact four stage maps form a strict commutative square. -/
theorem strictConeSquare {E₀ E₁ E₂ E₃ : Over T}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : CommSq a b p q) :
    CommSq (strictConeMap r a) (strictConeMap r b) (strictConeMap r p) (strictConeMap r q) :=
  ⟨by rw [← strictConeMap_comp, ← strictConeMap_comp, sq.w]⟩

private theorem isHomotopyPullback_of_weakComparison
    {P A B S P' A' B' S' : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    {a' : P' ⟶ A'} {b' : P' ⟶ B'} {p' : A' ⟶ S'} {q' : B' ⟶ S'}
    {iP : P ⟶ P'} {iA : A ⟶ A'} {iB : B ⟶ B'} {iS : S ⟶ S'}
    (sq : CommSq a b p q) (sq' : CommSq a' b' p' q')
    (ea : a ≫ iA = iP ≫ a') (eb : b ≫ iB = iP ≫ b')
    (ep : p ≫ iS = iA ≫ p') (eq : q ≫ iS = iB ≫ q')
    (hP : simplicialGeometricWeakEquivalences iP) (hA : simplicialGeometricWeakEquivalences iA)
    (hB : simplicialGeometricWeakEquivalences iB) (hS : simplicialGeometricWeakEquivalences iS)
    (h : IsHomotopyPullback sq) : IsHomotopyPullback sq' := by
  let R := FibrantCospanResolution.ofCospan p' q'
  let R₀ : FibrantCospanResolution p q :=
    { base := R.base
      left := R.left
      right := R.right
      f := R.f
      g := R.g
      k := iS ≫ R.k
      i := iA ≫ R.i
      j := iB ≫ R.j
      i_f := by rw [Category.assoc, R.i_f, ← Category.assoc, ← ep, Category.assoc]
      j_g := by rw [Category.assoc, R.j_g, ← Category.assoc, ← eq, Category.assoc]
      fibrant_base := R.fibrant_base
      fibration_f := R.fibration_f
      fibration_g := R.fibration_g
      weakEquivalence_k := by
        let := R.weakEquivalence_k
        let : WeakEquivalence iS := (weakEquivalence_iff _).2 hS
        infer_instance
      weakEquivalence_i := by
        let := R.weakEquivalence_i
        let : WeakEquivalence iA := (weakEquivalence_iff _).2 hA
        infer_instance
      weakEquivalence_j := by
        let := R.weakEquivalence_j
        let : WeakEquivalence iB := (weakEquivalence_iff _).2 hB
        infer_instance }
  have e : iP ≫ R.comparison sq' = R₀.comparison sq := by
    apply pullback.hom_ext
    · change (iP ≫ R.comparison sq') ≫ pullback.fst R.f R.g =
        R₀.comparison sq ≫ pullback.fst R₀.f R₀.g
      rw [Category.assoc, R.comparison_fst, R₀.comparison_fst]
      simpa only [R₀, Category.assoc] using (ea =≫ R.i).symm
    · change (iP ≫ R.comparison sq') ≫ pullback.snd R.f R.g =
        R₀.comparison sq ≫ pullback.snd R₀.f R₀.g
      rw [Category.assoc, R.comparison_snd, R₀.comparison_snd]
      simpa only [R₀, Category.assoc] using (eb =≫ R.j).symm
  let : WeakEquivalence iP := (weakEquivalence_iff _).2 hP
  let : WeakEquivalence (iP ≫ R.comparison sq') := e ▸ (isHomotopyPullback_iff sq R₀).1 h
  exact (isHomotopyPullback_iff sq' R).2 (weakEquivalence_of_precomp iP _)

abbrev coneBase (J : Type u) [PartialOrder J] :=
  simplicialRightConeDiagram.app (nerve J)

private def stageVertex (j : WithTerminal J) :
    (Δ[0] : SSet.{u}) ⟶ ((stages (coneBase J)).obj j).left :=
  match j with
  | .of i => SSet.const (nerveEquiv.symm (⊤ : Set.Iic i))
  | .star => simplicialRightConePoint.app (nerve J)

omit [CategoryTheory.IsFiltered J] in
private theorem stageVertex_cofinal (j : WithTerminal J) :
    IsCofinal (stageVertex j) := by
  cases j with
  | of i =>
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal (⊤ : Set.Iic i)).2
        ⟨Limits.isTerminalTop⟩).rightAnodyneExtensions_point)
  | star =>
    let e := OrdinaryRightCone.nerveIso J
    rw [show stageVertex (WithTerminal.star (C := J)) =
      SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex J)) ≫ e.hom from
      (OrdinaryRightCone.nerveIso_hom_apex J).symm]
    apply IsCofinal.comp _ (isCofinal_of_isIso e.hom)
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal (OrdinaryRightCone.apex J)).2
        ⟨OrdinaryRightCone.apexIsTerminal J⟩).rightAnodyneExtensions_point)

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}

/-- The strict common square is obtained by applying the stage construction
to the indicated original square of left fibrations. -/
abbrev corepresentingSquare (sq : CommSq a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) :=
  strictConeSquare (coneBase J)
    (corepresentingLeftFibration_commSq (x := x) (c := c) rfl rfl
      (by simp only [Category.assoc, sq.w]) rfl rfl rfl
      (by simp only [Category.assoc, sq.w]) rfl sq)

set_option maxHeartbeats 1000000 in
omit [CategoryTheory.IsFiltered J] in
/-- Each stage square is a Kan–Quillen homotopy pullback, by comparison
with the four original mapping spaces at the terminal vertex of that stage. -/
theorem corepresentingSquare_objectwise
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) (j : WithTerminal J) :
    IsHomotopyPullback ((corepresentingSquare h.toCommSq x c).map
      ((evaluation (WithTerminal J) SSet.{u}).obj j)) := by
  let U := (stages (coneBase J)).obj j
  let v₀ := stageVertex j
  let t := v₀ ≫ U.hom
  have hweak {C : SSet.{u}} [C.Quasicategory] (y : (Δ[0] : SSet.{u}) ⟶ C)
      (d : simplicialRightCone (nerve J) ⟶ C) :=
    fiberToStage_weak U v₀ (stageVertex_cofinal j) y d
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have kan {C : SSet.{u}} [C.Quasicategory] (y z : (Δ[0] : SSet.{u}) ⟶ C) :
      (corepresentingLeftFibration y z).left.KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection y)) z
  let : (corepresentingLeftFibration (x ≫ a) (t ≫ (c ≫ a))).left.KanComplex := kan _ _
  let : (corepresentingLeftFibration (x ≫ b) (t ≫ (c ≫ b))).left.KanComplex := kan _ _
  let : (corepresentingLeftFibration ((x ≫ b) ≫ q) (t ≫ ((c ≫ b) ≫ q))).left.KanComplex := kan _ _
  let H := h.corepresentingLeftFibration (x := x) (c := t ≫ c)
    (cA := t ≫ (c ≫ a)) (cB := t ≫ (c ≫ b)) (cS := t ≫ ((c ≫ b) ≫ q))
    rfl rfl (by simp only [Category.assoc, h.w]) rfl
    (Category.assoc _ _ _) (Category.assoc _ _ _)
    (by simp only [Category.assoc, h.w]) (Category.assoc _ _ _)
  exact isHomotopyPullback_of_weakComparison H.toCommSq _
    (fiberToStage_naturality U v₀ a (x := x) (c := c) rfl rfl)
    (fiberToStage_naturality U v₀ b (x := x) (c := c) rfl rfl)
    (fiberToStage_naturality U v₀ p (x := x ≫ a) (c := c ≫ a) (y := (x ≫ b) ≫ q)
      (d := (c ≫ b) ≫ q) (by simp only [Category.assoc, h.w]) (by simp only [Category.assoc, h.w]))
    (fiberToStage_naturality U v₀ q (x := x ≫ b) (c := c ≫ b) rfl rfl)
    (hweak x c) (hweak (x ≫ a) (c ≫ a)) (hweak (x ≫ b) (c ≫ b))
    (hweak ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)) H.isKanHomotopyPullback

omit [CategoryTheory.IsFiltered J] in
/-- The actual four stage diagrams have the projective homotopy pullback
property on their original legs. -/
theorem corepresentingSquare_projective
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) :
    IsProjectiveKanQuillenHomotopyPullback (corepresentingSquare h.toCommSq x c) :=
  isProjectiveKanQuillenHomotopyPullback_of_objectwise _
    (corepresentingSquare_objectwise h x c)

section StrictKan

open LeanFormalizations.Quasicategories
  (filteredColimitKanReplacement filteredColimitKanReplacementUnit
   kanComplex_filteredColimitKanReplacement anodyneExtensions_filteredColimitKanReplacementUnit)

/-- A Kan-valued strict model of the stage diagram. The same replacement
functor is applied to all four stage diagrams and all four original maps. -/
abbrev strictKanCone (E : Over T) : WithTerminal J ⥤ SSet.{u} :=
  strictCone r E ⋙ filteredColimitKanReplacement

omit [CategoryTheory.IsFiltered J] in
theorem kanComplex_strictKanCone_obj (E : Over T) (j : WithTerminal J) :
    ((strictKanCone r E).obj j).KanComplex :=
  kanComplex_filteredColimitKanReplacement _

private theorem kanUnit_weak (Z : SSet.{u}) :
    simplicialGeometricWeakEquivalences (filteredColimitKanReplacementUnit.app Z) :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (anodyneExtensions_filteredColimitKanReplacementUnit Z)

/-- The strict comparison of the Kan-valued model agrees with the actual
base inclusion via the natural unit and the stage identifications. -/
theorem strictKanComparison_iff (E : Over T) :
    IsProjectiveKanHomotopyColimit (strictKanCone r E) ↔
      simplicialGeometricWeakEquivalences (pullback.fst E.hom r) :=
  (isProjectiveKanHomotopyColimit_iff _).trans
    ((withTerminalComparison_weakEquivalence_iff
      (Functor.whiskerLeft (strictCone r E) filteredColimitKanReplacementUnit)
      (fun j ↦ kanUnit_weak ((strictCone r E).obj j))).symm.trans
      ((isProjectiveKanHomotopyColimit_iff _).symm.trans
        (isProjectiveKanHomotopyColimit_iff_baseInclusion r E)))

omit [CategoryTheory.IsFiltered J] in
/-- Applying the functorial Kan replacement to the common strict square
gives a single projective homotopy pullback square of Kan-valued diagrams. -/
theorem corepresentingKanSquare_projective
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) :
    IsProjectiveKanQuillenHomotopyPullback ((corepresentingSquare h.toCommSq x c).map
      ((Functor.whiskeringRight (WithTerminal J) SSet.{u} SSet.{u}).obj filteredColimitKanReplacement)) := by
  apply isProjectiveKanQuillenHomotopyPullback_of_objectwise
  intro j
  exact isHomotopyPullback_of_weakComparison _ _
    (filteredColimitKanReplacementUnit.naturality _)
    (filteredColimitKanReplacementUnit.naturality _)
    (filteredColimitKanReplacementUnit.naturality _)
    (filteredColimitKanReplacementUnit.naturality _)
    (kanUnit_weak _) (kanUnit_weak _) (kanUnit_weak _) (kanUnit_weak _)
    (corepresentingSquare_objectwise h x c j)

end StrictKan

/-- The filtered comparison for the original square of left fibrations over a
right cone on a filtered poset. -/
theorem geometric_of_poset
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P)
    (hA : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (c ≫ a)).left)
    (hB : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (c ≫ b)).left)
    (hS : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let r := coneBase J
  apply (strictKanComparison_iff r (corepresentingLeftFibration x c)).1
  exact isProjectiveKanHomotopyColimit_of_homotopyPullback _
    (corepresentingKanSquare_projective h x c)
    ((strictKanComparison_iff r _).2 hA)
    ((strictKanComparison_iff r _).2 hB)
    ((strictKanComparison_iff r _).2 hS)

end CorepresentingStages
section Compactness

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
variable {κ : Cardinal.{v}}

/-- An ordinarily filtered poset suffices to compute the comparison after
starting with the given `κ`-filtered cone. This also allows the cardinal
universe to differ from the simplicial universe. -/
private theorem exists_cofinal_poset_for_corepresenting_comparison {K : SSet.{u}}
    (hK : IsKappaFiltered K κ) :
    ∃ (J : Type u) (_ : PartialOrder J) (_ : CategoryTheory.IsFiltered J)
      (i : nerve J ⟶ K), IsCofinal i := by
  have hω : HigherToposTheory.IsFiltered K := (isFiltered_iff K).2
    ⟨hK.1, fun {L} hL f ↦ by
      let : L.Finite := hL
      exact hK.2.2 (hasCardinalLT_of_finite L.N κ hK.2.1.aleph0_le) f⟩
  obtain ⟨J, hJ, i, hf, hi⟩ :=
    exists_cofinal_filteredPoset_of_cardinal_le (D := ULift.{u} ℕ) hω (by simp)
  exact ⟨J, hJ, isFiltered_poset_of_isKappaFiltered_nerve hf, i, hi⟩

/-- The geometric colimit comparison for each of the four left fibrations
uses the original `κ`-filtered cone and the original postcomposition maps. -/
theorem IsJoyalHomotopyCartesian.corepresentingConeComparison_geometric
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    {K : SSet.{u}} (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ P)
    (hA : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (c ≫ a)).left)
    (hB : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (c ≫ b)).left)
    (hS : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hK
  let r := simplicialRightConeFunctor.map i
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  apply CorepresentingStages.geometric_of_poset h
  · exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ a) d).left) (Category.assoc r c a)).mpr
        ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hA)
  · exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ b) d).left) (Category.assoc r c b)).mpr
        ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hB)
  · have e : ((r ≫ c) ≫ b) ≫ q = r ≫ ((c ≫ b) ≫ q) := by simp only [Category.assoc]
    exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) d).left) e).mpr
        ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hS)

/-- The geometric criterion for a `κ`-compact object. The colimit comparison
is tested on the total spaces of the actual point undercategory over each
`κ`-filtered colimit cone. -/
@[expose] def IsKappaCompact {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}}, IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
      simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left

/-- Clause (2) of HTT Lemma 5.4.5.7 in the geometric compactness criterion.
The compactness assumptions are applied to the three original colimit
cones before cofinal reindexing. -/
theorem IsJoyalHomotopyPullback.isKappaCompact [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (hA : IsKappaCompact (x ≫ a) κ) (hB : IsKappaCompact (x ≫ b) κ)
    (hS : IsKappaCompact ((x ≫ b) ≫ q) κ) : IsKappaCompact x κ := by
  let : A.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : S.Quasicategory := hp.codomain
  intro K hK c hc
  obtain ⟨ha, hb⟩ := h.kappaContinuous_projections sq hp hq
  have hcA := ha.preserves_colimit hK c hc
  have hcB := hb.preserves_colimit hK c hc
  have hs := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  exact hs.corepresentingConeComparison_geometric x hK c
      (hA hK _ hcA) (hB hK _ hcB) (hS hK _ (hq.preserves_colimit hK _ hcB))

/-- When space-valued classifiers of the four actual mapping diagrams are
given, the geometric argument proves the colimit statement for those
classifiers on the same original cone. -/
theorem IsJoyalHomotopyCartesian.isColimitDiagram_corepresentingClassifiers
    {P A B S : SSet.{u + 1}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u + 1}) ⟶ P)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ P)
    (dP dA dB dS : simplicialRightCone K ⟶ spaces.{u})
    (eP : LeftFibrationCovariantZigzag (HigherToposTheory.corepresentingLeftFibration x c)
      (Over.mk (pullback.snd pointedSpacesProjection dP)))
    (eA : LeftFibrationCovariantZigzag (HigherToposTheory.corepresentingLeftFibration (x ≫ a) (c ≫ a))
      (Over.mk (pullback.snd pointedSpacesProjection dA)))
    (eB : LeftFibrationCovariantZigzag (HigherToposTheory.corepresentingLeftFibration (x ≫ b) (c ≫ b))
      (Over.mk (pullback.snd pointedSpacesProjection dB)))
    (eS : LeftFibrationCovariantZigzag
      (HigherToposTheory.corepresentingLeftFibration ((x ≫ b) ≫ q) ((c ≫ b) ≫ q))
      (Over.mk (pullback.snd pointedSpacesProjection dS)))
    (hA : IsColimitDiagram dA) (hB : IsColimitDiagram dB) (hS : IsColimitDiagram dS) :
    IsColimitDiagram dP :=
  (isColimitDiagram_iff_geometric_corepresentingConeComparison x c dP eP).2
    (h.corepresentingConeComparison_geometric x hK c
      ((isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ dA eA).1 hA)
      ((isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ dB eB).1 hB)
      ((isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ dS eS).1 hS))

end Compactness

section SpaceValuedCompactness

universe shape

open LeanFormalizations.Quasicategories (uliftStdIso uliftJoinStdIso uliftJoinStdIso_inl
  uliftJoinExtensionsIso uliftJoinIso uliftJoinIso_inr joinExtensionsProjection quasicategory_ulift_iff)
open scoped CategoryTheory.Prod

private abbrev spaceUniverseLift := SSet.uliftFunctor.{u + 1, u}

-- The projection calculation generalizes the corresponding comparison for
-- spacesValueUniverseLift to a lift from any simplicial universe.
set_option backward.isDefEq.respectTransparency false in
private theorem liftedJoinProjection {J C : SSet.{u}} (p : J ⟶ C) :
    (uliftJoinExtensionsIso.{u, u + 1} p).hom ≫ joinExtensionsProjection (spaceUniverseLift.map p) =
      spaceUniverseLift.map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u, u + 1} J d.unop
  let T := SSet.stdSimplex.{u}.obj d.unop
  let δ := uliftStdIso.{u, u + 1} d.unop
  have h : spaceUniverseLift.map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) ≫ e.hom =
      δ.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInr
        (spaceUniverseLift.obj J) (SSet.stdSimplex.obj d.unop) := by
    change spaceUniverseLift.map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) ≫
      ((uliftJoinIso.{u, u + 1} J T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u, u + 1} J T)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _) δ.hom)
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    e.inv ≫ spaceUniverseLift.map s.down.right) = _
  have h' : LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ e.inv =
      δ.inv ≫ spaceUniverseLift.map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h', Category.assoc, ← spaceUniverseLift.map_comp]
  rfl

/-- The original point, viewed in the larger simplicial universe. -/
abbrev liftCorepresentingPoint {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C :=
  (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map x

private def liftedPointSliceIso {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    spaceUniverseLift.obj (simplicialUndercategory x) ≅ simplicialUndercategory (liftCorepresentingPoint x) :=
  spaceUniverseLift.mapIso (simplicialUndercategoryIsoShared x) ≪≫ uliftJoinExtensionsIso x ≪≫
    (simplicialUndercategoryIsoShared (spaceUniverseLift.map x)).symm ≪≫
    simplicialUndercategoryIsoOfIso (uliftStdIso.{u, u + 1} ⦋0⦌).symm (spaceUniverseLift.map x)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointSliceIso_projection {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (liftedPointSliceIso x).hom ≫ simplicialUndercategoryProjection (liftCorepresentingPoint x) =
      spaceUniverseLift.map (simplicialUndercategoryProjection x) := by
  have h := simplicialUndercategoryIsoShared_projection (spaceUniverseLift.map x)
  rw [← Iso.eq_inv_comp] at h
  have hr : (simplicialUndercategoryIsoOfIso (uliftStdIso.{u, u + 1} ⦋0⦌).symm (spaceUniverseLift.map x)).hom ≫
        simplicialUndercategoryProjection (liftCorepresentingPoint x) =
      simplicialUndercategoryProjection (spaceUniverseLift.map x) :=
    simplicialUndercategoryIsoOfIso_projection _ _
  simp only [liftedPointSliceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hr, ← h, liftedJoinProjection]
  change spaceUniverseLift.map (simplicialUndercategoryIsoShared x).hom ≫ spaceUniverseLift.map (joinExtensionsProjection x) = _
  rw [← spaceUniverseLift.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCorepresentingSquare {C T : SSet.{u}} {V : SSet.{u + 1}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (e : spaceUniverseLift.obj T ≅ V) :
    IsPullback (spaceUniverseLift.map (pullback.fst (simplicialUndercategoryProjection x) c) ≫
        (liftedPointSliceIso x).hom)
      (spaceUniverseLift.map (corepresentingLeftFibration x c).hom ≫ e.hom)
      (simplicialUndercategoryProjection (liftCorepresentingPoint x)) (e.inv ≫ spaceUniverseLift.map c) := by
  let : PreservesLimitsOfShape WalkingCospan spaceUniverseLift.{u} := by
    unfold spaceUniverseLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let t := (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).map spaceUniverseLift.{u}
  exact (t.of_iso (Iso.refl _) (liftedPointSliceIso x) e (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans (liftedPointSliceIso_projection x).symm)
    ((Category.comp_id _).trans (e.hom_inv_id_assoc _).symm))

/-- Lift the original cone to the universe of the space classifier. -/
def liftCorepresentingCone {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C :=
  (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ spaceUniverseLift.map c

set_option backward.isDefEq.respectTransparency false in
private theorem liftedConeBase_geometric_iff {K C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (liftCorepresentingPoint x) (liftCorepresentingCone c)).left ↔
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : PreservesLimitsOfShape WalkingCospan spaceUniverseLift.{u} := by
    unfold spaceUniverseLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let e := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  let i := simplicialRightConeDiagram.app K
  let i' := simplicialRightConeDiagram.app (spaceUniverseLift.obj K)
  let E := corepresentingLeftFibration x c
  let E' := corepresentingLeftFibration (liftCorepresentingPoint x) (liftCorepresentingCone c)
  let t := liftedCorepresentingSquare x c e
  let j := t.isoPullback
  have hj : j.hom ≫ E'.hom = spaceUniverseLift.map E.hom ≫ e.hom := t.isoPullback_hom_snd
  have hi : spaceUniverseLift.map i ≫ e.hom = i' := uliftJoinStdIso_inl K ⦋0⦌
  let s := (IsPullback.of_hasPullback E.hom i).map spaceUniverseLift.{u}
  let s' := s.of_iso (Iso.refl _) j (Iso.refl _) e
    (Category.id_comp _).symm (Category.id_comp _).symm hj.symm
    (hi.trans (Category.id_comp _).symm)
  have eq : s'.isoPullback.hom ≫ pullback.fst E'.hom i' =
      spaceUniverseLift.map (pullback.fst E.hom i) ≫ j.hom := s'.isoPullback_hom_fst
  change simplicialGeometricWeakEquivalences (pullback.fst E'.hom i') ↔
    simplicialGeometricWeakEquivalences (pullback.fst E.hom i)
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso s'.isoPullback.hom,
    eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

private def restrictedCorepresentingIso {C T U : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : T ⟶ C) (i : U ⟶ T) :
    corepresentingLeftFibration x (i ≫ c) ≅
      (Over.pullback i).obj (corepresentingLeftFibration x c) :=
  (Over.pullbackComp i c).app (Over.mk (simplicialUndercategoryProjection x))

/-- The covariant Yoneda functor of the original vertex in the universe of large spaces. -/
def corepresentingSpaces {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u} :=
  printedCovariantYonedaRestriction (SSet.yonedaEquiv x)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the actual Yoneda functor classifies the original point slice on every
diagram of the lifted ambient quasicategory. -/
theorem corepresentingSpaces_classifies {C : SSet.{u}} [C.Quasicategory] {T : SSet.{u + 1}}
    [T.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    LeftFibrationCovariantZigzag (corepresentingLeftFibration (liftCorepresentingPoint x) c)
      (Over.mk (pullback.snd pointedSpacesProjection (c ≫ corepresentingSpaces x))) := by
  let v := SSet.yonedaEquiv x
  let f := realizationSingularCovariantPresentation C
  let y := SSet.const (f.app (Opposite.op ⦋0⦌) (ULift.up v)) (X := Δ[0])
  have hx : liftCorepresentingPoint x ≫ f = y := by
    have hv : SSet.yonedaEquiv (liftCorepresentingPoint x) = ULift.up v := by
      have ex : SSet.const v = x := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const v)
      change SSet.yonedaEquiv (liftCorepresentingPoint x) = ULift.up (SSet.yonedaEquiv x)
      rw [← ex, SSet.yonedaEquiv_const]
      have h : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ spaceUniverseLift.map (SSet.const v) = SSet.const (ULift.up v) := by
        apply SSet.yonedaEquiv.injective
        rfl
      rw [liftCorepresentingPoint, h, SSet.yonedaEquiv_const]
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const])
  let : (spaceUniverseLift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let B := realizationSingularCategory C.op
  let hKan (a b : coherentYonedaLift B) : (a ⟶[SSet.{u + 1}] b).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C.op) a.down b.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let m := corepresentingLeftFibrationMap f (c := c) hx rfl
  have hM := categoricalEquivalences_corepresentingLeftFibrationMap
    (realizationSingularCovariantPresentation_isCategoricalEquivalence C).categoricalEquivalences hx
    (rfl : c ≫ f = c ≫ f)
  have hl {D : SSet.{u + 1}} [D.Quasicategory] (z : Δ[0] ⟶ D) (d : T ⟶ D) :
      LeanFormalizations.Quasicategories.leftFibrations (corepresentingLeftFibration z d).hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration z d)
  let e := restrictedCorepresentingIso y f c ≪≫
    (Over.pullback c).mapIso (realizationSingularCovariantYonedaPullbackIso v) ≪≫
    ((Over.pullbackComp c (realizationSingularCovariantYoneda v)).app
      (Over.mk pointedSpacesProjection)).symm
  have he : (Over.mk (pullback.snd pointedSpacesProjection (c ≫ realizationSingularCovariantYoneda v)))
      = (Over.mk (pullback.snd pointedSpacesProjection (c ≫ corepresentingSpaces x))) := by
    rw [corepresentingSpaces, printedCovariantYonedaRestriction_eq]
  rw [← he]
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨hl _ _, hl _ _, m,
      covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hM⟩)
    (LeftFibrationCovariantZigzag.of_iso e (hl _ _))

/-- The actual comparison for any space-valued classifier of the lifted point slice. -/
theorem isColimitDiagram_iff_geometric_liftedCorepresentingCone {K C : SSet.{u}}
    [C.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C)
    (d : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u})
    (hd : LeftFibrationCovariantZigzag
      (corepresentingLeftFibration (liftCorepresentingPoint x) (liftCorepresentingCone c))
      (Over.mk (pullback.snd pointedSpacesProjection d))) :
    IsColimitDiagram d ↔ simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : (spaceUniverseLift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : FunctorToTypes.Small.{u} (spaceUniverseLift.obj K) := fun _ ↦
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  exact (isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ d hd).trans
    (liftedConeBase_geometric_iff x c)

set_option backward.isDefEq.respectTransparency false in
/-- A cone sent to large spaces by the printed corepresentable functor is a
colimit precisely when the original total-space comparison is a weak equivalence. -/
theorem isColimitDiagram_corepresentingSpaces_iff {K C : SSet.{u}}
    [K.Quasicategory] [C.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x) ↔
      simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : (Δ[0] : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := inferInstance
  let : (spaceUniverseLift.obj K).Quasicategory := (quasicategory_ulift_iff K).2 inferInstance
  let : (simplicialRightCone (spaceUniverseLift.obj K)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin (spaceUniverseLift.obj K) (Δ[0] : SSet.{u + 1})
  exact isColimitDiagram_iff_geometric_liftedCorepresentingCone x c _
    (corepresentingSpaces_classifies x (liftCorepresentingCone c))

/-- Existence of `κ`-filtered colimits with indexing shapes small in universe `shape`. -/
@[expose] def CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits
    (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ f : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c

/-- Given a quasicategory and a regular cardinal, the cone-existence predicate
supplies exactly the colimit field of the size-bounded structure. -/
theorem CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HigherToposTheory.HasSmallKappaFilteredColimits.{u, v, shape} C κ ↔
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ :=
  ⟨fun h ↦ h.exists_colimit, fun h ↦ ⟨inferInstance, hκ, h⟩⟩

/-- Preservation of the original small `κ`-filtered colimit cones. -/
@[expose] def PreservesSmallKappaFilteredColimits {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f)

/-- The space-valued compactness of HTT 5.3.4.5, tested on small `κ`-filtered
colimit cones and using large spaces in the universe of the ambient category. -/
@[expose] def IsSmallKappaCompact {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
      IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x)

/-- In the ambient shape universe, the geometric Book criterion is
equivalent to preservation by the actual space-valued corepresentable. -/
theorem isSmallKappaCompact_iff_isKappaCompact {C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) :
    IsSmallKappaCompact.{u, v, u} x κ ↔ IsKappaCompact x κ := by
  constructor
  · intro h K hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff x c).1 (h hK c hc)
  · intro h K _ hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff x c).2 (h hK c hc)

/-- HTT Lemma 5.4.5.7. In the original Joyal homotopy Cartesian square, the
apex admits small `κ`-filtered colimits. An object of the apex is `κ`-compact
if its two projections and their common image are `κ`-compact. Here `shape`
bounds the indexing shapes and `u` bounds the ambient categories and the
values of the corepresentable functors. The regular cardinal is independent
of both bounds. Each `κ`-filtered shape includes its regularity witness. -/
theorem IsJoyalHomotopyCartesian.smallKappaFilteredColimits_and_compactObjects
    {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    {κ : Cardinal.{v}} (h : IsJoyalHomotopyCartesian a b p q)
    (_hκ : κ.IsRegular)
    (hA : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} A κ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u, v, shape} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u, v, shape} q κ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} P κ ∧
      ∀ x : (Δ[0] : SSet.{u}) ⟶ P,
        IsSmallKappaCompact.{u, v, shape} (x ≫ a) κ →
        IsSmallKappaCompact.{u, v, shape} (x ≫ b) κ →
        IsSmallKappaCompact.{u, v, shape} ((x ≫ b) ≫ q) κ →
        IsSmallKappaCompact.{u, v, shape} x κ := by
  have colimits {K : SSet.{u}} [FunctorToTypes.Small.{shape} K] (hK : IsKappaFiltered K κ)
      (f : K ⟶ P) := h.colimitDiagrams (hA hK) (hB hK) (hp hK) (hq hK) f
  refine ⟨fun hK f ↦ (colimits hK f).2, ?_⟩
  intro x hxA hxB hxS K _ hK c hc
  let : K.Quasicategory := hK.1
  obtain ⟨hcA, hcB⟩ := ((colimits hK (simplicialRightConeDiagram.app K ≫ c)).1 c rfl).1 hc
  have hcS := hq hK (c ≫ b) hcB
  apply (isColimitDiagram_corepresentingSpaces_iff x c).2
  exact h.corepresentingConeComparison_geometric x hK c
    ((isColimitDiagram_corepresentingSpaces_iff _ _).1 (hxA hK _ hcA))
    ((isColimitDiagram_corepresentingSpaces_iff _ _).1 (hxB hK _ hcB))
    ((isColimitDiagram_corepresentingSpaces_iff _ _).1 (hxS hK _ hcS))

end SpaceValuedCompactness

end HigherToposTheory
