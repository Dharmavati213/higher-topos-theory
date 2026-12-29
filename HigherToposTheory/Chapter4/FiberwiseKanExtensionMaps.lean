module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter4.CofinalComposition
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.SmoothMaps
public import HigherToposTheory.Chapter4.PointedMappingFibration
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Strict fiber maps and cofinal comma comparisons

The strict fiber map and the restricted left extension in HTT Proposition 4.3.3.10.
The strict fiber comma inclusion is cofinal and retains the join evaluation of the original comma diagram.
-/

section

public section

open CategoryTheory Limits MorphismProperty SSet Opposite MonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FiberwiseKanMap

open PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {δ : X ⟶ Y}

abbrev commaToBase (δ : X ⟶ Y) (q : Y ⟶ S) (y : Δ[0] ⟶ Y) :
    relativeLink δ y ⟶ simplicialOvercategory (y ≫ q) :=
  pullback.fst _ _ ≫ simplicialOvercategoryPostcomp y q

@[reassoc]
private theorem commaToBase_projection (w : δ ≫ q = p) (y : Δ[0] ⟶ Y) :
    commaToBase δ q y ≫ simplicialOvercategoryProjection (y ≫ q) =
      linkProjection δ y ≫ p := by
  rw [commaToBase, Category.assoc, simplicialOvercategoryPostcomp_projection,
    pullback.condition_assoc, w]

private theorem lift_comma_square (w : δ ≫ q = p) [InnerFibration q] (y : Δ[0] ⟶ Y)
    {n : ℕ} (i : Fin (n + 3))
    {d : (Λ[n + 2, i] : SSet.{u}) ⟶ relativeLink δ y}
    {b : Δ[n + 2] ⟶ simplicialOvercategory (y ≫ q)}
    (sq : CommSq d (horn (n + 2) i).ι (commaToBase δ q y) b)
    (liftTarget : ∀ {l : (Λ[n + 2, i] : SSet.{u}) ⟶ simplicialOvercategory y}
      {t : Δ[n + 2] ⟶ pullback q (simplicialOvercategoryProjection (y ≫ q))},
      l = d ≫ pullback.fst _ _ →
      (sq' : CommSq l (horn (n + 2) i).ι
        (simplicialOvercategoryRelativeProjection y q) t) → sq'.HasLift)
    (source : CommSq (d ≫ linkProjection δ y) (horn (n + 2) i).ι p
      (b ≫ simplicialOvercategoryProjection (y ≫ q))) (h : source.HasLift) : sq.HasLift := by
  let := h
  let a := source.lift
  let target := pullback.lift (a ≫ δ) b (by rw [Category.assoc, w, source.fac_right])
  let comparison := simplicialOvercategoryRelativeProjection y q
  have hs : CommSq (d ≫ pullback.fst _ _) (horn (n + 2) i).ι comparison target := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, comparison, simplicialOvercategoryRelativeProjection_fst,
        target, pullback.lift_fst]
      rw [pullback.condition, ← Category.assoc, source.fac_left_assoc]
    · simp only [Category.assoc, comparison, simplicialOvercategoryRelativeProjection_snd,
        target, pullback.lift_snd]
      exact sq.w⟩
  obtain ⟨l⟩ := (liftTarget rfl hs).exists_lift
  have h₀ : l.l ≫ simplicialOvercategoryProjection y = a ≫ δ := by
    simpa only [Category.assoc, comparison, simplicialOvercategoryRelativeProjection_fst,
      target, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) l.fac_right
  have h₁ : l.l ≫ simplicialOvercategoryPostcomp y q = b := by
    simpa only [Category.assoc, comparison, simplicialOvercategoryRelativeProjection_snd,
      target, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) l.fac_right
  refine CommSq.HasLift.mk' ⟨pullback.lift l.l a h₀, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l.fac_left]
    · rw [Category.assoc, pullback.lift_snd, source.fac_left]
  · rw [commaToBase, pullback.lift_fst_assoc, h₁]

private theorem relativeProjection_cocartesian [InnerFibration q] (y : Δ[0] ⟶ Y)
    (e : Δ[1] ⟶ simplicialOvercategory y)
    (he : IsCocartesianEdge q (e ≫ simplicialOvercategoryProjection y)) :
    IsCocartesianEdge (simplicialOvercategoryRelativeProjection y q) e := by
  let r := simplicialOvercategoryRelativeProjection y q
  let t := pullback.snd q (simplicialOvercategoryProjection (y ≫ q))
  have hrt : r ≫ t = simplicialOvercategoryPostcomp y q :=
    simplicialOvercategoryRelativeProjection_snd _ _
  have ht : IsCocartesianEdge t (e ≫ r) := by
    rw [isCocartesianEdge_iff_shared]
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback q _) (e ≫ r)
    rw [Category.assoc, simplicialOvercategoryRelativeProjection_fst]
    exact (isCocartesianEdge_iff_shared _ _).1 he
  have hrtEdge : IsCocartesianEdge (r ≫ t) e := by
    rw [hrt, isCocartesianEdge_iff_shared]
    exact isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge y q e
      ((isCocartesianEdge_iff_shared _ _).1 he)
  have hr := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRelativeProjection y q)
  let : InnerFibration (opFunctor.map r) :=
    ⟨(LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
      (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hr)⟩
  rw [isCocartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
  apply LeanFormalizations.Quasicategories.isCartesianEdge_of_isCartesianEdge_comp
    (opFunctor.map r) (opFunctor.map t)
  · rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp,
      ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
    exact (isCocartesianEdge_iff_shared _ _).1 ht
  · rw [← opFunctor.map_comp,
      ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
    exact (isCocartesianEdge_iff_shared _ _).1 hrtEdge

private theorem commaEdge (w : δ ≫ q = p) [InnerFibration q]
    (hδ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ δ)) (y : Δ[0] ⟶ Y)
    {e : Δ[1] ⟶ relativeLink δ y} (he : IsCocartesianEdge p (e ≫ linkProjection δ y)) :
    IsCocartesianEdge (commaToBase δ q y) e := by
  have hr := relativeProjection_cocartesian y (e ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact hδ _ he)
  rw [isCocartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn] at he hr ⊢
  intro n d b sq hedge
  let sr : CommSq (d ≫ linkProjection δ y) (horn (0 + n + 2) 0).ι p
      (b ≫ simplicialOvercategoryProjection (y ≫ q)) := ⟨by
    rw [Category.assoc, ← commaToBase_projection w y, ← Category.assoc, sq.w, Category.assoc]⟩
  refine lift_comma_square w y 0 sq ?_ sr (he n sr (by rw [← Category.assoc, hedge]))
  intro l t hl st
  exact hr n st (by rw [hl, ← Category.assoc, hedge])

theorem isCocartesianFibration_commaToBase (w : δ ≫ q = p)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hδ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ δ))
    (y : Δ[0] ⟶ Y) : IsCocartesianFibration (commaToBase δ q y) := by
  have hqi := (isCocartesianFibration_iff_shared _).1 hq
  let : InnerFibration q := ⟨hqi.1⟩
  rw [isCocartesianFibration_iff_shared] at hp ⊢
  constructor
  · intro A B j hj
    obtain ⟨i, h₀, hn⟩ := hj
    refine ⟨fun {d b} sq ↦ ?_⟩
    let sr : CommSq (d ≫ linkProjection δ y) (horn _ i).ι p
        (b ≫ simplicialOvercategoryProjection (y ≫ q)) := ⟨by
      rw [Category.assoc, ← commaToBase_projection w y, ← Category.assoc, sq.w, Category.assoc]⟩
    have hr := (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRelativeProjection y q)
    exact lift_comma_square w y i sq
      (fun _ sq' ↦ (hr _ (.intro i h₀)).sq_hasLift sq') sr
      ((hp.1 _ (.intro i h₀ hn)).sq_hasLift sr)
  · intro x b hx
    obtain ⟨a, ha₀, hab, ha⟩ := hp.2 (x ≫ linkProjection δ y)
      (b ≫ simplicialOvercategoryProjection (y ≫ q)) (by
        rw [Category.assoc, ← commaToBase_projection w y, ← Category.assoc, hx, Category.assoc])
    have hEdge := hδ a ((isCocartesianEdge_iff_shared _ _).2 ha)
    obtain ⟨f, hf₀, hfb, hfa⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
      y q (x ≫ pullback.fst _ _) b ((isCocartesianEdge_iff_shared _ _).1 hEdge)
      (by rw [← Category.assoc, ha₀, Category.assoc, Category.assoc, pullback.condition])
      (by rw [Category.assoc, w, hab]) (by simpa only [Category.assoc] using hx)
    let g : (Δ[1] : SSet.{u}) ⟶ relativeLink δ y := pullback.lift f a hfa
    refine ⟨g, ?_, ?_, (isCocartesianEdge_iff_shared _ _).1 (commaEdge w hδ y ?_)⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hf₀]
      · rw [Category.assoc, pullback.lift_snd, ha₀]
    · rw [commaToBase, pullback.lift_fst_assoc, hfb]
    · change IsCocartesianEdge p (g ≫ pullback.snd _ _)
      rw [pullback.lift_snd]
      exact (isCocartesianEdge_iff_shared _ _).2 ha

abbrev point (s : S _⦋0⦌) : Δ[0] ⟶ S := SSet.const s

abbrev Fiber (p : X ⟶ S) (s : S _⦋0⦌) := pullback p (point s)

abbrev fiberIn (p : X ⟶ S) (s : S _⦋0⦌) : Fiber p s ⟶ X := pullback.fst _ _

def fiberMap (w : δ ≫ q = p) (s : S _⦋0⦌) : Fiber p s ⟶ Fiber q s :=
  pullback.lift (fiberIn p s ≫ δ) (pullback.snd p (point s)) (by
    rw [Category.assoc, w, pullback.condition])

@[reassoc]
theorem fiberMap_fst (w : δ ≫ q = p) (s : S _⦋0⦌) :
    fiberMap w s ≫ fiberIn q s = fiberIn p s ≫ δ :=
  pullback.lift_fst _ _ _

def fiberCommaIn (w : δ ≫ q = p) (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    relativeLink (fiberMap w s) y ⟶ relativeLink δ (y ≫ fiberIn q s) :=
  linkPostcomp (fiberMap_fst w s) rfl

@[reassoc]
theorem fiberCommaIn_projection (w : δ ≫ q = p) (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    fiberCommaIn w s y ≫ linkProjection δ (y ≫ fiberIn q s) =
      linkProjection (fiberMap w s) y ≫ fiberIn p s :=
  linkPostcomp_projection _ _

@[reassoc]
theorem fiberCommaIn_evaluation (w : δ ≫ q = p) (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    simplicialJoinBifunctor.map (fiberCommaIn w s y ×ₘ 𝟙 _) ≫
      linkEvaluation δ (y ≫ fiberIn q s) =
      linkEvaluation (fiberMap w s) y ≫ fiberIn q s :=
  linkPostcomp_evaluation _ _

private theorem fiberIn_base (p : X ⟶ S) (s : S _⦋0⦌) :
    fiberIn p s ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ point s :=
  (pullback.condition (f := p) (g := point s)).trans
    (congrArg (· ≫ point s) (stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem fiberPoint_base (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    (y ≫ fiberIn q s) ≫ q = point s := by
  rw [Category.assoc, fiberIn_base, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (y ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    Category.id_comp]

abbrev fiberCommaToBase (δ : X ⟶ Y) (q : Y ⟶ S) (s : S _⦋0⦌)
    (y : Δ[0] ⟶ Fiber q s) :
    relativeLink δ (y ≫ fiberIn q s) ⟶ simplicialOvercategory (point s) :=
  pullback.fst _ _ ≫ simplicialOvercategoryChange (y ≫ fiberIn q s) (𝟙 _) q
    ((Category.id_comp _).trans (fiberPoint_base s y))

private theorem commaToBase_evaluation (δ : X ⟶ Y) (q : Y ⟶ S)
    (y : Δ[0] ⟶ Y) {s : Δ[0] ⟶ S} (h : y ≫ q = s) {U : SSet.{u}}
    (a : U ⟶ relativeLink δ y) :
    (simplicialOvercategoryHomEquiv s U (a ≫ pullback.fst _ _ ≫
      simplicialOvercategoryChange y (𝟙 _) q ((Category.id_comp _).trans h))).val =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 _) ≫ linkEvaluation δ y ≫ q := by
  subst s
  rw [← Category.assoc a, simplicialOvercategoryHomEquiv_postcomp,
    ← linkEvaluation_on_probe, Category.assoc]

private theorem identity_probe (s : S _⦋0⦌) {U : SSet.{u}} (b : U ⟶ Δ[0]) :
    (simplicialOvercategoryHomEquiv (point s) U (b ≫ actualPointOvercategoryIdentity s)).val =
      stdSimplex.isTerminalObj₀.from _ ≫ point s := by
  rw [simplicialOvercategoryHomEquiv_naturality, actualPointOvercategoryIdentity_evaluation,
    SSet.comp_const, SSet.comp_const]

private theorem joinMap_comp {U V W : SSet.{u}} (a : U ⟶ V) (b : V ⟶ W) :
    simplicialJoinBifunctor.map ((a ≫ b) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

private theorem fiberCommaIn_base (w : δ ≫ q = p) (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    fiberCommaIn w s y ≫ fiberCommaToBase δ q s y =
      stdSimplex.isTerminalObj₀.from _ ≫ actualPointOvercategoryIdentity s := by
  apply (simplicialOvercategoryHomEquiv (point s) _).injective
  apply Subtype.ext
  rw [fiberCommaToBase, commaToBase_evaluation δ q _ (fiberPoint_base s y), identity_probe, ← Category.assoc,
    fiberCommaIn_evaluation, Category.assoc, fiberIn_base, ← Category.assoc]
  congr 1

theorem fiberComma_isPullback (w : δ ≫ q = p) (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    IsPullback (fiberCommaIn w s y) (stdSimplex.isTerminalObj₀.from _)
      (fiberCommaToBase δ q s y) (actualPointOvercategoryIdentity s) := by
  let j := fiberMap w s
  let σ := y ≫ fiberIn q s
  have : Mono (point s) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (fiberIn q s) := inferInstanceAs (Mono (pullback.fst q (point s)))
  have : Mono (fiberIn p s) := inferInstanceAs (Mono (pullback.fst p (point s)))
  let lift : ∀ c : PullbackCone (fiberCommaToBase δ q s y) (actualPointOvercategoryIdentity s),
      c.pt ⟶ relativeLink j y := fun c ↦ by
    let f := simplicialJoinBifunctor.map (c.fst ×ₘ 𝟙 _) ≫ linkEvaluation δ σ
    have hf : f ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ point s := by
      rw [Category.assoc, ← commaToBase_evaluation δ q σ (fiberPoint_base s y)]
      change (simplicialOvercategoryHomEquiv (point s) c.pt
        (c.fst ≫ fiberCommaToBase δ q s y)).val = _
      rw [c.condition, identity_probe]
    let g : simplicialJoin c.pt (Δ[0] : SSet.{u}) ⟶ Fiber q s :=
      pullback.lift f (stdSimplex.isTerminalObj₀.from _) hf
    have hg₁ : simplicialJoinInr _ _ ≫ g = y := by
      apply (cancel_mono (fiberIn q s)).1
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, linkEvaluation_inr]
    have hg₀ : (simplicialJoinInl _ _ ≫ g) ≫ fiberIn q s =
        (c.fst ≫ linkProjection δ σ) ≫ δ := by
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, linkEvaluation_inl, Category.assoc]
    have ha : (c.fst ≫ linkProjection δ σ) ≫ p =
        stdSimplex.isTerminalObj₀.from _ ≫ point s := by
      rw [← w, ← Category.assoc (c.fst ≫ linkProjection δ σ), ← hg₀,
        Category.assoc, fiberIn_base, ← Category.assoc]
      congr 1
    let a := pullback.lift (c.fst ≫ linkProjection δ σ) (stdSimplex.isTerminalObj₀.from _) ha
    refine pullback.lift ((simplicialOvercategoryHomEquiv y c.pt).symm ⟨g, hg₁⟩) a ?_
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    apply (cancel_mono (fiberIn q s)).1
    rw [hg₀, Category.assoc a, show j ≫ fiberIn q s = _ from fiberMap_fst w s,
      pullback.lift_fst_assoc]
  have hLift₀ (c : PullbackCone (fiberCommaToBase δ q s y) (actualPointOvercategoryIdentity s)) :
      lift c ≫ fiberCommaIn w s y = c.fst := by
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv σ c.pt).injective
      apply Subtype.ext
      rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, joinMap_comp, Category.assoc,
        fiberCommaIn_evaluation, ← Category.assoc, linkEvaluation_on_probe]
      dsimp only [lift]
      rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]
    · change (lift c ≫ fiberCommaIn w s y) ≫ linkProjection δ σ = c.fst ≫ linkProjection δ σ
      rw [Category.assoc, fiberCommaIn_projection]
      dsimp only [lift]
      rw [pullback.lift_snd_assoc, pullback.lift_fst]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fiberCommaIn_base w s y) lift
    hLift₀ (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  intro c a ha _
  have h : a ≫ fiberCommaIn w s y = lift c ≫ fiberCommaIn w s y :=
    ha.trans (hLift₀ c).symm
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv y c.pt).injective
    apply Subtype.ext
    rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe]
    apply (cancel_mono (fiberIn q s)).1
    rw [Category.assoc, Category.assoc, ← fiberCommaIn_evaluation w s y,
      ← Category.assoc, ← Category.assoc, ← joinMap_comp, ← joinMap_comp, h]
  · change a ≫ linkProjection j y = lift c ≫ linkProjection j y
    apply (cancel_mono (fiberIn p s)).1
    rw [Category.assoc, Category.assoc, ← fiberCommaIn_projection w s y,
      ← Category.assoc, ← Category.assoc, h]

private theorem constant_on_identity_join (s : S _⦋0⦌) :
    simplicialJoinBifunctor.map (actualPointOvercategoryIdentity s ×ₘ 𝟙 _) ≫
      universalJoinMap s = SSet.const s := by
  rw [← simplicialOvercategoryHomEquiv_naturality, Category.comp_id, actualPointOvercategoryIdentity_evaluation]

private theorem fold_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialJoinBifunctor.map
      (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ foldPointJoin B =
        foldPointJoin A ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) := by
  let P := (Δ[0] : SSet.{u})
  let tf := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let V := LeanFormalizations.Quasicategories.simplicialJoin P P
  let t : V ⟶ P := stdSimplex.isTerminalObj₀.from _
  let eA := LeanFormalizations.Quasicategories.simplicialJoinAssociator A P P
  let eB := LeanFormalizations.Quasicategories.simplicialJoinAssociator B P P
  change tf.map (tf.map (f ×ₘ 𝟙 P) ×ₘ 𝟙 P) ≫ eB.hom ≫ tf.map (𝟙 B ×ₘ t) =
    (eA.hom ≫ tf.map (𝟙 A ×ₘ t)) ≫ tf.map (f ×ₘ 𝟙 P)
  rw [← Category.assoc (tf.map _), show tf.map (tf.map (f ×ₘ 𝟙 P) ×ₘ 𝟙 P) ≫ eB.hom =
    eA.hom ≫ tf.map (f ×ₘ tf.map (𝟙 P ×ₘ 𝟙 P)) from
    LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f (𝟙 P) (𝟙 P)]
  simp only [← prod_id, Category.assoc, ← Functor.map_comp, prod_comp,
    Category.comp_id, Category.id_comp]
  rw [tf.map_id, Category.id_comp]

private theorem stationary_contraction (s : S _⦋0⦌) :
    (actualPointOvercategoryIdentity s ▷ Δ[1]) ≫ pointOvercategoryContraction s =
      CartesianMonoidalCategory.fst _ _ ≫ actualPointOvercategoryIdentity s := by
  let a := actualPointOvercategoryIdentity s
  let f := appendPointPrism (Δ[0] : SSet.{u})
  change (a ▷ Δ[1]) ≫ appendPointPrism _ ≫ pointOvercategoryCone s = _
  rw [← Category.assoc, appendPointPrism_naturality, Category.assoc]
  apply (simplicialOvercategoryHomEquiv (point s) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality,
    pointOvercategoryCone_probe, simplicialOvercategoryHomEquiv_naturality, actualPointOvercategoryIdentity_evaluation,
    SSet.comp_const]
  rw [← Category.assoc (simplicialJoinBifunctor.map
    (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0])), fold_naturality,
    Category.assoc, constant_on_identity_join, SSet.comp_const, SSet.comp_const]

private theorem identity_isCofinal (s : S _⦋0⦌) : IsCofinal (actualPointOvercategoryIdentity s) := by
  apply isCofinal_of_isRightAnodyne
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  let a := actualPointOvercategoryIdentity s
  let : Mono a := stdSimplex.isTerminalObj₀.mono_from _
  exact LeanFormalizations.Quasicategories.rightAnodyneExtensions_of_deformation
    a (stdSimplex.isTerminalObj₀.from _) (pointOvercategoryContraction s)
    (CartesianMonoidalCategory.fst _ _) (pointOvercategoryContraction_zero s)
    (pointOvercategoryContraction_one s) (stationary_contraction s)

theorem isCofinal_fiberCommaIn (w : δ ≫ q = p)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hδ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ δ))
    (s : S _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) : IsCofinal (fiberCommaIn w s y) := by
  apply (identity_isCofinal s).of_isPullback_isCocartesianFibration (fiberComma_isPullback w s y).flip
  have h (z : Δ[0] ⟶ S) (hz : (y ≫ fiberIn q s) ≫ q = z) :
      IsCocartesianFibration (pullback.fst (simplicialOvercategoryProjection (y ≫ fiberIn q s)) δ ≫
        simplicialOvercategoryChange (y ≫ fiberIn q s) (𝟙 _) q
        ((Category.id_comp _).trans hz)) := by
    subst z
    exact isCocartesianFibration_commaToBase w hp hq hδ (y ≫ fiberIn q s)
  exact h (point s) (fiberPoint_base s y)

variable {D : SSet.{u}} {f₀ : X ⟶ D}

def cylinderIn (w : δ ≫ q = p) (s : S _⦋0⦌) :
    LeftExtensionCylinder (fiberMap w s) ⟶ LeftExtensionCylinder δ :=
  pushout.map SSet.ι₁ (fiberMap w s) SSet.ι₁ δ (fiberIn p s ▷ Δ[1])
    (fiberIn q s) (fiberIn p s) (SSet.ι₁_comp _) (fiberMap_fst w s)

@[reassoc]
theorem cylinderIn_prism (w : δ ≫ q = p) (s : S _⦋0⦌) :
    LeftExtensionCylinder.prismIn (fiberMap w s) ≫ cylinderIn w s =
      (fiberIn p s ▷ Δ[1]) ≫ LeftExtensionCylinder.prismIn δ := by
  simp [cylinderIn]

@[reassoc]
theorem cylinderIn_target (w : δ ≫ q = p) (s : S _⦋0⦌) :
    LeftExtensionCylinder.targetIn (fiberMap w s) ≫ cylinderIn w s =
      fiberIn q s ≫ LeftExtensionCylinder.targetIn δ := by
  simp [cylinderIn]

@[reassoc]
theorem cylinderIn_source (w : δ ≫ q = p) (s : S _⦋0⦌) :
    LeftExtensionCylinder.sourceIn (fiberMap w s) ≫ cylinderIn w s =
      fiberIn p s ≫ LeftExtensionCylinder.sourceIn δ := by
  rw [LeftExtensionCylinder.sourceIn, Category.assoc, cylinderIn_prism,
    SSet.ι₀_comp_assoc, ← LeftExtensionCylinder.sourceIn]

def restrictExtension (w : δ ≫ q = p) (s : S _⦋0⦌) (α : LeftExtension δ f₀) :
    LeftExtension (fiberMap w s) (fiberIn p s ≫ f₀) :=
  LeftExtension.cylinderEquiv.symm ⟨cylinderIn w s ≫ α.toCylinder, by
    rw [← Category.assoc, cylinderIn_source, Category.assoc, α.sourceIn_toCylinder]⟩

theorem restrictExtension_toCylinder (w : δ ≫ q = p) (s : S _⦋0⦌)
    (α : LeftExtension δ f₀) :
    (restrictExtension w s α).toCylinder = cylinderIn w s ≫ α.toCylinder := by
  rw [← LeftExtension.cylinderEquiv_apply_val, restrictExtension, Equiv.apply_symm_apply]

theorem restrictExtension_target (w : δ ≫ q = p) (s : S _⦋0⦌)
    (α : LeftExtension δ f₀) :
    (restrictExtension w s α).target = fiberIn q s ≫ α.target := by
  rw [restrictExtension, LeftExtension.cylinderEquiv_symm_target, cylinderIn_target_assoc,
    α.targetIn_toCylinder]

theorem restrictExtension_prism (w : δ ≫ q = p) (s : S _⦋0⦌)
    (α : LeftExtension δ f₀) :
    LeftExtensionCylinder.prismIn (fiberMap w s) ≫ (restrictExtension w s α).toCylinder =
      (fiberIn p s ▷ Δ[1]) ≫ MonoidalClosed.uncurry (yonedaEquiv.symm α.edge.edge) := by
  rw [restrictExtension_toCylinder, cylinderIn_prism_assoc, α.prismIn_toCylinder]


end
end HigherToposTheory.FiberwiseKanMap

end
