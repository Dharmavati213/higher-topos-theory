module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# A finite counterexample to the Cartesian criterion

[HTT Remark 2.4.2.12, printed p. 126](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=144)
says that the existence criterion in Proposition 2.4.2.11 fails for Cartesian
fibrations. We use the finite posets from Hub #2065. The bottom fiber of the
source is a square, and the top fiber consists of its diagonal. The map forgets
the middle coordinate. Its fiber maps are Cartesian fibrations, but the top
fiber's nonidentity arrow has no Cartesian lift in the full source.
-/

open CategoryTheory CategoryTheory.Limits SSet Opposite
open CategoryTheory.Functor
open scoped Simplicial

namespace HigherToposTheory

private theorem stronglyCartesian_iff_greatest {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) {a b : A} (hab : a ≤ b) :
    f.monotone.functor.IsStronglyCartesian (f.monotone.functor.map (homOfLE hab))
      (homOfLE hab) ↔ ∀ x, x ≤ b → f x ≤ f a → x ≤ a := by
  let F := f.monotone.functor
  constructor
  · intro hf x hxb hxa
    let g : F.obj x ⟶ F.obj a := homOfLE hxa
    let φ : x ⟶ b := homOfLE hxb
    have hl : F.IsHomLift (g ≫ F.map (homOfLE hab)) φ := by
      have e : g ≫ F.map (homOfLE hab) = F.map φ := Subsingleton.elim _ _
      rw [e]
      exact IsHomLift.map F φ
    obtain ⟨χ, _, _⟩ := hf.universal_property' g φ
    exact leOfHom χ
  · intro h
    refine { toIsHomLift := IsHomLift.map F _, universal_property' := ?_ }
    intro x g φ _
    let χ : x ⟶ a := homOfLE (h x (leOfHom φ) (leOfHom g))
    refine ⟨χ, ⟨?_, Subsingleton.elim _ _⟩, fun χ' _ ↦ Subsingleton.elim _ _⟩
    have e : g = F.map χ := Subsingleton.elim _ _
    rw [e]
    exact IsHomLift.map F χ

private theorem fibered_of_greatest {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (h : ∀ (b : A) (k : B), k ≤ f b →
      ∃ a : A, ∃ _ : a ≤ b, f a = k ∧ ∀ x, x ≤ b → f x ≤ f a → x ≤ a) :
    f.monotone.functor.IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro b k g
  obtain ⟨a, hab, ha, hgreatest⟩ := h b k (leOfHom g)
  subst k
  refine ⟨a, homOfLE hab, ?_⟩
  have e : g = f.monotone.functor.map (homOfLE hab) := Subsingleton.elim _ _
  rw [e]
  exact (stronglyCartesian_iff_greatest f hab).2 hgreatest

namespace CartesianCriterionCounterexample

/-- The four vertices over zero and the two diagonal vertices over one. -/
public abbrev Source :=
  {w : Fin 2 × Fin 2 × Fin 2 // w.1 = 0 ∨ w.2.1 = w.2.2}

/-- A vertex of the bottom square. -/
@[expose] public def bottom (i j : Fin 2) : Source := ⟨(0, i, j), Or.inl rfl⟩

/-- A vertex of the top diagonal. -/
@[expose] public def top (j : Fin 2) : Source := ⟨(1, j, j), Or.inr rfl⟩

/-- The map over the first coordinate with a missing global Cartesian lift. -/
@[expose] public def forgetMiddle : Source →o Fin 2 × Fin 2 :=
  ⟨fun x ↦ (x.val.1, x.val.2.2), fun _ _ h ↦ ⟨h.1, h.2.2⟩⟩

end CartesianCriterionCounterexample

open CartesianCriterionCounterexample

private abbrev I := Fin 2
private abbrev Target := I × I

local instance : SmallCategory Target := Preorder.smallCategory Target

private def p : Source →o I := ⟨fun x ↦ x.val.1, fun _ _ h ↦ h.1⟩
private def q : Target →o I := ⟨Prod.fst, fun _ _ h ↦ h.1⟩
private abbrev r := forgetMiddle

private theorem projection_fibered : p.monotone.functor.IsFibered := by
  apply fibered_of_greatest
  intro b k hk
  change k ≤ b.val.1 at hk
  by_cases he : k = b.val.1
  · exact ⟨b, le_rfl, he.symm, fun _ hx _ ↦ hx⟩
  · have hk₀ : k = 0 := by
      apply Fin.ext
      have h : k < b.val.1 := lt_of_le_of_ne hk he
      change k.val < b.val.1.val at h
      omega
    subst k
    refine ⟨bottom b.val.2.1 b.val.2.2, ⟨Fin.zero_le _, le_rfl, le_rfl⟩, rfl, ?_⟩
    intro x hx hs
    exact ⟨hs, hx.2⟩

private theorem targetProjection_fibered : q.monotone.functor.IsFibered := by
  apply fibered_of_greatest
  intro b k hk
  exact ⟨(k, b.2), ⟨hk, le_rfl⟩, rfl, fun _ hx hs ↦ ⟨hs, hx.2⟩⟩

private theorem preserves_cartesian {a b : Source} (h : a ≤ b)
    (hc : p.monotone.functor.IsStronglyCartesian (p.monotone.functor.map (homOfLE h))
      (homOfLE h)) :
    q.monotone.functor.IsStronglyCartesian
      (q.monotone.functor.map (r.monotone.functor.map (homOfLE h)))
      (r.monotone.functor.map (homOfLE h)) := by
  have hgreatest := (stronglyCartesian_iff_greatest p h).1 hc
  have hx : bottom b.val.2.1 b.val.2.2 ≤ b := ⟨Fin.zero_le _, le_rfl, le_rfl⟩
  have hlast : b.val.2.2 ≤ a.val.2.2 :=
    (hgreatest _ hx (Fin.zero_le a.val.1)).2.2
  have hm : r.monotone.functor.map (homOfLE h) = homOfLE (r.monotone h) := Subsingleton.elim _ _
  rw [hm]
  apply (stronglyCartesian_iff_greatest q (r.monotone h)).2
  intro x hxb hxa
  exact ⟨hxa, hxb.2.trans hlast⟩

private theorem not_fibered : ¬ r.monotone.functor.IsFibered := by
  intro hr
  let F := r.monotone.functor
  let g : ((1, 0) : Target) ⟶ F.obj (top 1) := homOfLE ⟨le_rfl, Fin.zero_le _⟩
  obtain ⟨a, φ, hφ⟩ := IsPreFibered.exists_isCartesian F rfl g
  have ha : F.obj a = ((1, 0) : Target) := IsHomLift.domain_eq F g φ
  have has : a.val.1 = 1 := congrArg Prod.fst ha
  have haj : a.val.2.2 = 0 := congrArg Prod.snd ha
  have hai : a.val.2.1 = 0 := (a.property.resolve_left (by rw [has]; decide)).trans haj
  have hφ' : F.IsStronglyCartesian g φ := inferInstance
  have hle : a ≤ top 1 := leOfHom φ
  have ha' : a = top 0 := Subtype.ext (Prod.ext has (Prod.ext hai haj))
  subst a
  have hp : F.IsStronglyCartesian (F.map (homOfLE hle)) (homOfLE hle) := by
    have hEq : homOfLE hle = φ := Subsingleton.elim _ _
    have hmap : F.map φ = g := Subsingleton.elim _ _
    rw [hEq, hmap]
    exact hφ'
  have hh := (stronglyCartesian_iff_greatest r hle).1 hp (bottom 1 0)
    (by decide : bottom 1 0 ≤ top 1)
    (show ((0, 0) : Target) ≤ r (top 0) from ⟨Fin.zero_le _, Fin.zero_le _⟩)
  have invalid := hh.2.1
  change (1 : I) ≤ 0 at invalid
  exact (by decide : ¬ (1 : I) ≤ 0) invalid

private abbrev Fiber {A B : Type} [PartialOrder A] [PartialOrder B] (f : A →o B) (s : B) :=
  {x : A // f x = s}

private def fiberMap (s : I) : Fiber p s →o Fiber q s :=
  ⟨fun x ↦ ⟨r x.val, x.property⟩, fun _ _ h ↦ r.monotone h⟩

private theorem fiberMap_fibered (s : I) : (fiberMap s).monotone.functor.IsFibered := by
  apply fibered_of_greatest
  intro b k hk
  have hkj : k.val.2 ≤ b.val.val.2.2 := hk.2
  fin_cases s
  · let a : Fiber p 0 := ⟨bottom b.val.val.2.1 k.val.2, rfl⟩
    refine ⟨a, ⟨Fin.zero_le _, le_rfl, hkj⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact Prod.ext k.property.symm rfl
    · intro x hx hg
      exact ⟨x.property.le, hx.2.1, hg.2⟩
  · let a : Fiber p 1 := ⟨top k.val.2, rfl⟩
    have hdiag : b.val.val.2.1 = b.val.val.2.2 :=
      b.val.property.resolve_left (by change b.val.val.1 ≠ 0; rw [show b.val.val.1 = 1 from b.property]; decide)
    refine ⟨a, ⟨le_of_eq b.property.symm, hdiag ▸ hkj, hkj⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact Prod.ext k.property.symm rfl
    · intro x _ hg
      have hxDiag : x.val.val.2.1 = x.val.val.2.2 :=
        x.val.property.resolve_left (by change x.val.val.1 ≠ 0; rw [show x.val.val.1 = 1 from x.property]; decide)
      exact ⟨le_of_eq x.property, hxDiag.symm ▸ hg.2, hg.2⟩

private abbrev nerveOf {A B : Type} [PartialOrder A] [PartialOrder B] (f : A →o B) :=
  nerveMap f.monotone.functor

private def fiberInclusion {A B : Type} [PartialOrder A] [PartialOrder B] (f : A →o B) (s : B) :
    Fiber f s →o A := ⟨Subtype.val, fun _ _ h ↦ h⟩

private abbrev nervePoint {B : Type} [PartialOrder B] (s : B) : (Δ[0] : SSet.{0}) ⟶ nerve B :=
  SSet.const (ComposableArrows.mk₀ s)

private theorem fiber_isPullback {A B : Type} [PartialOrder A] [PartialOrder B] (f : A →o B) (s : B) :
    IsPullback (nerveOf (fiberInclusion f s)) (stdSimplex.isTerminalObj₀.from _)
      (nerveOf f) (nervePoint s) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun i ↦ (x.obj i).property) (fun _ _ ↦ Subsingleton.elim _ _)
  · intro x y h
    exact ComposableArrows.ext (fun i ↦ Subtype.ext
      (congrArg (fun z : (nerve A).obj d ↦ z.obj i) h.1)) (fun _ _ ↦ Subsingleton.elim _ _)
  · intro x t h
    let y : (nerve (Fiber f s)).obj d :=
      (show Monotone (fun i ↦ (⟨x.obj i,
          congrArg (fun z : (nerve B).obj d ↦ z.obj i) h⟩ : Fiber f s)) from
        fun _ _ h' ↦ leOfHom (x.map (homOfLE h'))).functor
    refine ⟨y, ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _), ?_⟩
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext'
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _

private abbrev pn := nerveOf p
private abbrev qn := nerveOf q
private abbrev rn := nerveOf r

private theorem nerve_square : rn ≫ qn = pn := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem cartesian_projection : IsCartesianFibration pn :=
  (isCartesianFibration_nerveMap_iff_isFibered _).2 projection_fibered

private theorem cartesian_targetProjection : IsCartesianFibration qn :=
  (isCartesianFibration_nerveMap_iff_isFibered _).2 targetProjection_fibered

private theorem fiberCartesian (s : (Δ[0] : SSet.{0}) ⟶ nerve I) :
    IsCartesianFibration (baseChangeMap nerve_square s) := by
  let b : I := (SSet.yonedaEquiv s).obj 0
  have hs : nervePoint b = s := by
    apply SSet.yonedaEquiv.injective
    have hb : (ComposableArrows.mk₀ b : ComposableArrows I 0) = SSet.yonedaEquiv s :=
      ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    exact (SSet.yonedaEquiv_const (X := nerve I) (ComposableArrows.mk₀ b)).trans hb
  rw [← hs]
  let ep := (fiber_isPullback p b).isoPullback
  let eq := (fiber_isPullback q b).isoPullback
  have hm : ep.hom ≫ baseChangeMap nerve_square (nervePoint b) =
      nerveOf (fiberMap b) ≫ eq.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangeMap_fst, ep, eq, IsPullback.isoPullback_hom_fst_assoc,
        IsPullback.isoPullback_hom_fst]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : baseChangeMap nerve_square (nervePoint b) = ep.inv ≫ nerveOf (fiberMap b) ≫ eq.hom := by
    rw [← hm, Iso.inv_hom_id_assoc]
  rw [h]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2
      (fiberMap_fibered b)) (isCartesianFibration_of_isIso _))

private theorem nerve_preserves_cartesian (e : (Δ[1] : SSet.{0}) ⟶ nerve Source)
    (he : IsCartesianEdge pn e) : IsCartesianEdge qn (e ≫ rn) := by
  have he' := (isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom _ e).1 he
  apply (isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom _ (e ≫ rn)).2
  have hmap : SSet.yonedaEquiv (e ≫ rn) =
      SSet.yonedaEquiv e ⋙ r.monotone.functor :=
    SSet.yonedaEquiv_comp _ _
  rw [hmap]
  change q.monotone.functor.IsStronglyCartesian
    (q.monotone.functor.map (r.monotone.functor.map (SSet.yonedaEquiv e).hom))
    (r.monotone.functor.map (SSet.yonedaEquiv e).hom)
  have hh : homOfLE (leOfHom (SSet.yonedaEquiv e).hom) = (SSet.yonedaEquiv e).hom :=
    Subsingleton.elim _ _
  rw [← hh] at he' ⊢
  exact preserves_cartesian _ he'

/-- A diagram satisfying the Cartesian analogues of all the hypotheses of
HTT 2.4.2.11 whose middle map is locally Cartesian and fails to be Cartesian. -/
public theorem exists_cartesianFibration_counterexample_of_fiberwise :
    ∃ (X Y S : SSet.{0}) (p : X ⟶ S) (q : Y ⟶ S) (r : X ⟶ Y) (w : r ≫ q = p),
      IsCartesianFibration p ∧ IsCartesianFibration q ∧ InnerFibration r ∧
      (∀ e : (Δ[1] : SSet.{0}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ r)) ∧
      (∀ s : (Δ[0] : SSet.{0}) ⟶ S, IsCartesianFibration (baseChangeMap w s)) ∧
      IsLocallyCartesianFibration r ∧ ¬ IsCartesianFibration r := by
  have hinner : InnerFibration rn := innerFibration_nerveMap _
  refine ⟨nerve Source, nerve Target, nerve I, pn, qn, rn, nerve_square,
    cartesian_projection, cartesian_targetProjection, hinner, nerve_preserves_cartesian,
    fiberCartesian, ?_, ?_⟩
  · exact isLocallyCartesianFibration_of_fiberwise nerve_square
      cartesian_projection.isLocallyCartesianFibration
      (fun e he ↦ (nerve_preserves_cartesian e
        (cartesian_projection.isCartesianEdge_of_isLocallyCartesianEdge he)).isLocallyCartesianEdge)
      (fun s ↦ (fiberCartesian s).isLocallyCartesianFibration)
  · intro h
    exact not_fibered ((isCartesianFibration_nerveMap_iff_isFibered _).1 h)

end HigherToposTheory
