module

public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.GroupoidRealizationSquare
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.CofinalComposition
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Giraud's axioms (iii) and (iv) in an ∞-topos

The implication (1) ⇒ (3) of [HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
(April 9, 2017, printed p. 529) for the axioms

* (iii) coproducts are disjoint (`IsInfinityTopos.hasDisjointCoproducts`);
* (iv) every groupoid object is effective (`IsInfinityTopos.isEffectiveGroupoid`).

The source derives them from condition (2) of Theorem 6.1.0.6 in the proof of
[HTT Proposition 6.1.3.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573) (printed p. 555).
Here the input is descent for small colimits in an ∞-topos (condition (4) of HTT Theorem 6.1.3.9,
`IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation`), with pullbacks and universal
colimits from HTT Proposition 6.1.3.10.

* For (iii), let `σ` be a pushout square with initial upper-left corner. In the arrow ∞-category,
  the transformation of pushout cones `ᾱ(t, i, j) = σ(min(t, i), j)` has target `σ`, and its source
  is the square that is constant in the first direction on the left edge of `σ`, which is a pushout.
  On the base horn its squares are degenerate or have three initial corners. These are pullbacks
  by HTT Lemma 6.1.3.6. Descent makes `ᾱ` Cartesian, and its square over the right edge is `σ`.
* For (iv), the terminal shift of a geometric realization of a groupoid object (HTT Lemma
  6.1.3.17) is a colimit with Cartesian restriction. Descent makes its square over degree zero a
  pullback, which is the criterion of HTT Proposition 6.1.2.11.

Both arguments are the printed proof of Proposition 6.1.3.19, with descent in an ∞-topos in place
of condition (2) of Theorem 6.1.0.6. All auxiliary declarations are private.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.ToposGiraudAxioms

open HigherToposTheory.DisjointCoproductPullback

/-! ### The interval -/

/-- The vertex `k` of `Δ¹`. -/
private abbrev vtx (k : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k

/-- Pointwise minimum `Δ¹ × Δ¹ → Δ¹`. -/
private def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun p ↦ stdSimplex.objMk
    ⟨fun k ↦ min (stdSimplex.asOrderHom p.1 k) (stdSimplex.asOrderHom p.2 k),
      fun _ _ h ↦ min_le_min ((stdSimplex.asOrderHom p.1).monotone h)
        ((stdSimplex.asOrderHom p.2).monotone h)⟩
  naturality _ _ _ := rfl

private theorem interval_hom_ext {Y : SSet.{u}} {f g : Y ⟶ Δ[1]}
    (h : ∀ (n : ℕ) (y : Y _⦋n⦌) (k : Fin (n + 1)), f.app _ y k = g.app _ y k) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro y
  exact stdSimplex.ext _ _ (h n y)

private theorem lift_const_one_minMap {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (SSet.const (vtx 1)) f ≫ minMap = f :=
  interval_hom_ext fun _ _ _ ↦ min_eq_right (Fin.le_last _)

private theorem lift_const_zero_minMap {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (SSet.const (vtx 0)) f ≫ minMap = SSet.const (vtx 0) :=
  interval_hom_ext fun _ _ _ ↦ min_eq_left (Fin.zero_le _)

private theorem lift_minMap_const_one {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (SSet.const (vtx 1)) ≫ minMap = f :=
  interval_hom_ext fun _ _ _ ↦ min_eq_left (Fin.le_last _)

private theorem lift_minMap_const_zero {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (SSet.const (vtx 0)) ≫ minMap = SSet.const (vtx 0) :=
  interval_hom_ext fun _ _ _ ↦ min_eq_right (Fin.zero_le _)

/-- Every endomorphism of `Δ¹` is constant or the identity. -/
private theorem interval_endo_cases (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    f = SSet.const (vtx 0) ∨ f = SSet.const (vtx 1) ∨ f = 𝟙 _ := by
  obtain ⟨i, hi⟩ := stdSimplex.objMk₁_surjective (n := 1) (SSet.yonedaEquiv f)
  have hf : f = SSet.yonedaEquiv.symm (stdSimplex.objMk₁ i) := by
    rw [hi, Equiv.symm_apply_apply]
  subst hf
  fin_cases i
  · right; left
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · right; right
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · left
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

/-- Every edge of `Λ²₀` factors through one of its two faces. -/
private theorem horn20_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    (∃ f : (Δ[1] : SSet.{u}) ⟶ Δ[1], e = f ≫ horn₂₀.ι₀₁) ∨
      ∃ f : (Δ[1] : SSet.{u}) ⟶ Δ[1], e = f ≫ horn₂₀.ι₀₂ := by
  have h := horn₂₀.isPushout.{u}.map ((evaluation _ (Type u)).obj (op ⦋1⦌))
  rcases Types.eq_or_eq_of_isPushout h (SSet.yonedaEquiv e) with ⟨x, hx⟩ | ⟨x, hx⟩
  · left
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx.symm
  · right
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx.symm

/-! ### Squares -/

variable {X : SSet.{u}}

/-- A square constant in its first coordinate is a pullback. -/
private theorem isPullbackSquare_snd_comp [X.Quasicategory] (h : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ h) := by
  rw [← isPullbackSquare_swap]
  have : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd _ _ ≫ h = fst _ _ ≫ h := by
    simp
  rw [this]
  exact SlicePullback.isPullbackSquare_fst h

/-- A square whose two sides through the initial corner start at an initial
object and which factors through the minimum is a pullback (strict initial
objects, HTT Lemma 6.1.3.6). -/
private theorem isPullbackSquare_minMap_comp [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X) (g : (Δ[1] : SSet.{u}) ⟶ X)
    (hg : LeanFormalizations.Quasicategories.IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g))) :
    IsPullbackSquare (minMap ≫ g) := by
  let A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry (minMap ≫ g)
  rw [← uncurry_curry (minMap ≫ g), ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  have hA1 : A ≫ arrowEndpoint X 1 = g := by
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc, lift_const_one_minMap,
      Category.id_comp]
  obtain ⟨B, hBEnd, hBBase, hB⟩ := hp.2 (A ≫ arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 2) ≫ A)
    (Category.assoc _ _ _)
  obtain ⟨t, ht₀, ht₁, ht⟩ := comparison_to_cartesian_square hp A B hBEnd hBBase hB
  have hEnds := corner_comparison_endpoints t
  have hCornerA : cornerPoint ≫ asCylinder A = stdSimplex.δ (1 : Fin 2) ≫ g := by
    rw [asCylinder, uncurry_curry]
    have : cornerPoint.{u} ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ minMap =
        stdSimplex.δ (1 : Fin 2) := by
      have hc : cornerPoint.{u} ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
          lift (SSet.const (vtx 0)) (SSet.const (vtx 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [cornerPoint, stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, hc, lift_const_zero_minMap, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, ← Category.assoc, Category.assoc cornerPoint, this]
  have hCornerB : LeanFormalizations.Quasicategories.IsInitial X (SSet.yonedaEquiv (cornerPoint ≫ asCylinder B)) := by
    let m := leftSide ≫ asCylinder B
    have hTarget : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) := by
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ leftSide ≫ asCylinder B) = _
      rw [← Category.assoc, ← bottomSide_source, Category.assoc, cylinder_horizontal 1 B,
        hBBase, hA1]
    have hmi : LeanFormalizations.Quasicategories.IsInitial X (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      have := edge_endpoint m (0 : Fin 2)
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) =
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at this
      rw [← this, hTarget]
      exact hg
    have hmj := isInitial_of_edge_to_isInitial hUniv m hmi
    have := edge_endpoint m (1 : Fin 2)
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) at this
    rw [← this] at hmj
    change LeanFormalizations.Quasicategories.IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ leftSide ≫ asCylinder B))
      at hmj
    rwa [leftSide_source_assoc] at hmj
  apply ht.2 (isEquivalenceEdge_of_initial_endpoints _ ?_ ?_)
  · rw [hEnds.1, ht₁, hCornerA]
    exact hg
  · rw [hEnds.2, ht₀]
    exact hCornerB

/-! ### Degenerate pushout squares -/

/-- Two maps from a join into `Δ¹` agree once they agree on both factors. -/
private theorem interval_join_hom_ext {K L : SSet.{u}} {f g : simplicialJoin K L ⟶ Δ[1]}
    (hL : simplicialJoinInl K L ≫ f = simplicialJoinInl K L ≫ g)
    (hR : simplicialJoinInr K L ≫ f = simplicialJoinInr K L ≫ g) : f = g := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 1).hom).1
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, hL, Category.assoc]
  · rw [← Category.assoc, hR, Category.assoc]

/-- The collapse `Δ¹ ⋆ Δ⁰ ≅ Δ² → Δ¹` identifying the last two vertices. -/
private noncomputable def coneCollapse : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫
    stdSimplex.map (SimplexCategory.σ 1)

private theorem inl_coneCollapse :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ coneCollapse = 𝟙 _ := by
  have h := congrArg (· ≫ stdSimplex.map (SimplexCategory.σ 1))
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 1 0)
  simp only [Category.assoc] at h
  refine h.trans ?_
  rw [← Functor.map_comp,
    show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ 1 = 𝟙 _ from by decide,
    CategoryTheory.Functor.map_id]

private theorem inr_coneCollapse :
    simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ coneCollapse = SSet.const (vtx 1) := by
  have h := congrArg (· ≫ stdSimplex.map (SimplexCategory.σ 1))
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 1 0)
  simp only [Category.assoc] at h
  refine h.trans ?_
  rw [← Functor.map_comp,
    show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ 1 = SimplexCategory.δ 0 from
      by decide]
  exact stdSimplex.δ_zero_eq_const

/-- The second projection of the base of the span cone. -/
private noncomputable abbrev spanSecond : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ snd _ _

private theorem inr_rightConeIso_snd :
    simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (vtx 1) := by
  have h := horn20RightConeIsoSquare_hom_inr.{u}
  have h' : simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom =
        (simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) ≫ squareIsoNerve.inv := by
    simp
  rw [← Category.assoc, h', h]
  erw [SSet.const_comp, SSet.const_comp]
  rfl

private theorem rightConeIso_snd :
    horn20RightConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
      simplicialJoinBifunctor.map (spanSecond ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse := by
  apply interval_join_hom_ext
  · rw [← Category.assoc (simplicialJoinInl _ _) (simplicialJoinBifunctor.map _),
      simplicialJoinInl_naturality, Category.assoc, inl_coneCollapse, Category.comp_id]
  · rw [← Category.assoc (simplicialJoinInr _ _) (simplicialJoinBifunctor.map _),
      simplicialJoinInr_naturality, Category.assoc, inr_coneCollapse, Category.id_comp,
      inr_rightConeIso_snd]

/-- The projection `Span → [1]` onto the second coordinate. -/
private def spanSecondFunctor : SpanPoset.{u} ⥤ ULift.{u} (Fin 2) where
  obj s := ⟨s.down.1.2⟩
  map {x y} h := homOfLE (show (⟨x.down.1.2⟩ : ULift.{u} (Fin 2)) ≤ ⟨y.down.1.2⟩ from
    have hxy : x ≤ y := leOfHom h
    hxy.2)

private theorem spanSecond_eq :
    spanSecond.{u} = horn20IsoNerveSpan.hom ≫ nerveMap spanSecondFunctor ≫
      (stdSimplex.isoNerve.{u} 1).inv := by
  have h := horn20RightConeIsoSquare_hom_inl.{u}
  rw [show spanSecond.{u} = (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
      squareIsoNerve.hom) ≫ squareIsoNerve.inv ≫ snd _ _ by simp, h, Category.assoc]
  congr 1

private theorem isCofinal_spanSecond : IsCofinal (spanSecond.{u}) := by
  rw [spanSecond_eq]
  refine (isCofinal_of_isIso _).comp (IsCofinal.comp ?_ (isCofinal_of_isIso _))
  refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
  let s : SpanPoset.{u} := ⟨⟨((0 : Fin 2), d.down), by simp⟩⟩
  let c : StructuredArrow d spanSecondFunctor.{u} := StructuredArrow.mk (Y := s) (𝟙 d)
  refine isWeaklyContractible_nerve_of_isInitial (c := c) ?_
  refine IsInitial.ofUniqueHom
    (fun Y ↦ StructuredArrow.homMk (homOfLE (show s ≤ Y.right from
      have h1 : d ≤ spanSecondFunctor.obj Y.right := leOfHom Y.hom
      ⟨Fin.zero_le _, h1⟩)) (Subsingleton.elim _ _))
    (fun _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _))

variable {X : SSet.{u}}

private theorem isColimitDiagram_coneCollapse_comp [X.Quasicategory] (h : (Δ[1] : SSet.{u}) ⟶ X) :
    IsColimitDiagram (coneCollapse ≫ h) := by
  apply (IsCofinal.isColimitDiagram_reindex_iff isCofinal_terminalEndpoint (coneCollapse ≫ h)).1
  change IsColimitDiagram (simplicialJoinBifunctor.map
    (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse ≫ h)
  have hc : simplicialJoinBifunctor.map
      (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse.{u} =
        SSet.const (vtx 1) := by
    apply interval_join_hom_ext
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, inl_coneCollapse,
        Category.comp_id, SSet.comp_const]
      exact stdSimplex.δ_zero_eq_const
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, inr_coneCollapse,
        SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, hc, SSet.const_comp]
  have key := isColimitDiagram_pointCone_of_isEquivalenceEdge
    (isEquivalenceEdge_const (h.app (op ⦋0⦌) (vtx 1)))
  rw [SSet.comp_const] at key
  exact key

/-- A square constant in its first coordinate is a pushout. -/
private theorem isPushoutSquare_snd_comp [X.Quasicategory] (h : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPushoutSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ h) := by
  have e : horn20RightConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ h =
      simplicialJoinBifunctor.map (spanSecond ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse ≫ h := by
    rw [← Category.assoc, rightConeIso_snd, Category.assoc]
  change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ snd _ _ ≫ h)
  rw [e]
  exact (IsCofinal.isColimitDiagram_reindex_iff isCofinal_spanSecond (coneCollapse ≫ h)).2
    (isColimitDiagram_coneCollapse_comp h)

/-! ### The transformation of the printed proof -/

/-- The cube `(t, i, j) ↦ (min(t, i), j)`. -/
private noncomputable def cube :
    (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ minMap) (snd _ _ ≫ snd _ _)

private theorem whiskerLeft_cube {Y : SSet.{u}} (γ : Y ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    ((Δ[1] : SSet.{u}) ◁ γ) ≫ cube =
      lift (lift (fst _ _) (snd _ _ ≫ γ ≫ fst _ _) ≫ minMap) (snd _ _ ≫ γ ≫ snd _ _) := by
  simp only [cube, comp_lift, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.whiskerLeft_snd]

/-- The left edge `j ↦ (0, j)` of the square. -/
private abbrev leftEdge : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (vtx 0)) (𝟙 _)

private theorem leftCylinderEndpoint_one_cube :
    leftCylinderEndpoint 1 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ cube = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cube, leftCylinderEndpoint, comp_lift, lift_fst, ← Category.assoc, lift_snd,
      Category.id_comp]
    exact lift_const_one_minMap _
  · simp [cube, leftCylinderEndpoint]

private theorem leftCylinderEndpoint_zero_cube :
    leftCylinderEndpoint 0 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ cube = snd _ _ ≫ leftEdge := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cube, leftCylinderEndpoint, comp_lift, lift_fst, ← Category.assoc, lift_snd,
      Category.id_comp, leftEdge]
    rw [lift_const_zero_minMap, SSet.comp_const]
  · simp [cube, leftCylinderEndpoint]

/-- The transformation `ᾱ(t, i, j) = σ(min(t, i), j)` of `Λ²₀`-cones. -/
private noncomputable def descentTransformation (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)

private theorem edge_descentTransformation (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone (Λ[2, 0] : SSet.{u})) :
    uncurry (e ≫ descentTransformation σ) =
      ((Δ[1] : SSet.{u}) ◁ (e ≫ horn20RightConeIsoSquare.hom)) ≫ cube ≫ σ := by
  have h : e ≫ descentTransformation σ =
      (e ≫ horn20RightConeIsoSquare.hom) ≫ curry (cube ≫ σ) := (Category.assoc _ _ _).symm
  rw [h, ← curry_natural_left, uncurry_curry]

private theorem isPullbackSquare_base_edge [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hσ : LeanFormalizations.Quasicategories.IsInitial X (upperLeftCorner σ))
    (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    IsPullbackSquare (((Δ[1] : SSet.{u}) ◁
      (e ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom)) ≫ cube ≫ σ) := by
  rcases horn20_edge_cases e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · have hγ : (f ≫ horn₂₀.ι₀₁) ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
        f ≫ upperSide := by
      rw [Category.assoc]
      exact congrArg (f ≫ ·) squareBase_first
    rw [hγ, ← Category.assoc, whiskerLeft_cube]
    simp only [Category.assoc, upperSide, lift_fst, lift_snd, Category.comp_id, SSet.comp_const]
    rcases interval_endo_cases f with rfl | rfl | rfl
    · rw [SSet.comp_const, lift_minMap_const_zero,
        show lift (SSet.const (vtx 0)) (SSet.const (vtx 0)) =
          snd (Δ[1] : SSet.{u}) Δ[1] ≫ lift (SSet.const (vtx 0)) (SSet.const (vtx 0)) by
          simp [SSet.comp_const], Category.assoc]
      exact isPullbackSquare_snd_comp _
    · rw [SSet.comp_const, lift_minMap_const_one,
        show lift (fst (Δ[1] : SSet.{u}) Δ[1]) (SSet.const (vtx 0)) =
          fst (Δ[1] : SSet.{u}) Δ[1] ≫ upperSide by simp [upperSide, SSet.comp_const],
        Category.assoc]
      exact SlicePullback.isPullbackSquare_fst _
    · rw [Category.comp_id,
        show lift (lift (fst (Δ[1] : SSet.{u}) Δ[1]) (snd _ _) ≫ minMap) (SSet.const (vtx 0)) =
          minMap ≫ upperSide by simp [upperSide, SSet.comp_const], Category.assoc]
      refine isPullbackSquare_minMap_comp hp hUniv _ ?_
      rw [← Category.assoc, upperSide_source]
      exact hσ
  · have hγ : (f ≫ horn₂₀.ι₀₂) ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
        f ≫ leftEdge := by
      rw [Category.assoc]
      exact congrArg (f ≫ ·) squareBase_second
    rw [hγ, ← Category.assoc, whiskerLeft_cube]
    simp only [Category.assoc, leftEdge, lift_fst, lift_snd, SSet.comp_const, Category.comp_id]
    rw [lift_minMap_const_zero,
      show lift (SSet.const (vtx 0)) (snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) =
        snd (Δ[1] : SSet.{u}) Δ[1] ≫ lift (SSet.const (vtx 0)) f by
        simp [SSet.comp_const], Category.assoc]
    exact isPullbackSquare_snd_comp _

/-- The base horn of the span cone has degreewise small simplices. -/
private theorem small_horn20 : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := fun d ↦
  small_of_injective (f := fun x : (Λ[2, 0] : SSet.{u}).obj d ↦
      ((stdSimplex.objEquiv x.1).toOrderHom : Fin _ → Fin 3))
    fun _ _ h ↦ Subtype.ext (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)))


/-- The printed argument for HTT Proposition 6.1.3.19 (iii), with descent assumed only for
transformations of pushout cones (`Λ²₀`-cones). -/
private theorem hasDisjointCoproducts_of_pushoutDescent [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hDesc : ∀ α : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsColimitDiagram (α ≫ arrowEndpoint X 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ α) →
      IsColimitDiagram (α ≫ arrowEndpoint X 0) → IsCartesianTransformation α) :
    HasDisjointCoproducts X := by
  intro σ hσ0 hσ
  have h1 : IsColimitDiagram (descentTransformation σ ≫ arrowEndpoint X 1) := by
    have e : descentTransformation σ ≫ arrowEndpoint X 1 = horn20RightConeIsoSquare.hom ≫ σ := by
      change (horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)) ≫ arrowEndpoint X 1 = _
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint 1 _),
        leftCylinderEndpoint_one_cube, Category.id_comp]
    exact (congrArg IsColimitDiagram e).mpr hσ
  have h0 : IsColimitDiagram (descentTransformation σ ≫ arrowEndpoint X 0) := by
    have e : descentTransformation σ ≫ arrowEndpoint X 0 =
        horn20RightConeIsoSquare.hom ≫ snd _ _ ≫ leftEdge ≫ σ := by
      change (horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)) ≫ arrowEndpoint X 0 = _
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint 0 _),
        leftCylinderEndpoint_zero_cube, Category.assoc]
    exact (congrArg IsColimitDiagram e).mpr (isPushoutSquare_snd_comp (leftEdge ≫ σ))
  have hK : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ descentTransformation σ) := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    have key := isPullbackSquare_base_edge hp hUniv σ hσ0 e
    rw [← Category.assoc e] at key
    exact (congrArg IsPullbackSquare
      (edge_descentTransformation σ (e ≫ simplicialJoinInl _ _))).mpr key
  have hα : IsCartesianTransformation (descentTransformation σ) := hDesc _ h1 hK h0
  have hEdge := (isCartesianTransformation_iff_cartesianEdges _).1 hα
    (rightSide ≫ horn20RightConeIsoSquare.inv)
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, edge_descentTransformation] at hEdge
  have h4 : ((Δ[1] : SSet.{u}) ◁
      ((rightSide ≫ horn20RightConeIsoSquare.inv) ≫ horn20RightConeIsoSquare.hom)) ≫ cube ≫ σ =
        σ := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, whiskerLeft_cube]
    simp only [rightSide, lift_fst, lift_snd, SSet.comp_const, Category.comp_id,
      lift_minMap_const_one, lift_fst_snd, Category.id_comp]
  exact h4 ▸ hEdge


/-- The opposite simplex nerve has degreewise `u`-small simplices at every ambient level. -/
private theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{w} (simplexCategoryNerve.{u}).op := by
  intro d
  change Small.{w} (ComposableArrows (AsSmall.{u} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{u} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun F := F ⋙ AsSmall.down
      invFun G := G ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }
  exact small_of_injective e.injective

/-- The initial simplicial set is degreewise small. -/
private theorem small_initial : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := fun d ↦
  small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1}))
    (fun x _ _ ↦ PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type u))).app d x))

end HigherToposTheory.ToposGiraudAxioms

namespace HigherToposTheory

open ToposGiraudAxioms

variable {X : SSet.{max (u + 1) v}}

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axiom (iii).** Coproducts in an ∞-topos are disjoint: every
pushout square whose upper-left corner is initial is a pullback square. The ambient universe
`max (u + 1) v` is arbitrary. -/
theorem IsInfinityTopos.hasDisjointCoproducts (hX : IsInfinityTopos.{u, v} X) :
    DisjointCoproductPullback.HasDisjointCoproducts X := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{max (u + 1) v}) := small_horn20
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{max (u + 1) v}) := small_initial
  exact hasDisjointCoproducts_of_pushoutDescent
    (hX.hasSmallUniversalColimits_anyUniverse (⊥_ SSet.{max (u + 1) v})).1
    (hX.hasSmallUniversalColimits_anyUniverse _)
    (fun _ h1 hK h0 ↦ (hX.isColimitDiagram_iff_isCartesianTransformation h1 hK).1 h0)

/-- In an ∞-topos, every geometric realization of a groupoid object is a Čech nerve (the printed
argument of HTT Proposition 6.1.3.19 (iv)). -/
theorem IsInfinityTopos.isCechNerve_of_isGeometricRealization (hX : IsInfinityTopos.{u, v} X)
    {U : SimplicialObjectIn X} {V : AugmentedSimplicialObjectIn X}
    (hV : IsGeometricRealization U V) (hU : IsGroupoidObject U) : IsCechNerve V := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op :=
    small_simplexCategoryNerve_op
  let α : simplicialRightCone (simplexCategoryNerve.{max (u + 1) v}).op ⟶
      (ihom (Δ[1] : SSet.{max (u + 1) v})).obj X :=
    simplicialObjectAugmentationIso.hom ≫ V.decalageTransformation
  have h₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫
      V.decalageTransformation ≫ arrowEndpoint X 1)
    rw [V.decalageTransformation_comp_arrowEndpoint_one, ← augmentedSimplicialObjectConeEquiv_apply]
    exact hV.2
  have h₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0) := by
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫
      V.decalageTransformation ≫ arrowEndpoint X 0)
    rw [V.decalageTransformation_comp_arrowEndpoint_zero,
      ← augmentedSimplicialObjectConeEquiv_apply]
    exact V.isGeometricRealization_decalage.2
  have hK : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ α) := by
    change IsCartesianTransformation (simplicialJoinInl _ _ ≫
      simplicialObjectAugmentationIso.hom ≫ V.decalageTransformation)
    rw [simplicialObjectAugmentationIso_inl_assoc, V.decalageTransformation_restrict]
    exact SimplicialObjectIn.isCartesianTransformation_terminalShift (hV.1.symm ▸ hU)
  have hα : IsCartesianTransformation α :=
    (hX.isColimitDiagram_iff_isCartesianTransformation h₁ hK).1 h₀
  have he := (isCartesianTransformation_iff_cartesianEdges α).1 hα
    (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
      simplicialObjectAugmentationIso.inv)
  have hEdge : (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
      simplicialObjectAugmentationIso.inv) ≫ α =
        augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
          V.decalageTransformation := by
    change (_ ≫ simplicialObjectAugmentationIso.inv) ≫ simplicialObjectAugmentationIso.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (isCechNerve_iff V).2
    ⟨hV.1.symm ▸ hU, (V.isCartesianEdge_decalage_augmentation_iff).1 (hEdge ▸ he)⟩

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axiom (iv).** Every groupoid object of an ∞-topos is
effective. The ambient universe `max (u + 1) v` is arbitrary. -/
theorem IsInfinityTopos.isEffectiveGroupoid (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op :=
    small_simplexCategoryNerve_op
  obtain ⟨q, hq, hcolim⟩ := IsInfinityTopos.admitsSmallColimits hX U
  let V := (augmentedSimplicialObjectConeEquiv X).symm q
  have hqV : augmentedSimplicialObjectConeEquiv X V = q := Equiv.apply_symm_apply _ _
  have hV : IsGeometricRealization U V := by
    refine ⟨?_, hqV.symm ▸ hcolim⟩
    rw [← augmentedSimplicialObjectConeEquiv_inl, hqV]
    exact hq
  exact ⟨V, hV, hX.isCechNerve_of_isGeometricRealization hV hU⟩

end HigherToposTheory
