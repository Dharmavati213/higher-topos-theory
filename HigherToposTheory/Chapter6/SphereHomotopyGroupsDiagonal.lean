module

public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter6.RelativeHomotopyGroups
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.IteratedConstantCones
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all LeanFormalizations.Quasicategories.PointOvercategoryFinal
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Homotopy groups of a morphism and of its diagonal
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom
  leftJoinExtensions leftJoinExtensionsProjection)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The diagonal of an object -/

section Diagonal

variable {D : SSet.{u}} [D.Quasicategory] {v : D _⦋0⦌}

/-- The constant cone on two points at `v` is `(k - 1)`-truncated in the slice if and only if `v` is
`k`-truncated. -/
private theorem isTruncatedObject_const_twoPoints_iff {k : ℤ} (hk : -1 ≤ k) :
    IsTruncatedObject k v ↔ IsTruncatedObject (k - 1) (coneSliceVertex
      (SSet.const v : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D)
        (SSet.comp_const (simplicialJoinInr _ _) v)) := by
  let P : SSet.{u} := Δ[0]
  let π := leftJoinExtensionsProjection (SSet.const v : P ⟶ D)
  let idV := LeanFormalizations.Quasicategories.pointOvercategoryIdentity v
  have hpush : IsPushout (initial.to P) (initial.to P) (coprod.inl : P ⟶ twoPoints) coprod.inr :=
    IsPushout.of_hasBinaryCoproduct' P P
  let pBot : (⊥_ SSet.{u}) ⟶ D := initial.to D
  have hpb := isPullback_simplicialOvercategoryRestrict_of_isPushout hpush
    (p := (SSet.const v : twoPoints ⟶ D)) (pB := (SSet.const v : P ⟶ D))
    (pD := (SSet.const v : P ⟶ D)) (pA := pBot) (SSet.comp_const _ v) (SSet.comp_const _ v)
    (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  have : IsIso (simplicialOvercategoryProjection pBot) :=
    isIso_simplicialOvercategoryProjection_of_isInitial
      (initialIsInitial : IsInitial (⊥_ SSet.{u})) pBot
  let e := simplicialOvercategoryIsoShared (SSet.const v : P ⟶ D)
  have hbot : simplicialOvercategoryRestrict (initial.to P) (initialIsInitial.hom_ext _ _) ≫
      simplicialOvercategoryProjection pBot = e.hom ≫ π := by
    rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryIsoShared_projection]
  have hpb' : IsPullback
      (simplicialOvercategoryRestrict (coprod.inl : P ⟶ twoPoints) (SSet.comp_const _ v) ≫ e.hom)
      (simplicialOvercategoryRestrict (coprod.inr : P ⟶ twoPoints) (SSet.comp_const _ v) ≫ e.hom)
      π π :=
    hpb.of_iso (Iso.refl _) e e (asIso (simplicialOvercategoryProjection pBot))
      (Category.id_comp _).symm (Category.id_comp _).symm hbot hbot
  have hid : e.hom.app (op ⦋0⦌) (overcategoryVertex (Edge.id v)) = idV := by
    have hid : SSet.yonedaEquiv.symm (Edge.id v).edge = SSet.const v := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) v,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have h : sharedOvercategoryVertex (Edge.id v) =
        LeanFormalizations.Quasicategories.pointOvercategoryIdentity v := by
      rw [sharedOvercategoryVertex, LeanFormalizations.Quasicategories.pointOvercategoryIdentity]
      congr 2
      rw [hid, SSet.comp_const]
    refine Eq.trans ?_ h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  let w := coneSliceVertex (SSet.const v : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D)
    (SSet.comp_const (simplicialJoinInr _ _) v)
  have hw (i : P ⟶ twoPoints) : (simplicialOvercategoryRestrict i (SSet.comp_const _ v)).app
      (op ⦋0⦌) w = overcategoryVertex (Edge.id v) := by
    rw [← coneSliceVertex_const]
    refine (constantSliceRestrict_coneSliceVertex i _).trans ?_
    congr 1
  have : (leftJoinExtensions (SSet.const v : P ⟶ D)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have hsnd : LeanFormalizations.Quasicategories.rightFibrations (pullback.snd π π) :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback π π)
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  have : InnerFibration (pullback.snd π π) := (innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hsnd)
  let : (pullback π π).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd π π)
  have hdiag : hpb'.isoPullback.hom.app (op ⦋0⦌) w =
      SSet.yonedaEquiv (pullback.lift (SSet.const idV) (SSet.const idV) rfl) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, hpb'.isoPullback_hom_fst, pullback.lift_fst, ← Category.assoc,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      erw [hw, hid]
      exact SSet.yonedaEquiv_symm_zero _
    · rw [Category.assoc, hpb'.isoPullback_hom_snd, pullback.lift_snd, ← Category.assoc,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      erw [hw, hid]
      exact SSet.yonedaEquiv_symm_zero _
  let : (simplicialOvercategory (SSet.const v : twoPoints ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine (isTruncatedObject_selfDiagonal_iff v hk).trans ?_
  rw [← hdiag]
  exact isTruncatedObject_iff_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso hpb'.isoPullback.hom) w

/-- **The diagonal criterion for objects.** Let `δ : v → v × v` be the diagonal of an object, given
as the constant map of the cotensor by two points. For `k ≥ -1`, the object `v` is `k`-truncated if
and only if `δ` is `(k - 1)`-truncated. In the slice over `y` this is
[HTT Lemma 5.5.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514). -/
theorem IsConstantConeMorphism.isTruncatedObject_iff_apexEdge
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶ D} (h : IsConstantConeMorphism v q κ)
    (hlim : IsLimitDiagram q) {k : ℤ} (hk : -1 ≤ k) :
    IsTruncatedObject k v ↔ IsTruncatedMorphism (k - 1) h.apexEdge := by
  let : (simplicialOvercategory (SSet.const v : twoPoints ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [isTruncatedObject_const_twoPoints_iff hk,
    ← isTruncatedMorphism_iff_of_edge h.map_projection_coneEdge_edge,
    ← (isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff]
  exact isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_of_isFinal _ (isFinal_coneSliceVertex hlim h.inr_comp_target)) _

end Diagonal

/-! ### Homotopy groups of the diagonal -/

section Shift

variable {C K L : SSet.{u}}

private theorem overcategoryVertex_eq_of_edge_eq {x x' y : C _⦋0⦌} {f : Edge x y} {f' : Edge x' y}
    (h : f.edge = f'.edge) : overcategoryVertex f = overcategoryVertex f' := by
  obtain rfl : x = x' := by rw [← f.src_eq, h, f'.src_eq]
  rw [Edge.ext h]

/-- **Iterated cotensors and base points.** Let `f : x ⟶ y` be a morphism and `δ : x ⟶ p` the
constant map of the cotensor `f ^ L` in the slice over `y`. Then the components of `δ ^ K` over `x`
are the components of `f ^ (K ⋆ L)` over `x`, evaluated at the same vertex of `K`, and the base
points agree. -/
theorem isRelativeCotensorComponents_apexEdge_iff [C.Quasicategory] {x y p : C _⦋0⦌} (f : Edge x y)
    {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex f) q κ) (hlim : IsLimitDiagram q)
    {δ : Edge x p} (hδ : δ.edge = (h.apexEdge.map (simplicialOvercategoryProjection _)).edge)
    (hR : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R)
    (k : K _⦋0⦌) {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsRelativeCotensorComponents (simplicialOvercategoryProjection _)
        (simplicialOvercategoryProjection_overcategoryVertex δ) k b ↔
      IsRelativeCotensorComponents (simplicialOvercategoryProjection _)
        (simplicialOvercategoryProjection_overcategoryVertex f)
          ((simplicialJoinInl K L).app (op ⦋0⦌) k) b := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q', κ', h', R, ρ, hρ, hq', hR', -, hκ'⟩ := h.exists_iterated_restrict hlim hR
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  obtain rfl : p = π.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) := by
    rw [← δ.tgt_eq, hδ, (h.apexEdge.map π).tgt_eq]
  let F := pointSliceMap π (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q))
  let : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) : (Δ[0] : SSet.{u}) ⟶ _)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) (SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q))) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hF : categoricalEquivalences F := categoricalEquivalences_sliceMapOfEq hπ _ rfl
  have hv : F.app (op ⦋0⦌) (overcategoryVertex h.apexEdge) = overcategoryVertex δ :=
    (pointSliceMap_overcategoryVertex _ _).trans (overcategoryVertex_eq_of_edge_eq hδ.symm)
  have h'' : IsConstantConeMorphism (overcategoryVertex δ) (q' ≫ F) (κ' ≫ F) := hv ▸ h'.comp F
  have h₁ : IsConstantConeMorphism x ((q' ≫ F) ≫ simplicialOvercategoryProjection _)
      ((κ' ≫ F) ≫ simplicialOvercategoryProjection _) := by
    have := h''.comp (simplicialOvercategoryProjection _)
    rwa [simplicialOvercategoryProjection_overcategoryVertex δ] at this
  have h₂ : IsConstantConeMorphism x (R ≫ π) (ρ ≫ π) := by
    have := hρ.comp π
    rwa [simplicialOvercategoryProjection_overcategoryVertex f] at this
  rw [isRelativeCotensorComponents_iff (isRightFibration_simplicialOvercategoryProjection _) _ k b
      h'' ((isLimitDiagram_comp_iff_of_categoricalEquivalences hF _).2 hq') h₁,
    isRelativeCotensorComponents_iff hπ _ _ b hρ hR' h₂]
  have key : (h₁.constantPoint k).edge =
      (h₂.constantPoint ((simplicialJoinInl K L).app (op ⦋0⦌) k)).edge := by
    refine h₁.constantPoint_edge_eq k h₂ _ ?_
    have hF' : F ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection _ ≫ π :=
      pointSliceMap_projection _ _
    have hk : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
        (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ simplicialJoinInl K L) =
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
          SSet.const ((simplicialJoinInl K L).app (op ⦋0⦌) k)) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
    rw [Category.assoc κ', hF', ← Category.assoc κ', hκ', ← hk]
    simp only [Category.assoc]
  exact ⟨fun hb ↦ hb.of_edge_eq key rfl, fun hb ↦ hb.of_edge_eq key.symm rfl⟩

/-- **HTT Remark 6.5.1.3, second part.** Let `f : x ⟶ y` be a morphism and let `δ : x ⟶ x ×_y x` be
its diagonal, given by a limit cone `q` on two copies of `f` in the slice over `y`. Then
`π_n(δ)` and `π_{n+1}(f)` are the same objects of the slice over `x`, with the same base points. -/
theorem isRelativeSphereHomotopyGroup_diagonal_iff [C.Quasicategory] {x y p : C _⦋0⦌} (f : Edge x y)
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex f) q κ) (hlim : IsLimitDiagram q)
    {δ : Edge x p} (hδ : δ.edge = (h.apexEdge.map (simplicialOvercategoryProjection _)).edge)
    {n : ℕ} (hR : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R)
    (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) (k' : (∂Δ[n + 1 + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsRelativeSphereHomotopyGroup δ n k b ↔ IsRelativeSphereHomotopyGroup f (n + 1) k' b := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let g := joinTwoPointsToSphere.{u} n
  have hg := weakEquivalence_joinTwoPointsToSphere.{u} n
  obtain ⟨R, hR, hRlim⟩ := hR
  have hR' : ∃ R' : simplicialJoin (Δ[0] : SSet.{u})
        (simplicialJoin (∂Δ[n + 1] : SSet.{u}) twoPoints) ⟶
          simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R' = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R' := by
    obtain ⟨ρ, hρ⟩ := hRlim.exists_isConstantConeMorphism hR
    exact ⟨_, (hρ.precomp g).inr_comp_target, hRlim.precomp_of_weakEquivalence hR g hg⟩
  refine (isRelativeCotensorComponents_apexEdge_iff f h hlim hδ hR' k b).trans
    (Iff.trans ?_ (isRelativeSphereHomotopyGroup_iff_of_basePoint f
      (g.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) k)) k' b))
  exact exists_congr fun T ↦ exists_congr fun B ↦ and_congr_left fun _ ↦
    (IsCotensorComponents.iff_of_weakEquivalence hg ⟨R, hR, hRlim⟩).symm

end Shift

end

end HigherToposTheory
