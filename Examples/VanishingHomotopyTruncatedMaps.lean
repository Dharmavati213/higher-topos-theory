module

import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.GrothendieckTopologies
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter2.StrongFinality

/-! Witnesses for the factorization of maps from a sphere cotensor to a discrete object.

- A `0`-truncated object whose homotopy group in degree zero is trivial receives at most one map
  from each object, up to homotopy. The factorization theorem identifies the two evaluations of
  the cotensor with the zero-sphere.
- In the quasicategory of spaces the discrete space with two points has a nontrivial homotopy
  group in degree zero, and its map to the point is not `1`-connective. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal boundaryLastVertex
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.Examples

noncomputable section

private theorem comp_eq_of_edge_eq {C : SSet.{u}} {x y z x' y' z' : C _⦋0⦌} {e₁ : Edge x y}
    {e₂ : Edge y z} {e₃ : Edge x z} {d₁ : Edge x' y'} {d₂ : Edge y' z'} {d₃ : Edge x' z'}
    (h₁ : e₁.edge = d₁.edge) (h₂ : e₂.edge = d₂.edge) (h₃ : e₃.edge = d₃.edge)
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) : homMk d₁ ≫ homMk d₂ = homMk d₃ := by
  have hx : x = x' := by rw [← e₁.src_eq, h₁, d₁.src_eq]
  have hy : y = y' := by rw [← e₁.tgt_eq, h₁, d₁.tgt_eq]
  have hz : z = z' := by rw [← e₂.tgt_eq, h₂, d₂.tgt_eq]
  subst hx hy hz
  rwa [← Edge.ext h₁, ← Edge.ext h₂, ← Edge.ext h₃]

private theorem const_boundaryLastVertex_zero :
    (SSet.const (boundaryLastVertex 0) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})) =
      boundaryOneInr := by
  rw [← cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι, boundaryOneInr_ι,
    stdSimplex.δ_zero_eq_const]
  rfl

private theorem boundaryOneInl_const {C : SSet.{u}} (x : C _⦋0⦌) :
    boundaryOneInl.{u} ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x :=
  SSet.comp_const _ _

private theorem boundaryOneInr_const {C : SSet.{u}} (x : C _⦋0⦌) :
    boundaryOneInr.{u} ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x :=
  SSet.comp_const _ _

/-- Two maps `z → x` form a cone with apex `z` on the constant zero-sphere at `x`. -/
private theorem exists_pair_cone {C : SSet.{u}} {x z : C _⦋0⦌} (f g : Edge z x) :
    ∃ w : (simplicialOvercategory (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C)) _⦋0⦌,
      (simplicialOvercategoryRestrict _ (boundaryOneInl_const x)).app (op ⦋0⦌) w =
          overcategoryVertex f ∧
        (simplicialOvercategoryRestrict _ (boundaryOneInr_const x)).app (op ⦋0⦌) w =
          overcategoryVertex g := by
  let i : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0] :=
    Subcomplex.isInitialBot.to _
  let r := i ≫ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hpb := isPullback_simplicialOvercategoryRestrict_of_isPushout isPushout_boundaryOne
    (boundaryOneInl_const x) (boundaryOneInr_const x) (pA := r) rfl rfl
  have : IsIso (simplicialOvercategoryProjection r) :=
    isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot r
  let l := hpb.lift (SSet.yonedaEquiv.symm (overcategoryVertex f))
    (SSet.yonedaEquiv.symm (overcategoryVertex g)) (by
      rw [← cancel_mono (simplicialOvercategoryProjection r), Category.assoc, Category.assoc,
        simplicialOvercategoryRestrict_projection,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryProjection_overcategoryVertex,
        simplicialOvercategoryProjection_overcategoryVertex])
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hpb.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hpb.lift_snd, Equiv.apply_symm_apply]

/-- For a cone on the constant sphere at `x`, the edge from the apex obtained by restriction to a
vertex of the sphere maps to the slice projection of the cone. -/
private theorem restrict_projection_edge {C : SSet.{u}} {x : C _⦋0⦌}
    (j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}))
    (hj : j ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x)
    {w v : (simplicialOvercategory (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C)) _⦋0⦌} (E : Edge w v)
    {a z : C _⦋0⦌} {f : Edge z x} {e : Edge a x}
    (hw : (simplicialOvercategoryRestrict j hj).app (op ⦋0⦌) w = overcategoryVertex f)
    (hv : (simplicialOvercategoryRestrict j hj).app (op ⦋0⦌) v = overcategoryVertex e)
    {l : Edge z a} (hl : (E.map (simplicialOvercategoryProjection _)).edge = l.edge) :
    homMk l ≫ homMk e = homMk f := by
  have h := overEdge_comp_homMk x (E.map (simplicialOvercategoryRestrict j hj))
  refine comp_eq_of_edge_eq ?_ ?_ ?_ h
  · rw [← hl]
    change ((simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryProjection _).app
      (op ⦋1⦌)) E.edge = _
    rw [simplicialOvercategoryRestrict_projection]
    rfl
  · rw [hv, overVertexEdgeStruct_overcategoryVertex_edge]
  · rw [hw, overVertexEdgeStruct_overcategoryVertex_edge]

/-- Every vertex of a point slice is given by an edge. -/
private theorem exists_edge_eq_overcategoryVertex {C : SSet.{u}} {a x : C _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (ha : (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = a) :
    ∃ e : Edge a x, v = overcategoryVertex e := by
  subst ha
  refine ⟨overVertexEdgeStruct x v, ?_⟩
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change _ = (simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge x v))
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

private theorem projection_restrict {C : SSet.{u}} {a x : C _⦋0⦌}
    {j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})}
    {hj : j ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x}
    {v : (simplicialOvercategory (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C)) _⦋0⦌} {e : Edge a x}
    (hv : (simplicialOvercategoryRestrict j hj).app (op ⦋0⦌) v = overcategoryVertex e) :
    (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = a := by
  rw [← simplicialOvercategoryProjection_overcategoryVertex e, ← hv,
    ← simplicialOvercategoryRestrict_projection j hj]
  rfl

/-- **A discrete object with trivial `π₀` is subterminal.** If `T` is `0`-truncated and its
homotopy group in degree zero is trivial, then any two maps into `T` agree in the homotopy
category. The two evaluations of the cotensor of `T` with the zero-sphere are identified by the
factorization theorem, and two maps `f g : z → T` form a cone on that sphere. -/
theorem homMk_eq_of_hasTrivialHomotopyGroup_zero {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {t : C _⦋0⦌} (ht : IsFinal C t)
    {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T) (h : HasTrivialHomotopyGroup T 0) {z : C _⦋0⦌}
    (f g : Edge z T) : homMk f = homMk g := by
  obtain ⟨q, hq, hlim, a, ev, hev, -⟩ := id h
  let v := coneVertex q hq
  have hvR : (simplicialOvercategoryRestrict _ (boundaryOneInr_const T)).app (op ⦋0⦌) v =
      overcategoryVertex ev := by
    have := restrict_coneVertex hq hev
    simpa only [const_boundaryLastVertex_zero] using this
  have hva := projection_restrict hvR
  -- The evaluation at the other vertex of the zero-sphere.
  obtain ⟨ev₁, hvL⟩ : ∃ ev₁ : Edge a T,
      (simplicialOvercategoryRestrict _ (boundaryOneInl_const T)).app (op ⦋0⦌) v =
        overcategoryVertex ev₁ :=
    exists_edge_eq_overcategoryVertex _ (by
      rw [← hva, ← simplicialOvercategoryRestrict_projection _ (boundaryOneInl_const T)]
      rfl)
  obtain ⟨hterm⟩ := (isHFinal_coneVertex hq hlim).isTerminal_homotopyCategory
  let := quasicategory_simplicialOvercategory (SSet.const T : (∂Δ[1] : SSet.{u}) ⟶ C)
  have pair {y : C _⦋0⦌} (d e : Edge y T) : ∃ l : HomotopyCategory.mk y ⟶ HomotopyCategory.mk a,
      l ≫ homMk ev₁ = homMk d ∧ l ≫ homMk ev = homMk e := by
    obtain ⟨w, hwL, hwR⟩ := exists_pair_cone d e
    obtain ⟨E, -⟩ := exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk w))
    let E' := E.map (simplicialOvercategoryProjection _)
    let l : Edge y a := Edge.mk E'.edge (E'.src_eq.trans (projection_restrict hwL))
      (E'.tgt_eq.trans hva)
    exact ⟨homMk l, restrict_projection_edge _ _ E hwL hvL rfl,
      restrict_projection_edge _ _ E hwR hvR rfl⟩
  obtain ⟨χ, hχ⟩ := h.exists_sphereEvaluation_comp_eq hp ht hq hlim hev hT (homMk ev₁)
  obtain ⟨c, hc₁, hc⟩ := pair (Edge.id T) (Edge.id T)
  have hid : χ = 𝟙 _ := by
    rw [← HomotopyCategory.homMk_id, ← hc₁, ← hχ, reassoc_of% hc, HomotopyCategory.homMk_id,
      Category.id_comp]
  rw [hid, Category.comp_id] at hχ
  obtain ⟨l, hl₁, hl⟩ := pair f g
  rw [← hl₁, ← hl, hχ]

/-! ### The two-point space -/

private abbrev twoPoints : SSet.{0} := (discreteKan Bool).obj

private theorem not_isHomotopyTruncated_twoPoints : ¬ IsHomotopyTruncated (-1) twoPoints := by
  intro h
  have h₀ : Subsingleton (ZerothHomotopy |twoPoints|) := by
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let label : π₀ twoPoints → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  have eq := (realizationComponentEquiv twoPoints).injective
    (h₀.elim (realizationComponentEquiv twoPoints (π₀.mk (show twoPoints _⦋0⦌ from false)))
      (realizationComponentEquiv twoPoints (π₀.mk (show twoPoints _⦋0⦌ from true))))
  exact Bool.false_ne_true (congrArg label eq)

/-- **The hypothesis on the homotopy group is needed.** The discrete space with two points is
`0`-truncated in the quasicategory of spaces, which has pullbacks and a final object. Its
homotopy group in degree zero is not trivial. Otherwise the identity would agree with a constant
map, and the space would be contractible. -/
theorem not_hasTrivialHomotopyGroup_twoPoints :
    IsTruncatedObject 0 (spaces.ofKan (discreteKan Bool)) ∧
      ¬ HasTrivialHomotopyGroup (spaces.ofKan (discreteKan Bool)) 0 := by
  have htr : IsTruncatedObject 0 (spaces.ofKan (discreteKan Bool)) :=
    (isTruncatedObject_spaces_iff 0 twoPoints).2 (isHomotopyTruncated_zero_const Bool)
  refine ⟨htr, fun h ↦ ?_⟩
  obtain ⟨hterm⟩ :=
    (SimplicialMap.isHFinal_of_isFinal isFinal_onePointSpace.{0}).isTerminal_homotopyCategory
  let c : Edge (spaces.ofKan onePointSpace.{0}) (spaces.ofKan (discreteKan Bool)) :=
    spacesEdge (SSet.const (show twoPoints _⦋0⦌ from true))
  obtain ⟨r, hr⟩ : ∃ r : Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan (discreteKan Bool)),
      homMk r = hterm.from _ ≫ homMk c :=
    exists_edge_of_homotopyCategory_hom
      (hterm.from (HomotopyCategory.mk (spaces.ofKan (discreteKan Bool))) ≫ homMk c)
  let i : HomotopyCategory.mk (spaces.ofKan onePointSpace.{0}) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan Bool)) :=
    ⟨homMk c, hterm.from _, hterm.hom_ext _ _, by
      rw [← hr, homMk_eq_of_hasTrivialHomotopyGroup_zero spaces_arrowTarget_isCartesianFibration
        isFinal_onePointSpace.{0} htr h r (Edge.id _), HomotopyCategory.homMk_id]⟩
  exact not_isHomotopyTruncated_twoPoints ((isTruncatedObject_spaces_iff (-1) twoPoints).1
    (((isTruncatedObject_iff_of_iso i (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{0})).mono (by decide)))

/-- The two-point space is not connected: no map from it to the point is `1`-connective. -/
theorem not_isNConnective_one_twoPoints
    (f : Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan onePointSpace.{0})) :
    ¬ IsNConnective (1 : WithBot (WithTop ℕ)) f := fun hf ↦
  not_hasTrivialHomotopyGroup_twoPoints.2
    (hf.hasTrivialHomotopyGroup_source isFinal_onePointSpace.{0} (k := 0) (by decide))

end

end HigherToposTheory.Examples
