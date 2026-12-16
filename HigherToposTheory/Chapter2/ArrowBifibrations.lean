/-
The duality argument for the last outer horn prism follows the proof of
hasLift_lastOuterHorn_of_invStruct in LeanFormalizations/Quasicategories/LastOuterHornFilling.lean
and the construction of opHornIso in LeanFormalizations/Quasicategories/FibrationDuality.lean. The
gluing of a cylinder with its two ends follows the proof of
exists_cylinder_firstHornExtension_fixedSource in
LeanFormalizations/Quasicategories/CylinderMappingFiberKan.lean. All three are at
8ee304188d38b22d3972836a7a7f75c9c4a04c41. The shared reversal argument in turn follows Brendan
Murphy's Apache-2.0 atoms-formal development (github.com/Shamrock-Frost/atoms-formal,
Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Op.lean) at commit
`e37fd87c8cbf74b8447e5bdc11080afe75447019`, as recorded in LastOuterHornFilling.lean.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.Bifibrations
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.FirstOuterHornPrism
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.EdgeTransport
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Arrow bifibrations

HTT Proposition 2.4.7.10 and Corollaries 2.4.7.11 and 2.4.7.12 (April 9, 2017, printed
pp. 142–143, [PDF pp. 160–161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=160)).

## Proposition 2.4.7.10

An inner fibration `q : M ⟶ Δ¹` is a correspondence from `C = q⁻¹{0}` to `D = q⁻¹{1}`, the actual
pullbacks along the two vertices (`correspondenceFiber`). Its simplicial set of sections
`Map_{Δ¹}(Δ¹, M)` is the shared `sectionSpace q (𝟙 Δ¹)`, the actual fiber of
`Fun(Δ¹, M) ⟶ Fun(Δ¹, Δ¹)` over the identity (`correspondenceSections`). Evaluation at the two
vertices gives `correspondenceEndpoints q : Map_{Δ¹}(Δ¹, M) ⟶ D × C`, which is a bifibration
(`isBifibration_correspondenceEndpoints`).

We follow the source proof. A `k`-simplex of `Map_{Δ¹}(Δ¹, M)` is a cylinder `Δᵏ × Δ¹ ⟶ M` over
`Δ¹` (`sectionsCylinder`), so a horn `Λⁿᵢ` of sections over a simplex of `D × C` is a lifting
problem for `q` against `(Λⁿᵢ × Δ¹) ∪ (Δⁿ × ∂Δ¹) ⊆ Δⁿ × Δ¹`.
* For `0 < i < n` this inclusion is inner anodyne (Mathlib).
* For `i = 0`, the edge `Δ^{0,1} × {0}` lies in `C`. If its image is degenerate, the shared
  relative prism theorem `hasLift_firstOuterHornPrism_of_invStruct` solves the problem. It
  attaches inner horns and first outer horns whose initial edge is this edge, and fills the
  latter by Joyal's theorem (Proposition 1.2.4.3). The source attaches the `n + 1` top simplices
  of the prism one at a time, each along a horn. For `n ≥ 2` this is not possible in any order:
  the simplices of `Δ^{1,…,n} × Δ¹` off its boundary are missing at the start, and some step adds
  two new faces of dimension `n`. The shared theorem uses a regular pairing from Mathlib, which
  also attaches these lower-dimensional cells.
* For `i = n`, the edge `Δ^{n-1,n} × {1}` lies in `D`. The source calls this case dual. We obtain
  `hasLift_lastOuterHornPrism_of_invStruct` from the first outer horn case by reversing the order
  of both factors.

The order of the factors differs from the source. The source states the result for the map to
`C × D` and, in its proof, takes the first condition of Definition 2.4.7.2 over a degenerate edge of
the first factor. Definition 2.4.7.2 asks for a degenerate edge of the second factor there, and a
bifibration is covariant in the first factor. The evaluation map is covariant in the target and
contravariant in the source, so it is a bifibration over `D × C`. Over `C × D` the first condition
fails already for the arrows of `Δ¹` (Corollary 2.4.7.11 with `C = Δ¹`): the edge `0 ⟶ 1` in the
source factor, paired with the identity of `0` in the target factor, does not lift from the
constant arrow at `0`. Corollary 2.4.7.12 and its use of Lemma 2.4.7.5 agree with the order
`D × C`. This correction is hub issue #1869.

## Corollary 2.4.7.11

For an ∞-category `C`, evaluation at the target and at the source is a bifibration
`Fun(Δ¹, C) ⟶ C × C` (`isBifibration_arrowEndpoint`). As in the source, this is Proposition
2.4.7.10 for the correspondence `C × Δ¹ ⟶ Δ¹`. We identify `Fun(Δ¹, C)` with the sections of
`C × Δ¹ ⟶ Δ¹` (`arrowSectionsIso`) and both fibers with `C` (`productFiberIso`). Bifibrations
are stable under base change along a product map (`IsBifibration.of_isPullback`), in particular
under isomorphisms.

## Corollary 2.4.7.12

For a map `f : C ⟶ D` between ∞-categories, `X = Fun(Δ¹, D) ×_{Fun({1}, D)} C` is the actual
pullback of evaluation at the target along `f` (`arrowTargetPullback`). We write `D` for
`Fun({0}, D)` and `Fun({1}, D)`, through evaluation at the vertex. The source projection
`p : X ⟶ D` is a Cartesian fibration (`isCartesianFibration_arrowTargetPullbackSource`). The
`p`-Cartesian edges of `X` are exactly those that `X ⟶ C` sends to equivalences
(`isCartesianEdge_arrowTargetPullbackSource_iff_isIso`). As in the source, `X ⟶ C × D` is a base
change of the bifibration of Corollary 2.4.7.11 along `f × 𝟙`
(`isBifibration_arrowTargetPullbackProj`), and Lemma 2.4.7.5 applies.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
  CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories (arrowEndpoint boundaryEndpointSimplex
  boundaryOneFamily boundaryOneFamily_app_endpoint boundaryOne_is_endpoint edgeSectionEvaluation
  edgeSectionEvaluation_fst_eq_family firstOuterHornPrismCorner firstOuterHornPrismCorner_val
  hasLift_firstOuterHornPrism_of_invStruct hasLift_of_reindexed_op_iff
  innerFibrations_iff_op_innerFibrations leftCylinderEndpoint nonempty_invStruct_op
  pullback_fst_after_point_cast quasicategory_op sectionSpace sectionSpaceHomEquiv
  yonedaEquiv_opEdgeMap)

/-! ### The last outer horn prism -/

/-- The edge `(m, n + 1) ⟶ (m + 1, n + 1)` in the boundary arm of the last outer horn prism
`(Λ^{m+1}_{m+1} × Δ^{n+1}) ∪ (Δ^{m+1} × ∂Δ^{n+1}) ⊆ Δ^{m+1} × Δ^{n+1}`. -/
def lastOuterHornPrismCorner (m n : ℕ) :
    ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1)) : SSet.{u}) _⦋1⦌ := by
  let x := stdSimplex.objEquiv.symm
    (SimplexCategory.mkOfLe (Fin.last m).castSucc (Fin.last (m + 1)) (Fin.le_last _))
  let y := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
  refine ⟨(x, y), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩
  intro hy
  obtain ⟨i, hi⟩ := hy 0
  have hx : ∀ k : Fin 2, (y : (Δ[n + 1] : SSet.{u}) _⦋1⦌) k = Fin.last (n + 1) := fun _ ↦ rfl
  exact Fin.last_pos.ne (hi.symm.trans (hx i))

/-- The reversal of both factors identifies `Δ^{m+1} × Δ^{n+1}` with its opposite. -/
private def prismOpIso (m n : ℕ) :
    ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n + 1]).op ≅ (Δ[m + 1] : SSet.{u}) ⊗ Δ[n + 1] :=
  (Functor.Monoidal.μIso opFunctor _ _).symm ≪≫
    (stdSimplex.opIso ⦋m + 1⦌ ⊗ᵢ stdSimplex.opIso ⦋n + 1⦌)

private theorem preimage_prismOpIso (m n : ℕ) :
    ((horn.{u} (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).op.preimage
      (prismOpIso m n).inv = (horn (m + 1) 0).unionProd (boundary (n + 1)) := by
  simp only [prismOpIso, Iso.trans_inv, Iso.symm_inv, tensorIso_inv,
    Functor.Monoidal.μIso_hom]
  rw [Subcomplex.preimage_comp, Subcomplex.preimage_op_unionProd, Subcomplex.preimage_unionProd,
    op_boundary, op_horn, Fin.rev_last]

/-- The opposite of the last outer horn prism inclusion is the first outer horn prism
inclusion. -/
private def opLastOuterHornPrismIso (m n : ℕ) :
    Arrow.mk (opFunctor.{u}.map
      ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).ι) ≅
      Arrow.mk ((horn.{u} (m + 1) 0).unionProd (boundary (n + 1))).ι := by
  let e := prismOpIso.{u} m n
  let A := ((horn.{u} (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).op
  let B := A.preimage e.inv
  let j : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ e.hom) (by
      rw [← Subcomplex.image_eq_range, ← Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hj : j ≫ B.ι = A.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hk : A.fromPreimage e.inv ≫ A.ι = B.ι ≫ e.inv := Subcomplex.fromPreimage_ι _ _
  let e' : (A : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := j
      inv := A.fromPreimage e.inv
      hom_inv_id := (cancel_mono A.ι).1 (by
        rw [Category.assoc, hk, ← Category.assoc, hj, Category.assoc]
        simp)
      inv_hom_id := (cancel_mono B.ι).1 (by
        rw [Category.assoc, hj, ← Category.assoc, hk, Category.assoc]
        simp) }
  change Arrow.mk A.ι ≅ Arrow.mk ((horn.{u} (m + 1) 0).unionProd (boundary (n + 1))).ι
  exact Arrow.isoMk' A.ι _ (e' ≪≫ Subcomplex.eqToIso (preimage_prismOpIso m n)) e (by
    rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, hj])

private theorem opLastOuterHornPrismIso_inv_right (m n : ℕ) :
    (opLastOuterHornPrismIso.{u} m n).inv.right = (prismOpIso m n).inv :=
  rfl

/-- The reversal of the first corner `(0, 0) ⟶ (1, 0)` is the last corner
`(m, n + 1) ⟶ (m + 1, n + 1)`. -/
private theorem firstCorner_opLastOuterHornPrismIso_inv_left (m n : ℕ) :
    yonedaEquiv.symm (firstOuterHornPrismCorner.{u} m n) ≫
        (opLastOuterHornPrismIso m n).inv.left =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (yonedaEquiv.symm (lastOuterHornPrismCorner m n)) := by
  let j := ((horn.{u} (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).ι
  have : Mono (opFunctor.map j) := inferInstanceAs (Mono (opEquivalence.functor.map j))
  apply (cancel_mono (opFunctor.map j)).1
  have hSq := Arrow.w (opLastOuterHornPrismIso.{u} m n).inv
  dsimp only [Arrow.mk_hom] at hSq
  rw [Category.assoc, hSq, opLastOuterHornPrismIso_inv_right, Category.assoc,
    ← Functor.map_comp]
  apply yonedaEquiv.injective
  rw [yonedaEquiv_opEdgeMap, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  have key : opObjEquiv (((Λ[m + 1, 0].unionProd ∂Δ[n + 1]).ι ≫ (prismOpIso m n).inv).app
      (op ⦋1⦌) (firstOuterHornPrismCorner m n)) =
      (opObjEquiv (stdSimplex.opObjEquiv.symm (firstOuterHornPrismCorner.{u} m n).1.1),
        opObjEquiv (stdSimplex.opObjEquiv.symm (firstOuterHornPrismCorner.{u} m n).1.2)) := rfl
  have key' : opObjEquiv (opObjEquiv.symm (j.app (op ⦋1⦌) (lastOuterHornPrismCorner m n))) =
      (lastOuterHornPrismCorner.{u} m n).1 := rfl
  apply opObjEquiv.injective
  rw [key, key', firstOuterHornPrismCorner_val]
  apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;>
    rw [stdSimplex.opObjEquiv_opObjEquiv_symm_apply] <;> apply Fin.ext
  · change m + 2 - (1 + 1) = m
    omega
  · change m + 2 - (0 + 1) = m + 1
    omega
  · change n + 2 - (0 + 1) = n + 1
    omega
  · change n + 2 - (0 + 1) = n + 1
    omega

/-- Inverse data for the last corner give inverse data for the first corner of the opposite
prism. -/
private theorem firstCorner_invStruct_of_op {X : SSet.{u}} (m n : ℕ)
    (f : ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1)) : SSet.{u}) ⟶ X)
    (hf : Nonempty (Edge.mk' (f.app (op ⦋1⦌) (lastOuterHornPrismCorner m n))).InvStruct) :
    Nonempty (Edge.mk' (((opLastOuterHornPrismIso m n).inv.left ≫ opFunctor.map f).app
      (op ⦋1⦌) (firstOuterHornPrismCorner m n))).InvStruct := by
  have h : ((opLastOuterHornPrismIso m n).inv.left ≫ opFunctor.map f).app (op ⦋1⦌)
      (firstOuterHornPrismCorner m n) =
        opObjEquiv.symm (f.app (op ⦋1⦌) (lastOuterHornPrismCorner m n)) := by
    have h₁ := congrArg yonedaEquiv
      (congrArg (· ≫ opFunctor.map f) (firstCorner_opLastOuterHornPrismIso_inv_left.{u} m n))
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, yonedaEquiv_opEdgeMap,
      yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h₁
    exact h₁
  rw [h]
  exact nonempty_invStruct_op _ hf

/-- The dual of `hasLift_firstOuterHornPrism_of_invStruct`. A last outer horn by a
positive-dimensional boundary, `(Λ^{m+1}_{m+1} × Δ^{n+1}) ∪ (Δ^{m+1} × ∂Δ^{n+1})`, lifts along an
inner fibration over an ∞-category when the given map carries the corner edge
`(m, n + 1) ⟶ (m + 1, n + 1)` to an equivalence. The proof reverses the order of both factors,
which turns the problem into the first outer horn case for the opposite fibration. -/
theorem hasLift_lastOuterHornPrism_of_invStruct {X Y : SSet.{u}} [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] (m n : ℕ)
    {f : ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1)) : SSet.{u}) ⟶ X}
    {g : (Δ[m + 1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Y}
    (sq : CommSq f ((horn (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).ι q g)
    (hf : Nonempty (Edge.mk' (f.app (op ⦋1⦌) (lastOuterHornPrismCorner m n))).InvStruct) :
    sq.HasLift := by
  let e := opLastOuterHornPrismIso.{u} m n
  let j := ((horn.{u} (m + 1) (Fin.last (m + 1))).unionProd (boundary (n + 1))).ι
  let k := ((horn.{u} (m + 1) 0).unionProd (boundary (n + 1))).ι
  let f' := e.inv.left ≫ opFunctor.map f
  let g' := e.inv.right ≫ opFunctor.map g
  let : Y.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map q) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations q).1 (mem_innerFibrations q))
  have hInvSquare : e.inv.left ≫ opFunctor.map j = k ≫ e.inv.right := Arrow.w e.inv
  have hSq : f ≫ q = j ≫ g := sq.w
  have sq' : CommSq f' k (opFunctor.map q) g' := ⟨by
    dsimp only [f', g']
    rw [Category.assoc, ← Functor.map_comp, hSq, Functor.map_comp, ← Category.assoc,
      hInvSquare, Category.assoc]⟩
  exact (hasLift_of_reindexed_op_iff e sq sq').1
    (hasLift_firstOuterHornPrism_of_invStruct (opFunctor.map q) m n sq'
      (firstCorner_invStruct_of_op m n f hf))

/-! ### Cylinders on horns with prescribed ends -/

/-- A cylinder `c : Λ^{n+1}_k × Δ¹ ⟶ X` whose ends extend to simplices `src` and `tgt`, glued with
them into a map out of `(Λ^{n+1}_k × Δ¹) ∪ (Δ^{n+1} × ∂Δ¹)`. -/
private def gluedCylinder {X : SSet.{u}} (n : ℕ) (k : Fin (n + 2))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt) :
    ((horn (n + 1) k).unionProd (boundary 1) : SSet.{u}) ⟶ X :=
  (Subcomplex.unionProd.isPushout (horn (n + 1) k) (boundary 1)).desc
    (boundaryOneFamily src tgt) c (by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, s⟩
      let v : Fin 2 := (stdSimplex.asOrderHom s.1) 0
      have hs : s = boundaryEndpointSimplex v := boundaryOne_is_endpoint s
      change (boundaryOneFamily src tgt).app d ((horn (n + 1) k).ι.app d a, s) =
        c.app d (a, s.1)
      rw [hs, boundaryOneFamily_app_endpoint src tgt v]
      by_cases hv : v = 0
      · rw [hv]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) a).symm
      · have hv' : v = 1 := by omega
        rw [hv']
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a).symm)

private theorem ι₂_gluedCylinder {X : SSet.{u}} (n : ℕ) (k : Fin (n + 2))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt) :
    Subcomplex.unionProd.ι₂ _ _ ≫ gluedCylinder n k src tgt c h₀ h₁ = c :=
  (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _

private theorem ι₁_gluedCylinder {X : SSet.{u}} (n : ℕ) (k : Fin (n + 2))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt) :
    Subcomplex.unionProd.ι₁ _ _ ≫ gluedCylinder n k src tgt c h₀ h₁ =
      boundaryOneFamily src tgt :=
  (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _

/-- The glued map on an edge `(z, i)` of the arm `Δ^{n+1} × ∂Δ¹`. -/
private theorem gluedCylinder_app_endpoint {X : SSet.{u}} (n : ℕ) (k : Fin (n + 2))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt)
    {d : SimplexCategoryᵒᵖ} (z : (Δ[n + 1] : SSet.{u}).obj d) (i : Fin 2) :
    (gluedCylinder n k src tgt c h₀ h₁).app d
        ((Subcomplex.unionProd.ι₁ _ _).app d (z, boundaryEndpointSimplex i)) =
      (if i = 0 then src else tgt).app d z := by
  rw [← boundaryOneFamily_app_endpoint src tgt i z,
    ← ι₁_gluedCylinder n k src tgt c h₀ h₁]
  rfl

/-- A map `d : Δ^{n+1} × Δ¹ ⟶ X` extending the glued map extends the cylinder and has the
prescribed ends. -/
private theorem gluedCylinder_extension {X : SSet.{u}} (n : ℕ) (k : Fin (n + 2))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt)
    (d : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hd : ((horn (n + 1) k).unionProd (boundary 1)).ι ≫ d = gluedCylinder n k src tgt c h₀ h₁) :
    (horn (n + 1) k).ι ▷ Δ[1] ≫ d = c ∧ ι₀ ≫ d = src ∧ ι₁ ≫ d = tgt := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hd, ι₂_gluedCylinder]
  all_goals
    apply SSet.hom_ext
    intro e
    apply ConcreteCategory.hom_ext
    intro z
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hd e)
      ((Subcomplex.unionProd.ι₁ _ _).app e (z, boundaryEndpointSimplex 0))).trans
      (gluedCylinder_app_endpoint n k src tgt c h₀ h₁ z 0)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hd e)
      ((Subcomplex.unionProd.ι₁ _ _).app e (z, boundaryEndpointSimplex 1))).trans
      (gluedCylinder_app_endpoint n k src tgt c h₀ h₁ z 1)

/-- The glued map lies over a base map `b : Δ^{n+1} × Δ¹ ⟶ Y` when the cylinder and its ends do. -/
private theorem gluedCylinder_commSq {X Y : SSet.{u}} (q : X ⟶ Y) (n : ℕ) (k : Fin (n + 2))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt)
    (b : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) (hc : c ≫ q = (horn (n + 1) k).ι ▷ Δ[1] ≫ b)
    (hsrc : src ≫ q = ι₀ ≫ b) (htgt : tgt ≫ q = ι₁ ≫ b) :
    CommSq (gluedCylinder n k src tgt c h₀ h₁) ((horn (n + 1) k).unionProd (boundary 1)).ι q b :=
  ⟨by
    apply (Subcomplex.unionProd.isPushout (horn (n + 1) k) (boundary 1)).hom_ext
    · apply SSet.hom_ext
      intro e
      apply ConcreteCategory.hom_ext
      rintro ⟨z, s⟩
      let v : Fin 2 := (stdSimplex.asOrderHom s.1) 0
      have hs : s = boundaryEndpointSimplex v := boundaryOne_is_endpoint s
      rw [hs]
      change q.app e ((gluedCylinder n k src tgt c h₀ h₁).app e
          ((Subcomplex.unionProd.ι₁ _ _).app e (z, boundaryEndpointSimplex v))) =
        b.app e (z, (boundaryEndpointSimplex v).1)
      rw [gluedCylinder_app_endpoint]
      by_cases hv : v = 0
      · rw [ite_eq_left hv, hv]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hsrc e) z
      · have hv' : v = 1 := by omega
        rw [ite_eq_right hv, hv']
        exact ConcreteCategory.congr_hom (NatTrans.congr_app htgt e) z
    · rw [← Category.assoc, ι₂_gluedCylinder, hc, ← Subcomplex.unionProd.ι₂_ι_assoc]⟩

/-- A cylinder on an inner horn whose ends extend to the whole simplex extends to a cylinder on
the simplex over any compatible base, along an inner fibration. This is the lifting property of
the inner anodyne inclusion `(Λ^{n+1}_k × Δ¹) ∪ (Δ^{n+1} × ∂Δ¹) ⊆ Δ^{n+1} × Δ¹`. -/
theorem exists_cylinder_innerHornExtension {X Y : SSet.{u}} (q : X ⟶ Y) [InnerFibration q]
    (n : ℕ) (k : Fin (n + 2)) (hk₀ : 0 < k) (hkn : k < Fin.last (n + 1))
    (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X) (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ tgt)
    (b : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) (hc : c ≫ q = (horn (n + 1) k).ι ▷ Δ[1] ≫ b)
    (hsrc : src ≫ q = ι₀ ≫ b) (htgt : tgt ≫ q = ι₁ ≫ b) :
    ∃ d : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (horn (n + 1) k).ι ▷ Δ[1] ≫ d = c ∧ ι₀ ≫ d = src ∧ ι₁ ≫ d = tgt ∧ d ≫ q = b := by
  have sq := gluedCylinder_commSq q n k src tgt c h₀ h₁ b hc hsrc htgt
  have hAn := prodStdSimplex.innerAnodyneExtensions_unionProd_ι k hk₀ hkn 1
  obtain ⟨l⟩ := ((hAn q (mem_innerFibrations q)).sq_hasLift sq).exists_lift
  obtain ⟨e₁, e₂, e₃⟩ := gluedCylinder_extension n k src tgt c h₀ h₁ l.l l.fac_left
  exact ⟨l.l, e₁, e₂, e₃, l.fac_right⟩

private theorem firstOuterHornPrismCorner_eq (n : ℕ) :
    firstOuterHornPrismCorner.{u} n 0 = (Subcomplex.unionProd.ι₁ _ _).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)),
        boundaryEndpointSimplex 0) := by
  apply Subtype.ext
  rw [firstOuterHornPrismCorner_val]
  refine Prod.ext rfl ?_
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem lastOuterHornPrismCorner_eq (n : ℕ) :
    lastOuterHornPrismCorner.{u} n 0 = (Subcomplex.unionProd.ι₁ _ _).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1))
        (Fin.le_last _)), boundaryEndpointSimplex 1) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- A cylinder on a first outer horn whose ends extend to the whole simplex extends to a cylinder
on the simplex over any compatible base, along an inner fibration over an ∞-category, when the
initial edge `Δ^{0,1}` of the source end is an equivalence. -/
theorem exists_cylinder_firstHornExtension {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    [InnerFibration q] (n : ℕ) (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (c : (Λ[n + 1, 0] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) 0).ι ≫ src) (h₁ : ι₁ ≫ c = (horn (n + 1) 0).ι ≫ tgt)
    (b : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) (hc : c ≫ q = (horn (n + 1) 0).ι ▷ Δ[1] ≫ b)
    (hsrc : src ≫ q = ι₀ ≫ b) (htgt : tgt ≫ q = ι₁ ≫ b)
    (he : Nonempty (Edge.mk' (yonedaEquiv (stdSimplexInitialEdge n ≫ src))).InvStruct) :
    ∃ d : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (horn (n + 1) 0).ι ▷ Δ[1] ≫ d = c ∧ ι₀ ≫ d = src ∧ ι₁ ≫ d = tgt ∧ d ≫ q = b := by
  have sq := gluedCylinder_commSq q n 0 src tgt c h₀ h₁ b hc hsrc htgt
  have hCorner : (gluedCylinder n 0 src tgt c h₀ h₁).app (op ⦋1⦌)
      (firstOuterHornPrismCorner n 0) = yonedaEquiv (stdSimplexInitialEdge n ≫ src) := by
    rw [firstOuterHornPrismCorner_eq, gluedCylinder_app_endpoint, ite_eq_left rfl,
      yonedaEquiv_comp, yonedaEquiv_map]
  obtain ⟨l⟩ := (hasLift_firstOuterHornPrism_of_invStruct q n 0 sq (hCorner ▸ he)).exists_lift
  obtain ⟨e₁, e₂, e₃⟩ := gluedCylinder_extension n 0 src tgt c h₀ h₁ l.l l.fac_left
  exact ⟨l.l, e₁, e₂, e₃, l.fac_right⟩

/-- A cylinder on a last outer horn whose ends extend to the whole simplex extends to a cylinder
on the simplex over any compatible base, along an inner fibration over an ∞-category, when the
final edge `Δ^{n,n+1}` of the target end is an equivalence. -/
theorem exists_cylinder_lastHornExtension {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    [InnerFibration q] (n : ℕ) (src tgt : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (c : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ c = (horn (n + 1) (Fin.last (n + 1))).ι ≫ src)
    (h₁ : ι₁ ≫ c = (horn (n + 1) (Fin.last (n + 1))).ι ≫ tgt)
    (b : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (hc : c ≫ q = (horn (n + 1) (Fin.last (n + 1))).ι ▷ Δ[1] ≫ b)
    (hsrc : src ≫ q = ι₀ ≫ b) (htgt : tgt ≫ q = ι₁ ≫ b)
    (he : Nonempty (Edge.mk' (yonedaEquiv (stdSimplexFinalEdge n ≫ tgt))).InvStruct) :
    ∃ d : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (horn (n + 1) (Fin.last (n + 1))).ι ▷ Δ[1] ≫ d = c ∧ ι₀ ≫ d = src ∧ ι₁ ≫ d = tgt ∧
        d ≫ q = b := by
  have sq := gluedCylinder_commSq q n _ src tgt c h₀ h₁ b hc hsrc htgt
  have hCorner : (gluedCylinder n _ src tgt c h₀ h₁).app (op ⦋1⦌)
      (lastOuterHornPrismCorner n 0) = yonedaEquiv (stdSimplexFinalEdge n ≫ tgt) := by
    rw [lastOuterHornPrismCorner_eq, gluedCylinder_app_endpoint, ite_eq_right (by decide),
      yonedaEquiv_comp, yonedaEquiv_map]
  obtain ⟨l⟩ := (hasLift_lastOuterHornPrism_of_invStruct q n 0 sq (hCorner ▸ he)).exists_lift
  obtain ⟨e₁, e₂, e₃⟩ := gluedCylinder_extension n _ src tgt c h₀ h₁ l.l l.fac_left
  exact ⟨l.l, e₁, e₂, e₃, l.fac_right⟩

/-! ### Proposition 2.4.7.10 -/

section Correspondence

variable {M : SSet.{u}} (q : M ⟶ Δ[1])

/-- The fiber `q⁻¹{i}` of a map `q : M ⟶ Δ¹` over the vertex `i`, as the actual pullback. For a
correspondence, `C = q⁻¹{0}` and `D = q⁻¹{1}`. -/
abbrev correspondenceFiber (i : Fin 2) : SSet.{u} :=
  pullback q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

/-- The simplicial set `Map_{Δ¹}(Δ¹, M)` of sections of `q : M ⟶ Δ¹`, the actual fiber of
`Fun(Δ¹, M) ⟶ Fun(Δ¹, Δ¹)` over the identity (`sectionSpace` of the shared library). -/
abbrev correspondenceSections : SSet.{u} :=
  sectionSpace q (𝟙 Δ[1])

variable {q}

/-- The cylinder `K × Δ¹ ⟶ M` of a family of sections parametrized by `K`. -/
def sectionsCylinder {K : SSet.{u}} (a : K ⟶ correspondenceSections q) :
    K ⊗ Δ[1] ⟶ M :=
  (β_ K Δ[1]).hom ≫ (sectionSpaceHomEquiv q (𝟙 _) K a).val

theorem sectionsCylinder_comp {K : SSet.{u}} (a : K ⟶ correspondenceSections q) :
    sectionsCylinder a ≫ q = snd K Δ[1] := by
  rw [sectionsCylinder, Category.assoc, (sectionSpaceHomEquiv q (𝟙 _) K a).property,
    Category.comp_id, braiding_hom_fst]

theorem sectionsCylinder_naturality {K L : SSet.{u}} (i : L ⟶ K)
    (a : K ⟶ correspondenceSections q) :
    sectionsCylinder (i ≫ a) = i ▷ Δ[1] ≫ sectionsCylinder a := by
  change (β_ L Δ[1]).hom ≫ MonoidalClosed.uncurry ((i ≫ a) ≫ pullback.fst _ _) =
    i ▷ Δ[1] ≫ (β_ K Δ[1]).hom ≫ MonoidalClosed.uncurry (a ≫ pullback.fst _ _)
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

theorem sectionsCylinder_injective {K : SSet.{u}} :
    Function.Injective (sectionsCylinder (q := q) (K := K)) := by
  intro a b h
  apply (sectionSpaceHomEquiv q (𝟙 _) K).injective
  apply Subtype.ext
  have h' := congrArg ((β_ Δ[1] K).hom ≫ ·) h
  simpa only [sectionsCylinder, SymmetricCategory.symmetry_assoc] using h'

/-- The family of sections with a prescribed cylinder over `Δ¹`. -/
def sectionsOfCylinder {K : SSet.{u}} (P : K ⊗ Δ[1] ⟶ M) (hP : P ≫ q = snd K Δ[1]) :
    K ⟶ correspondenceSections q :=
  (sectionSpaceHomEquiv q (𝟙 _) K).symm ⟨(β_ Δ[1] K).hom ≫ P, by
    rw [Category.assoc, hP, braiding_hom_snd, Category.comp_id]⟩

theorem sectionsCylinder_sectionsOfCylinder {K : SSet.{u}} (P : K ⊗ Δ[1] ⟶ M)
    (hP : P ≫ q = snd K Δ[1]) : sectionsCylinder (sectionsOfCylinder P hP) = P := by
  rw [sectionsCylinder, sectionsOfCylinder, Equiv.apply_symm_apply,
    SymmetricCategory.symmetry_assoc]

/-- The coface `δ i.rev : Δ⁰ ⟶ Δ¹` is the vertex `i`. -/
theorem stdSimplex_δ_rev (i : Fin 2) :
    stdSimplex.δ i.rev = (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  fin_cases i
  · exact stdSimplex.δ_one_eq_const
  · exact stdSimplex.δ_zero_eq_const

variable (q) in
/-- Evaluation `Map_{Δ¹}(Δ¹, M) ⟶ q⁻¹{i}` at the vertex `i` of `Δ¹`. This is the shared
`edgeSectionEvaluation q (𝟙 Δ¹) i.rev`, whose target is the pullback along the coface `δ i.rev`,
followed by the identification of that coface with the vertex `i`. -/
def correspondenceEvaluation (i : Fin 2) : correspondenceSections q ⟶ correspondenceFiber q i :=
  edgeSectionEvaluation q (𝟙 Δ[1]) i.rev ≫
    eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ pullback q v)
      ((Category.comp_id _).trans (stdSimplex_δ_rev i)))

theorem comp_correspondenceEvaluation_fst {K : SSet.{u}} (a : K ⟶ correspondenceSections q)
    (i : Fin 2) :
    a ≫ correspondenceEvaluation q i ≫ pullback.fst _ _ =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ sectionsCylinder a := by
  rw [correspondenceEvaluation, Category.assoc,
    pullback_fst_after_point_cast q ((Category.comp_id _).trans (stdSimplex_δ_rev i)),
    edgeSectionEvaluation_fst_eq_family, sectionsCylinder, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc, braiding_hom_fst,
      lift_snd, stdSimplex_δ_rev, SSet.comp_const]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, braiding_hom_snd, lift_fst]

variable (q) in
/-- HTT Proposition 2.4.7.10. The map `p : Map_{Δ¹}(Δ¹, M) ⟶ D × C`, evaluation at the target and
at the source. The factor `D` comes first: Definition 2.4.7.2 is covariant in the first factor,
and `p` is covariant in the target. -/
def correspondenceEndpoints :
    correspondenceSections q ⟶ correspondenceFiber q 1 ⊗ correspondenceFiber q 0 :=
  lift (correspondenceEvaluation q 1) (correspondenceEvaluation q 0)

/-- A horn of sections over a simplex of `D × C` lifts if the corresponding cylinder extends. -/
private theorem hasLift_correspondenceEndpoints {n : ℕ} {k : Fin (n + 2)}
    {a : (Λ[n + 1, k] : SSet.{u}) ⟶ correspondenceSections q}
    {g : (Δ[n + 1] : SSet.{u}) ⟶ correspondenceFiber q 1 ⊗ correspondenceFiber q 0}
    (sq : CommSq a (horn (n + 1) k).ι (correspondenceEndpoints q) g)
    (h : ∀ (c : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ M)
      (_ : ι₀ ≫ c = (horn (n + 1) k).ι ≫ g ≫ snd _ _ ≫ pullback.fst _ _)
      (_ : ι₁ ≫ c = (horn (n + 1) k).ι ≫ g ≫ fst _ _ ≫ pullback.fst _ _)
      (_ : c ≫ q = (horn (n + 1) k).ι ▷ Δ[1] ≫ snd _ _)
      (_ : (g ≫ snd _ _ ≫ pullback.fst _ _) ≫ q = ι₀ ≫ snd _ _)
      (_ : (g ≫ fst _ _ ≫ pullback.fst _ _) ≫ q = ι₁ ≫ snd _ _),
      ∃ d : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ M,
        (horn (n + 1) k).ι ▷ Δ[1] ≫ d = c ∧ ι₀ ≫ d = g ≫ snd _ _ ≫ pullback.fst _ _ ∧
          ι₁ ≫ d = g ≫ fst _ _ ≫ pullback.fst _ _ ∧ d ≫ q = snd _ _) :
    sq.HasLift := by
  have hw := sq.w
  have h₀ : ι₀ ≫ sectionsCylinder a =
      (horn (n + 1) k).ι ≫ g ≫ snd _ _ ≫ pullback.fst _ _ := by
    rw [← Category.assoc (horn (n + 1) k).ι, ← hw, Category.assoc, correspondenceEndpoints,
      lift_snd_assoc, comp_correspondenceEvaluation_fst]
    rfl
  have h₁ : ι₁ ≫ sectionsCylinder a =
      (horn (n + 1) k).ι ≫ g ≫ fst _ _ ≫ pullback.fst _ _ := by
    rw [← Category.assoc (horn (n + 1) k).ι, ← hw, Category.assoc, correspondenceEndpoints,
      lift_fst_assoc, comp_correspondenceEvaluation_fst]
    rfl
  have hc : sectionsCylinder a ≫ q = (horn (n + 1) k).ι ▷ Δ[1] ≫ snd _ _ := by
    rw [sectionsCylinder_comp, whiskerRight_snd]
  have hsrc : (g ≫ snd _ _ ≫ pullback.fst _ _) ≫ q = ι₀ ≫ snd _ _ := by
    rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const, ι₀_snd]
  have htgt : (g ≫ fst _ _ ≫ pullback.fst _ _) ≫ q = ι₁ ≫ snd _ _ := by
    rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const, ι₁_snd]
  obtain ⟨d, hd, hd₀, hd₁, hdq⟩ := h _ h₀ h₁ hc hsrc htgt
  let b := sectionsOfCylinder d hdq
  have hb : sectionsCylinder b = d := sectionsCylinder_sectionsOfCylinder d hdq
  have hev (i : Fin 2) : b ≫ correspondenceEvaluation q i ≫ pullback.fst _ _ =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ d := by
    rw [comp_correspondenceEvaluation_fst, hb]
  refine ⟨⟨{ l := b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply sectionsCylinder_injective
    rw [sectionsCylinder_naturality, hb, hd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [correspondenceEndpoints, Category.assoc, lift_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, hev, Category.assoc]
        exact hd₁
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [correspondenceEndpoints, Category.assoc, lift_snd]
      apply pullback.hom_ext
      · rw [Category.assoc, hev, Category.assoc]
        exact hd₀
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable (q) in
/-- HTT Proposition 2.4.7.10. Let `q : M ⟶ Δ¹` be an inner fibration, with `C = q⁻¹{0}` and
`D = q⁻¹{1}`. Evaluation at the endpoints is a bifibration `Map_{Δ¹}(Δ¹, M) ⟶ D × C`.

Following the source, a lifting problem against a horn `Λⁿₖ ⊆ Δⁿ` is a lifting problem against
`(Λⁿₖ × Δ¹) ∪ (Δⁿ × ∂Δ¹) ⊆ Δⁿ × Δ¹` for `q`. For an inner horn this inclusion is inner
anodyne. For `k = 0` the corner `Δ^{0,1} × {0}` lies in `C` and is degenerate by hypothesis, and
for `k = n` the corner `Δ^{n-1,n} × {1}` lies in `D` and is degenerate. These cases are the relative
first and last outer horn prisms with an equivalence at the corner.

The source writes the codomain as `C × D` and requires the degenerate edge of the first condition
in `π_S`. Under Definition 2.4.7.2 as stated, which is covariant in the first factor, the
evaluation map is a bifibration over `D × C` (hub issue #1869). -/
theorem isBifibration_correspondenceEndpoints [InnerFibration q] :
    IsBifibration (correspondenceEndpoints q) := by
  refine ⟨?_, fun n a g sq hg ↦ ?_, fun n a g sq hg ↦ ?_⟩
  · rw [innerFibration_iff]
    rintro _ _ _ @⟨n, i, h0, hn⟩
    constructor
    intro a g sq
    exact hasLift_correspondenceEndpoints sq (fun c h₀ h₁ hc hsrc htgt ↦
      exists_cylinder_innerHornExtension q (n + 1) i h0 hn _ _ c h₀ h₁ _ hc hsrc htgt)
  · refine hasLift_correspondenceEndpoints sq (fun c h₀ h₁ hc hsrc htgt ↦
      exists_cylinder_firstHornExtension q n _ _ c h₀ h₁ _ hc hsrc htgt ?_)
    apply nonempty_invStruct_of_isDegenerateEdge
    simpa only [Category.assoc] using hg.comp (pullback.fst _ _)
  · refine hasLift_correspondenceEndpoints sq (fun c h₀ h₁ hc hsrc htgt ↦
      exists_cylinder_lastHornExtension q n _ _ c h₀ h₁ _ hc hsrc htgt ?_)
    apply nonempty_invStruct_of_isDegenerateEdge
    simpa only [Category.assoc] using hg.comp (pullback.fst _ _)

end Correspondence

/-! ### Base change of bifibrations -/

/-- A lifting problem against the base change of `p` has a solution if the composite problem
against `p` has one. -/
private theorem CommSq.hasLift_of_isPullback {A B X X' Y Y' : SSet.{u}} {i : A ⟶ B}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {g : X' ⟶ X} {h : Y' ⟶ Y} (hpb : IsPullback g p' p h)
    {x : A ⟶ X'} {f : B ⟶ Y'} (sq : CommSq x i p' f)
    (hl : (⟨by rw [Category.assoc, hpb.w, ← Category.assoc, sq.w, Category.assoc]⟩ :
      CommSq (x ≫ g) i p (f ≫ h)).HasLift) : sq.HasLift := by
  obtain ⟨l⟩ := hl.exists_lift
  exact ⟨⟨{ l := hpb.lift l.l f l.fac_right
            fac_left := hpb.hom_ext (by rw [Category.assoc, hpb.lift_fst, l.fac_left])
              (by rw [Category.assoc, hpb.lift_snd, sq.w])
            fac_right := hpb.lift_snd _ _ _ }⟩⟩

/-- Bifibrations are stable under base change along a product map `a × b : S' × T' ⟶ S × T`. -/
theorem IsBifibration.of_isPullback {X S T X' S' T' : SSet.{u}} {p : X ⟶ S ⊗ T}
    (hp : IsBifibration p) {p' : X' ⟶ S' ⊗ T'} {g : X' ⟶ X} {a : S' ⟶ S} {b : T' ⟶ T}
    (h : IsPullback g p' p (a ⊗ₘ b)) : IsBifibration p' := by
  have := hp.innerFibration
  refine ⟨(innerFibration_iff _).2 (innerFibrations.of_isPullback h (mem_innerFibrations p)),
    fun n x f sq hf ↦ ?_, fun n x f sq hf ↦ ?_⟩
  · refine CommSq.hasLift_of_isPullback h sq (hp.2.1 n _ ?_)
    rw [Category.assoc, tensorHom_snd, ← Category.assoc, ← Category.assoc]
    exact hf.comp b
  · refine CommSq.hasLift_of_isPullback h sq (hp.2.2 n _ ?_)
    rw [Category.assoc, tensorHom_fst, ← Category.assoc, ← Category.assoc]
    exact hf.comp a

/-! ### Corollary 2.4.7.11 -/

section Arrows

variable (C : SSet.{u})

/-- The fiber of `C × Δ¹ ⟶ Δ¹` over a vertex is a copy of `C`. -/
def productFiberIso (i : Fin 2) : C ≅ correspondenceFiber (snd C Δ[1]) i where
  hom := pullback.lift (lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
    (stdSimplex.isTerminalObj₀.from C) (by rw [lift_snd, SSet.comp_const])
  inv := pullback.fst _ _ ≫ fst C Δ[1]
  hom_inv_id := by rw [pullback.lift_fst_assoc, lift_fst]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, SSet.comp_const, pullback.condition, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The cylinder of the identity of `Fun(Δ¹, C)`, over `Δ¹`. -/
def arrowSectionsCylinder : (ihom (Δ[1] : SSet.{u})).obj C ⊗ Δ[1] ⟶ C ⊗ Δ[1] :=
  lift ((β_ _ _).hom ≫ (ihom.ev (Δ[1] : SSet.{u})).app C) (snd _ _)

theorem arrowSectionsCylinder_snd :
    arrowSectionsCylinder C ≫ snd C Δ[1] = snd ((ihom (Δ[1] : SSet.{u})).obj C) Δ[1] :=
  lift_snd _ _

/-- The comparison `Fun(Δ¹, C) ⟶ Map_{Δ¹}(Δ¹, C × Δ¹)`. -/
def arrowSectionsHom :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ correspondenceSections (snd C Δ[1]) :=
  sectionsOfCylinder (arrowSectionsCylinder C) (arrowSectionsCylinder_snd C)

/-- The comparison `Map_{Δ¹}(Δ¹, C × Δ¹) ⟶ Fun(Δ¹, C)`: the first component of a section. -/
def arrowSectionsInv :
    correspondenceSections (snd C Δ[1]) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) _).hom ≫ sectionsCylinder (𝟙 _) ≫ fst C Δ[1])

theorem arrowSectionsHom_inv : arrowSectionsHom C ≫ arrowSectionsInv C = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, arrowSectionsInv, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc _ (sectionsCylinder _),
    ← sectionsCylinder_naturality, Category.comp_id, arrowSectionsHom,
    sectionsCylinder_sectionsOfCylinder, arrowSectionsCylinder, lift_fst,
    SymmetricCategory.symmetry_assoc, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

theorem arrowSectionsInv_hom : arrowSectionsInv C ≫ arrowSectionsHom C = 𝟙 _ := by
  apply sectionsCylinder_injective
  rw [sectionsCylinder_naturality, arrowSectionsHom, sectionsCylinder_sectionsOfCylinder]
  apply CartesianMonoidalCategory.hom_ext
  · rw [arrowSectionsCylinder, Category.assoc, lift_fst,
      BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_eq,
      arrowSectionsInv, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [arrowSectionsCylinder, Category.assoc, lift_snd, whiskerRight_snd, sectionsCylinder_comp]

/-- `Fun(Δ¹, C) ≅ Map_{Δ¹}(Δ¹, C × Δ¹)`: a section of `C × Δ¹ ⟶ Δ¹` is its first component. -/
def arrowSectionsIso : (ihom (Δ[1] : SSet.{u})).obj C ≅ correspondenceSections (snd C Δ[1]) where
  hom := arrowSectionsHom C
  inv := arrowSectionsInv C
  hom_inv_id := arrowSectionsHom_inv C
  inv_hom_id := arrowSectionsInv_hom C

private theorem arrowSectionsIso_hom_evaluation (i : Fin 2) :
    (arrowSectionsIso C).hom ≫ correspondenceEvaluation (snd C Δ[1]) i =
      arrowEndpoint C i ≫ (productFiberIso C i).hom := by
  change arrowSectionsHom C ≫ _ = _
  apply pullback.hom_ext
  · rw [Category.assoc, comp_correspondenceEvaluation_fst, arrowSectionsHom,
      sectionsCylinder_sectionsOfCylinder, Category.assoc, productFiberIso, pullback.lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · rw [arrowSectionsCylinder, Category.assoc, lift_fst, Category.assoc, lift_fst,
        Category.comp_id, arrowEndpoint, ← Category.assoc]
      congr 1
    · rw [arrowSectionsCylinder, Category.assoc, lift_snd, lift_snd, Category.assoc, lift_snd,
        SSet.comp_const]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable [C.Quasicategory]

/-- HTT Corollary 2.4.7.11. For an ∞-category `C`, evaluation at the target and at the source is a
bifibration `Fun(Δ¹, C) ⟶ C × C`. Following the source, this is Proposition 2.4.7.10 for the
correspondence `C × Δ¹ ⟶ Δ¹`, through `Fun(Δ¹, C) ≅ Map_{Δ¹}(Δ¹, C × Δ¹)` (`arrowSectionsIso`)
and the identification of both fibers with `C` (`productFiberIso`). As in Proposition 2.4.7.10,
the target comes first. Here `(ihom Δ[1]).obj C` is the functor simplicial set
`functorSimplicialSet Δ[1] C` of Notation 1.2.7.2. -/
theorem isBifibration_arrowEndpoint :
    IsBifibration (lift (arrowEndpoint C 1) (arrowEndpoint C 0)) := by
  have : InnerFibration (snd C (Δ[1] : SSet.{u})) := innerFibration_snd C Δ[1]
  refine (isBifibration_correspondenceEndpoints (snd C Δ[1])).of_isPullback
    (g := (arrowSectionsIso C).hom) (a := (productFiberIso C 1).hom)
    (b := (productFiberIso C 0).hom) (IsPullback.of_horiz_isIso ⟨?_⟩)
  apply CartesianMonoidalCategory.hom_ext
  · rw [correspondenceEndpoints, Category.assoc, lift_fst, Category.assoc, tensorHom_fst,
      lift_fst_assoc, arrowSectionsIso_hom_evaluation]
  · rw [correspondenceEndpoints, Category.assoc, lift_snd, Category.assoc, tensorHom_snd,
      lift_snd_assoc, arrowSectionsIso_hom_evaluation]

end Arrows

/-! ### Corollary 2.4.7.12 -/

section TargetPullback

variable {C D : SSet.{u}} (f : C ⟶ D)

/-- `Fun(Δ¹, D) ×_{Fun({1}, D)} C`, the actual pullback of evaluation at the target along `f`. -/
abbrev arrowTargetPullback : SSet.{u} :=
  pullback (arrowEndpoint D 1) f

/-- The projection `p : Fun(Δ¹, D) ×_{Fun({1}, D)} C ⟶ D`, evaluation at the source. The source
writes its codomain as `Fun({0}, D)`, which is isomorphic to `D`. -/
abbrev arrowTargetPullbackSource : arrowTargetPullback f ⟶ D :=
  pullback.fst _ _ ≫ arrowEndpoint D 0

/-- The map `Fun(Δ¹, D) ×_{Fun({1}, D)} C ⟶ C × D`, the base change of the arrow bifibration
`Fun(Δ¹, D) ⟶ D × D` of Corollary 2.4.7.11 along `f × 𝟙`. -/
def arrowTargetPullbackProj : arrowTargetPullback f ⟶ C ⊗ D :=
  lift (pullback.snd _ _) (arrowTargetPullbackSource f)

theorem isPullback_arrowTargetPullbackProj :
    IsPullback (pullback.fst (arrowEndpoint D 1) f) (arrowTargetPullbackProj f)
      (lift (arrowEndpoint D 1) (arrowEndpoint D 0)) (f ⊗ₘ 𝟙 D) := by
  have comm : pullback.fst (arrowEndpoint D 1) f ≫ lift (arrowEndpoint D 1) (arrowEndpoint D 0) =
      arrowTargetPullbackProj f ≫ (f ⊗ₘ 𝟙 D) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, arrowTargetPullbackProj,
        lift_fst_assoc, pullback.condition]
    · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, arrowTargetPullbackProj,
        lift_snd_assoc, Category.comp_id]
  refine IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.IsLimit.mk comm
    (fun s ↦ pullback.lift s.fst (s.snd ≫ fst C D) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ hm₂ ↦ ?_))
  · have h := congrArg (· ≫ fst D D) s.condition
    simpa only [Category.assoc, lift_fst, tensorHom_fst] using h
  · exact pullback.lift_fst _ _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowTargetPullbackProj, Category.assoc, lift_fst, pullback.lift_snd]
    · simp only [arrowTargetPullbackProj, Category.assoc, lift_snd, pullback.lift_fst_assoc]
      have h := congrArg (· ≫ snd D D) s.condition
      simpa only [Category.assoc, lift_snd, tensorHom_snd, Category.comp_id] using h
  · apply pullback.hom_ext
    · rw [hm₁, pullback.lift_fst]
    · rw [pullback.lift_snd, ← hm₂, arrowTargetPullbackProj, Category.assoc, lift_fst]

/-- For an ∞-category `D`, the map `Fun(Δ¹, D) ×_{Fun({1}, D)} C ⟶ C × D` is a bifibration: it is a
base change of the bifibration of Corollary 2.4.7.11. -/
theorem isBifibration_arrowTargetPullbackProj [D.Quasicategory] :
    IsBifibration (arrowTargetPullbackProj f) :=
  (isBifibration_arrowEndpoint D).of_isPullback (isPullback_arrowTargetPullbackProj f)

variable [C.Quasicategory] [D.Quasicategory]

/-- HTT Corollary 2.4.7.12, first assertion. For a functor `f : C ⟶ D` of ∞-categories, the
projection `p : Fun(Δ¹, D) ×_{Fun({1}, D)} C ⟶ D` is a Cartesian fibration. Following the source,
this is Lemma 2.4.7.5 for the bifibration `arrowTargetPullbackProj f` over `C × D`. -/
theorem isCartesianFibration_arrowTargetPullbackSource :
    IsCartesianFibration (arrowTargetPullbackSource f) := by
  have h := (isBifibration_arrowTargetPullbackProj f).isCartesianFibration_snd
  rwa [arrowTargetPullbackProj, lift_snd] at h

open SSet.HomotopyCategory (homMk) in
/-- HTT Corollary 2.4.7.12, second assertion, for an edge `e : Δ[1] ⟶ X`. The edge `e` of
`X = Fun(Δ¹, D) ×_{Fun({1}, D)} C` is Cartesian for `p` exactly when the projection `X ⟶ C` sends
it to an equivalence, an isomorphism in the homotopy category of `C`. -/
theorem isCartesianEdge_arrowTargetPullbackSource_iff
    (e : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback f) :
    IsCartesianEdge (arrowTargetPullbackSource f) e ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv (e ≫ pullback.snd _ _)))) := by
  have h := (isBifibration_arrowTargetPullbackProj f).isCartesianEdge_snd_iff e
  rwa [arrowTargetPullbackProj, lift_snd, lift_fst] at h

open SSet.HomotopyCategory (homMk) in
/-- HTT Corollary 2.4.7.12, second assertion. The edge `e : x ⟶ y` of
`X = Fun(Δ¹, D) ×_{Fun({1}, D)} C` is Cartesian for `p` exactly when the projection `X ⟶ C` sends
it to an isomorphism in the homotopy category of `C`. -/
theorem isCartesianEdge_arrowTargetPullbackSource_iff_isIso {x y : (arrowTargetPullback f) _⦋0⦌}
    (e : Edge x y) :
    IsCartesianEdge (arrowTargetPullbackSource f) (yonedaEquiv.symm e.edge) ↔
      IsIso (homMk (e.map (pullback.snd _ _))) := by
  have h := (isBifibration_arrowTargetPullbackProj f).isCartesianEdge_snd_iff_isIso e
  rwa [arrowTargetPullbackProj, lift_snd, lift_fst] at h

end TargetPullback

end

end HigherToposTheory
