module

public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
import all LeanFormalizations.Quasicategories.ProductBoundaryFirstVertex

/-!
# Product boundaries at a relatively initial vertex

In [HTT Lemma 4.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=296),
printed p. 278 (April 9, 2017), the union of the two product boundaries is
filled over the prescribed base map. Every simplex outside the union has
first vertex `(0, 0)` and positive dimension. The skeletal extension
therefore uses only the positive-dimensional boundary lifts at that vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories
  (boundaryFirstVertex hasLift_of_firstVertices_of_cells joinExtensionsRelativeComparison
    prefixPointJoinBoundaryToBoundary prefixPointJoinBoundaryToBoundary_ι prefixPointJoinBoundary_isPushout
    prefixPointJoinStdIso prefixPointJoinStdIso_base prefixPointJoinStdIso_point
    hasLift_of_joinExtensionsRelativeComparison
    hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift)

/-- Relative initiality is the undercategory test for a relative colimit of
the empty diagram, with the cone point at `x`. -/
abbrev IsRelativeInitialVertex {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) : Prop :=
  trivialKanFibrations (joinExtensionsRelativeComparison
    (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (SSet.const x) p)

section RelativeComparison

local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "joinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "joinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private theorem liftingProperty_relativeInitialComparison_iff
    {K L X S : SSet.{u}} (hK : IsInitial K) (e : L ≅ Δ[0]) (k : K ⟶ L)
    (p : X ⟶ S) (x : X _⦋0⦌) (d : ℕ) :
    HasLiftingProperty (SSet.boundary d).ι (joinExtensionsRelativeComparison k (SSet.const x) p) ↔
      ∀ {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
        (sq : CommSq b (SSet.boundary (d + 1)).ι p v),
        b.app (op ⦋0⦌) (boundaryFirstVertex d) = x → sq.HasLift := by
  let A : SSet.{u} := ∂Δ[d]
  let B : SSet.{u} := Δ[d]
  let P : SSet.{u} := Δ[0]
  let j : A ⟶ B := (SSet.boundary d).ι
  let a := (joinMap).mapIso (e.prod (Iso.refl A))
  let b := (joinMap).mapIso (e.prod (Iso.refl B))
  let uA : A ≅ (joinMap).obj (K, A) := simplicialJoinLeftUnitIso hK A
  let uB : B ≅ (joinMap).obj (K, B) := simplicialJoinLeftUnitIso hK B
  let s := a.hom ≫ prefixPointJoinBoundaryToBoundary d
  let t := uB.inv ≫ SSet.boundary.ι (0 : Fin (d + 2))
  let shape := b ≪≫ prefixPointJoinStdIso d
  let ι := (SSet.boundary (d + 1)).ι
  have huA : uA.hom = joinInr K A := simplicialJoinLeftUnitIso_hom hK A
  have huB : uB.hom = joinInr K B := simplicialJoinLeftUnitIso_hom hK B
  have po : IsPushout ((joinMap).map (k ×ₘ 𝟙 A)) ((joinMap).map (𝟙 K ×ₘ j)) s t := by
    refine (prefixPointJoinBoundary_isPushout d).of_iso' uA.symm a uB.symm (Iso.refl _)
      ?_ ?_ (Category.comp_id _).symm (Category.comp_id _).symm
    · change uA.inv ≫ joinInr P A = (joinMap).map (k ×ₘ 𝟙 A) ≫ (joinMap).map (e.hom ×ₘ 𝟙 A)
      apply (cancel_epi uA.hom).1
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, huA,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
    · change uA.inv ≫ j = (joinMap).map (𝟙 K ×ₘ j) ≫ uB.inv
      apply (cancel_epi uA.hom).1
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, huA,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
        ← huB, Iso.hom_inv_id, Category.comp_id]
  have hleft : s ≫ ι = (joinMap).map (𝟙 L ×ₘ j) ≫ shape.hom := by
    change a.hom ≫ prefixPointJoinBoundaryToBoundary d ≫ (SSet.boundary (d + 1)).ι = _
    rw [prefixPointJoinBoundaryToBoundary_ι]
    change (joinMap).map (e.hom ×ₘ 𝟙 A) ≫ (joinMap).map (𝟙 P ×ₘ j) ≫ (prefixPointJoinStdIso d).hom =
      (joinMap).map (𝟙 L ×ₘ j) ≫ (joinMap).map (e.hom ×ₘ 𝟙 B) ≫ (prefixPointJoinStdIso d).hom
    simp only [← Category.assoc, ← Functor.map_comp, prod_comp, P, Category.comp_id, Category.id_comp]
  have hright : t ≫ ι = (joinMap).map (k ×ₘ 𝟙 B) ≫ shape.hom := by
    change uB.inv ≫ SSet.boundary.ι 0 ≫ ι = _
    rw [SSet.boundary.ι_ι, ← prefixPointJoinStdIso_base]
    apply (cancel_epi uB.hom).1
    change uB.hom ≫ uB.inv ≫ joinInr P B ≫ (prefixPointJoinStdIso d).hom =
      uB.hom ≫ (joinMap).map (k ×ₘ 𝟙 B) ≫ (joinMap).map (e.hom ×ₘ 𝟙 B) ≫ (prefixPointJoinStdIso d).hom
    rw [Iso.hom_inv_id_assoc, ← Category.assoc uB.hom, huB,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc (joinInr L B), LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.id_comp]
  let first : P ⟶ (∂Δ[d + 1] : SSet.{u}) := SSet.const (boundaryFirstVertex d)
  have htip : joinInl L A ≫ s = e.hom ≫ first := by
    apply (cancel_mono ι).1
    rw [Category.assoc, hleft, ← Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
    change joinInl L B ≫ (joinMap).map (e.hom ×ₘ 𝟙 B) ≫
      (prefixPointJoinStdIso d).hom = (e.hom ≫ first) ≫ ι
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, prefixPointJoinStdIso_point, Category.assoc]
    rfl
  have htip_comp (b₀ : (∂Δ[d + 1] : SSet.{u}) ⟶ X) :
      joinInl L A ≫ s ≫ b₀ = SSet.const (b₀.app (op ⦋0⦌) (boundaryFirstVertex d)) := by
    rw [← Category.assoc, htip, Category.assoc]
    change e.hom ≫ SSet.const (boundaryFirstVertex d) ≫ b₀ = _
    rw [SSet.const_comp, SSet.comp_const]
  let i := ι ≫ shape.inv
  have hs : s ≫ i = (joinMap).map (𝟙 L ×ₘ j) := by
    rw [← Category.assoc, hleft, Category.assoc, shape.hom_inv_id, Category.comp_id]
  have ht : t ≫ i = (joinMap).map (k ×ₘ 𝟙 B) := by
    rw [← Category.assoc, hright, Category.assoc, shape.hom_inv_id, Category.comp_id]
  constructor
  · intro hc b₀ v sq hx
    let sq' : CommSq b₀ i p (shape.hom ≫ v) := ⟨by
      rw [Category.assoc, shape.inv_hom_id_assoc]
      exact sq.w⟩
    have hl : HasLiftingProperty j (joinExtensionsRelativeComparison k (joinInl L A ≫ s ≫ b₀) p) :=
      by rwa [htip_comp, hx]
    obtain ⟨lift⟩ := (hasLift_of_joinExtensionsRelativeComparison j k p po hs ht sq' hl).exists_lift
    exact CommSq.HasLift.mk' ⟨shape.inv ≫ lift.l, lift.fac_left, by
      rw [Category.assoc, lift.fac_right, shape.inv_hom_id_assoc]⟩
  · intro h
    apply hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
      j k (SSet.const x) p po hs ht
    intro b₀ c sq hb₀
    let sq' : CommSq b₀ ι p (shape.inv ≫ c) := ⟨sq.w⟩
    rw [htip_comp] at hb₀
    have hpoint : (SSet.const (b₀.app (op ⦋0⦌) (boundaryFirstVertex d)) : P ⟶ X) = SSet.const x := by
      simpa only [SSet.comp_const] using congrArg (e.inv ≫ ·) hb₀
    have hx : b₀.app (op ⦋0⦌) (boundaryFirstVertex d) = x := by
      simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hpoint
    obtain ⟨lift⟩ := (h sq' hx).exists_lift
    exact CommSq.HasLift.mk' ⟨shape.hom ≫ lift.l, by
      rw [Category.assoc, shape.inv_hom_id_assoc]
      exact lift.fac_left, by rw [Category.assoc, lift.fac_right, shape.hom_inv_id_assoc]⟩

end RelativeComparison

/-- Relative initiality is equivalent to lifting every positive-dimensional
boundary whose first vertex is the specified vertex, over its prescribed
simplex in the base. -/
theorem isRelativeInitialVertex_iff_boundary {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) :
    IsRelativeInitialVertex p x ↔
      ∀ (d : ℕ) {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
        (sq : CommSq b (SSet.boundary (d + 1)).ι p v),
        b.app (op ⦋0⦌) (boundaryFirstVertex d) = x → sq.HasLift := by
  let hK : IsInitial (⊥_ SSet.{u}) := initialIsInitial
  let e := (simplicialJoinLeftUnitIso hK (Δ[0] : SSet.{u})).symm
  let k := simplicialJoinInl (⊥_ SSet.{u}) Δ[0]
  change trivialKanFibrations (joinExtensionsRelativeComparison k (SSet.const x) p) ↔ _
  rw [trivialKanFibrations_iff]
  exact forall_congr' (liftingProperty_relativeInitialComparison_iff hK e k p x)

/-- The union of the actual product boundaries in `Δ[m] ⊗ Δ[n]`. -/
abbrev productBoundary (m n : ℕ) : ((Δ[m] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).Subcomplex :=
  (SSet.boundary m).unionProd (SSet.boundary n)

/-- The intersection and union of the two product boundary pieces form the
pushout square in HTT Lemma 4.3.2.10. -/
theorem productBoundary_isPushout (m n : ℕ) :
    IsPushout ((SSet.boundary m).ι ▷ (∂Δ[n] : SSet.{u}))
      ((∂Δ[m] : SSet.{u}) ◁ (SSet.boundary n).ι)
      (SSet.Subcomplex.unionProd.ι₁ (SSet.boundary m) (SSet.boundary n))
      (SSet.Subcomplex.unionProd.ι₂ (SSet.boundary m) (SSet.boundary n)) :=
  SSet.Subcomplex.unionProd.isPushout _ _

/-- The vertex `(0, 0)` is already in the second product boundary, even
when the first factor has dimension zero. -/
def productBoundaryFirstVertex (m n : ℕ) : (productBoundary m (n + 1) : SSet.{u}) _⦋0⦌ :=
  (SSet.Subcomplex.unionProd.ι₁ (SSet.boundary m) (SSet.boundary (n + 1))).app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0, boundaryFirstVertex n)

theorem productBoundaryFirstVertex_ι (m n : ℕ) :
    (productBoundary m (n + 1)).ι.app (op ⦋0⦌) (productBoundaryFirstVertex.{u} m n) =
      (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :=
  congrArg (fun f ↦ f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0, boundaryFirstVertex n))
    (SSet.Subcomplex.unionProd.ι₁_ι (SSet.boundary m) (SSet.boundary (n + 1)))

private theorem first_eq_zero_of_surjective {r k : ℕ} (s : (Δ[k] : SSet.{u}) _⦋r⦌)
    (hs : Function.Surjective (SSet.stdSimplex.asOrderHom s)) : s 0 = 0 := by
  obtain ⟨j, hj⟩ := hs 0
  exact le_antisymm (hj ▸ SSet.stdSimplex.monotone_apply s (Fin.zero_le j)) (Fin.zero_le _)

private theorem hasLift_productBoundary_of_positiveBoundaries
    {X S : SSet.{u}} {p : X ⟶ S} (m n : ℕ)
    {f₀ : (productBoundary m (n + 1) : SSet.{u}) ⟶ X}
    {g : (Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S}
    (sq : CommSq f₀ (productBoundary m (n + 1)).ι p g)
    (fill : ∀ (d : ℕ) {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
      (s : CommSq b (SSet.boundary (d + 1)).ι p v),
      b.app (op ⦋0⦌) (boundaryFirstVertex d) = f₀.app (op ⦋0⦌) (productBoundaryFirstVertex m n) →
        s.HasLift) : sq.HasLift := by
  refine hasLift_of_firstVertices_of_cells sq
    (fun a ↦ a = f₀.app (op ⦋0⦌) (productBoundaryFirstVertex m n)) ?_ ?_ fill
  · intro a
    have ha : a.2 ∈ (SSet.boundary (n + 1)).obj (op ⦋0⦌) := by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      trivial
    exact ⟨⟨a, (SSet.Subcomplex.mem_unionProd_iff _ _ a).2 (Or.inl ha)⟩, rfl⟩
  · intro d c
    refine ⟨productBoundaryFirstVertex m n, ?_, rfl⟩
    have h := fun ha ↦ c.notMem ⟨⟨c.simplex, ha⟩, rfl⟩
    have hleft : Function.Surjective (SSet.stdSimplex.asOrderHom c.simplex.1) := by
      by_contra hn
      exact h ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hn))
    have hright : Function.Surjective (SSet.stdSimplex.asOrderHom c.simplex.2) := by
      by_contra hn
      exact h ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hn))
    rw [productBoundaryFirstVertex_ι, show SSet.stdSimplex.obj₀Equiv.symm 0 =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0) from rfl,
      SSet.yonedaEquiv_symm_app_objEquiv_symm]
    apply Prod.ext
    · apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      exact (first_eq_zero_of_surjective _ hleft).symm
    · apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      exact (first_eq_zero_of_surjective _ hright).symm

/-- **HTT Lemma 4.3.2.10.** A product-boundary square has a lift when its original
first vertex is relatively initial. The relative-initiality hypothesis already
supplies all the boundary lifts used in the proof. -/
theorem hasLift_productBoundary_of_isRelativeInitialVertex
    {X S : SSet.{u}} {p : X ⟶ S} (m n : ℕ)
    {f₀ : (productBoundary m (n + 1) : SSet.{u}) ⟶ X}
    {g : (Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S}
    (sq : CommSq f₀ (productBoundary m (n + 1)).ι p g)
    (hx : IsRelativeInitialVertex p (f₀.app (op ⦋0⦌) (productBoundaryFirstVertex m n))) :
    sq.HasLift :=
  hasLift_productBoundary_of_positiveBoundaries m n sq
    ((isRelativeInitialVertex_iff_boundary p _).1 hx)

end

end HigherToposTheory
