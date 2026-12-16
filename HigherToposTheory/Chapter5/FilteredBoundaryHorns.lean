/-
`hornOneZeroIso`, `hornOneZeroIso_hom_ι` and `isIso_joinInr_boundaryZero` follow the private
declarations `hornOneZeroIso`, `hornOneZeroIso_hom_ι` and `isIso_simplicialJoinInl_boundaryZero`
in LeanFormalizations/Quasicategories/FirstOuterHornFilling.lean. `joinPoints_inl` and
`joinPoints_inr` are the private lemmas of the same names in
LeanFormalizations/Quasicategories/JoinExtensions.lean. Both files are taken at
261fbe0d5ea05b761b6a225f94ef5c19ac00d99f.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter5.Filtered
import LeanFormalizations.Quasicategories.CoconeFibersPushouts
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.PartialCellAttachments
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Filteredness from cones on boundaries

HTT Lemma 5.3.1.14 (April 9, 2017, printed pp. 383–384,
[PDF pp. 401–402](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)): an ∞-category is
filtered exactly when every map `∂Δⁿ ⟶ C` extends along the inclusion `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁`,
for all `n ≥ 0` (`isFiltered_iff_extend_boundaryToLastHorn`). The inclusion is the shared
`LeanFormalizations.Quasicategories.boundaryToLastHorn`, whose composite with the horn
inclusion is the boundary of the last coface (`boundaryToLastHorn_comp_ι`). The forward
implication is `IsFiltered.extend_boundaryToLastHorn`. This module proves the converse
(`isFiltered_of_extend_boundaryToLastHorn`).

## The proof

Write `C / p` for the undercategory of a diagram `p` in `C` (`joinExtensions p`). Its
vertices are the right cones on `p`.

* The boundary condition gives right cones on every boundary `∂Δⁿ`. For `n ≥ 1` the horn is
  the right cone on `∂Δⁿ` (`suffixPointJoinBoundaryIso`). For `n = 0` the boundary is empty
  and a vertex of `Λ¹₁` is enough.
* Every finite simplicial set is built from the empty one by attaching its nondegenerate
  simplices one at a time along their boundaries. The skeleta come from Mathlib's
  `relativeCellComplexOfMono`. Within one skeleton the cells are added one by one with the
  shared `AttachCells.partialTransition_isPushout_insert`.
* Suppose `B` is obtained from `A` by attaching `Δⁿ` along `t : ∂Δⁿ ⟶ A`, and `f : B ⟶ C`.
  By induction `f|A` has a right cone `q`. The cone `q ∘ t` on the boundary and `f|Δⁿ`
  glue to a map from `∂Δⁿ⁺¹` (`suffixPointJoinBoundary_isPushout` when `n ≥ 1`). A right
  cone on it gives a cone `c` on `f|Δⁿ` and an edge `E` of `C / f|∂Δⁿ` from `q ∘ t` to
  `c|∂Δⁿ`. This is the printed argument so far.
* The printed proof now extends the cone along a joined pushout, using HTT Lemma 2.1.2.3.
  That lemma needs the attaching map `t` to be a monomorphism. In general it is not, for
  instance for the circle `Δ¹/∂Δ¹`. Instead we lift in left fibrations (HTT Corollary 2.1.2.2
  and Proposition 2.1.2.1). Lift the image of `E` in `C` to an edge `q ⟶ q'` of `C / f|A`.
  Fill a horn `Λ²₀` of `C / f|∂Δⁿ` over a degenerate triangle. This gives an edge from
  `c|∂Δⁿ` to `q' ∘ t` over an identity. Lift it along the left fibration
  `C / f|Δⁿ ⟶ C / f|∂Δⁿ` to an edge `c ⟶ c'` with `c'|∂Δⁿ = q' ∘ t`. The cones `q'` and
  `c'` glue to a cone on `f`, because undercategories turn pushouts of shapes into
  pullbacks (`isPullback_joinExtensionsRestrictTo_of_isPushout`).

## Scope

`C` is a quasicategory in `SSet.{u}`. Filtered means `ℵ₀`-filtered in the sense of the Book
predicate. By `isFiltered_iff` this asks for right cones on all finite simplicial sets in
`SSet.{u}`. The note to HTT Definition 5.3.1.7 in the ledger explains why the shapes in the
universe of `C` lose no diagrams.

The cell induction for right cones does not depend on HTT beyond §2.1.2. It could move to
lean-formalizations together with the left fibration lifting lemmas.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (joinExtensions joinExtensionsProjection
  joinExtensionsRestrictTo joinExtensionsRestrictTo_app_right joinExtensionsRestrictTo_projection
  leftFibrations leftFibrations_joinExtensionsProjection
  leftFibrations_joinExtensionsRestrict_of_mono isPullback_joinExtensionsRestrictTo_of_isPushout
  simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator
  isIso_simplicialJoinInr_initial boundaryOneOfVertices boundaryOneOfVertices_face
  boundaryToLastHorn boundaryToLastHorn_comp_ι suffixPointJoinBoundaryIso
  suffixPointJoinBoundaryIso_hom_ι suffixPointJoinBoundary_isPushout suffixPointJoinStdIso_base)
open LeanFormalizations.Quasicategories renaming simplicialJoin → join,
  simplicialJoinBifunctor → joinFunctor, simplicialJoinInl → joinInl,
  simplicialJoinInr → joinInr, simplicialJoinStdIso → joinStdIso,
  simplicialJoinStdIso_inl → joinStdIso_inl, simplicialJoinStdIso_inr → joinStdIso_inr,
  simplicialJoinAssociator → joinAssociator,
  simplicialJoinInl_naturality → joinInl_naturality,
  simplicialJoinInr_naturality → joinInr_naturality
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-! ### Simplices of undercategories as maps out of joins -/

section JoinMaps

variable {K X : SSet.{u}}

/-- The map out of `K ⋆ Δ[n]` encoded by an `n`-simplex of the undercategory of `p`. -/
private noncomputable abbrev joinMap {n : ℕ} {p : K ⟶ X} (φ : Δ[n] ⟶ joinExtensions p) :
    join K Δ[n] ⟶ X :=
  (yonedaEquiv φ).right

private theorem joinMap_inl {n : ℕ} {p : K ⟶ X} (φ : Δ[n] ⟶ joinExtensions p) :
    joinInl K Δ[n] ≫ joinMap φ = p :=
  Under.w (yonedaEquiv φ)

private theorem joinMap_precomp {m n : ℕ} {p : K ⟶ X} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (φ : Δ[n] ⟶ joinExtensions p) :
    joinMap (stdSimplex.map g ≫ φ) = joinFunctor.map (𝟙 K ×ₘ stdSimplex.map g) ≫ joinMap φ := by
  rw [joinMap, ← yonedaEquiv_naturality]
  rfl

private theorem joinMap_restrictTo {L : SSet.{u}} {n : ℕ} {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L)
    (h : k ≫ q = p) (φ : Δ[n] ⟶ joinExtensions q) :
    joinMap (φ ≫ joinExtensionsRestrictTo k h) = joinFunctor.map (k ×ₘ 𝟙 Δ[n]) ≫ joinMap φ := by
  rw [joinMap, yonedaEquiv_comp, joinExtensionsRestrictTo_app_right]

private theorem joinMap_injective {n : ℕ} {p : K ⟶ X} {φ ψ : Δ[n] ⟶ joinExtensions p}
    (h : joinMap φ = joinMap ψ) : φ = ψ :=
  yonedaEquiv.injective (Under.UnderMorphism.ext h)

private theorem exists_joinMap {n : ℕ} {p : K ⟶ X} (g : join K Δ[n] ⟶ X)
    (hg : joinInl K Δ[n] ≫ g = p) : ∃ φ : Δ[n] ⟶ joinExtensions p, joinMap φ = g :=
  let s : (joinExtensions p) _⦋n⦌ := Under.homMk g hg
  ⟨yonedaEquiv.symm s, congrArg Under.Hom.right (yonedaEquiv.apply_symm_apply s)⟩

end JoinMaps

/-! ### Lifting in left fibrations -/

private def hornOneZeroIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) := by
  have h : horn.{u} 1 (0 : Fin 2) = stdSimplex.face {(1 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 1 0 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact le_rfl
  exact stdSimplex.faceSingletonComplIso 1 ≪≫ Subcomplex.eqToIso h.symm

private theorem hornOneZeroIso_hom_ι :
    hornOneZeroIso.{u}.hom ≫ Λ[1, 0].ι = stdSimplex.δ (1 : Fin 2) := by
  dsimp only [hornOneZeroIso]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
    stdSimplex.faceSingletonComplIso_hom_ι]

/-- A left fibration lifts an edge of the base starting at the image of a vertex. -/
private theorem exists_edge_lift {E B : SSet.{u}} {π : E ⟶ B} (hπ : leftFibrations π)
    (e : Δ[0] ⟶ E) (b : Δ[1] ⟶ B) (hb : stdSimplex.δ 1 ≫ b = e ≫ π) :
    ∃ l : Δ[1] ⟶ E, stdSimplex.δ 1 ≫ l = e ∧ l ≫ π = b := by
  have := hπ _ (LeanFormalizations.Quasicategories.leftHornInclusions.intro (n := 0) 0
    (by decide))
  have sq : CommSq (hornOneZeroIso.inv ≫ e) Λ[1, 0].ι π b := ⟨by
    rw [← cancel_epi hornOneZeroIso.hom, Category.assoc, Iso.hom_inv_id_assoc,
      reassoc_of% hornOneZeroIso_hom_ι, hb]⟩
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  rw [← hornOneZeroIso_hom_ι, Category.assoc, sq.fac_left, Iso.hom_inv_id_assoc]

/-- A left fibration fills a horn `Λ[2, 0]` over a `2`-simplex of the base. -/
private theorem exists_hornTwoZero_lift {E B : SSet.{u}} {π : E ⟶ B} (hπ : leftFibrations π)
    (a₁ a₂ : Δ[1] ⟶ E) (h : stdSimplex.δ 1 ≫ a₁ = stdSimplex.δ 1 ≫ a₂) (s : Δ[2] ⟶ B)
    (h₁ : stdSimplex.δ 2 ≫ s = a₁ ≫ π) (h₂ : stdSimplex.δ 1 ≫ s = a₂ ≫ π) :
    ∃ τ : Δ[2] ⟶ E, stdSimplex.δ 2 ≫ τ = a₁ ∧ stdSimplex.δ 1 ≫ τ = a₂ ∧ τ ≫ π = s := by
  have := hπ _ (LeanFormalizations.Quasicategories.leftHornInclusions.intro (n := 1) 0
    (by decide))
  have hp := horn₂₀.isPushout.{u}
  have sq : CommSq (hp.desc a₁ a₂ h) Λ[2, 0].ι π s := ⟨by
    apply hp.hom_ext
    · rw [hp.inl_desc_assoc, horn.ι_ι_assoc, h₁]
    · rw [hp.inr_desc_assoc, horn.ι_ι_assoc, h₂]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι 0 2 (by decide), Category.assoc, sq.fac_left]
    exact hp.inl_desc _ _ _
  · rw [← horn.ι_ι 0 1 (by decide), Category.assoc, sq.fac_left]
    exact hp.inr_desc _ _ _

private theorem δ_one_δ_zero :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem δ_zero_δ_zero :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem δ_σ_one (j : Fin 3) (hj : j = 1 ∨ j = 2) :
    stdSimplex.δ j ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u}) := by
  rcases hj with rfl | rfl <;>
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← Functor.map_comp, ← stdSimplex.map_id]
    congr 1
    ext i
    fin_cases i <;> rfl

/-! ### Attaching one cell -/

/-- Every map from `K` to `C` extends over the right cone on `K`. -/
private def HasCones (C K : SSet.{u}) : Prop :=
  ∀ f : K ⟶ C, ∃ g : join K Δ[0] ⟶ C, joinInl K Δ[0] ≫ g = f

private theorem HasCones.of_iso {C K L : SSet.{u}} (e : K ≅ L) (h : HasCones C K) :
    HasCones C L := by
  intro f
  obtain ⟨g, hg⟩ := h (e.hom ≫ f)
  refine ⟨joinFunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫ g, ?_⟩
  rw [← Category.assoc, joinInl_naturality, Category.assoc, hg, e.inv_hom_id_assoc]

/-- A right cone on the boundary of an `n`-simplex diagram is joined by an edge of the
undercategory of the boundary diagram to the restriction of a right cone on the simplex. -/
private def BoundaryMove (C : SSet.{u}) (n : ℕ) : Prop :=
  ∀ (fσ : Δ[n] ⟶ C) (fb : (∂Δ[n] : SSet.{u}) ⟶ C) (h : (∂Δ[n]).ι ≫ fσ = fb)
    (y₀ : Δ[0] ⟶ joinExtensions fb),
    ∃ (c : Δ[0] ⟶ joinExtensions fσ) (E : Δ[1] ⟶ joinExtensions fb),
      stdSimplex.δ 1 ≫ E = y₀ ∧ stdSimplex.δ 0 ≫ E = c ≫ joinExtensionsRestrictTo (∂Δ[n]).ι h

/-- Right cones survive attaching a cell along its boundary. The attaching map `t` need not
be a monomorphism. -/
private theorem hasCones_of_isPushout {C A B : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (hmove : BoundaryMove C n) {t : (∂Δ[n] : SSet.{u}) ⟶ A} {l : A ⟶ B} {b : Δ[n] ⟶ B}
    (sq : IsPushout t (∂Δ[n]).ι l b) (hA : HasCones C A) : HasCones C B := by
  intro f
  obtain ⟨fA, hfA⟩ : ∃ fA, l ≫ f = fA := ⟨_, rfl⟩
  obtain ⟨fσ, hfσ⟩ : ∃ fσ, b ≫ f = fσ := ⟨_, rfl⟩
  obtain ⟨fb, hb⟩ : ∃ fb, (∂Δ[n]).ι ≫ fσ = fb := ⟨_, rfl⟩
  have hw : t ≫ fA = fb := by rw [← hb, ← hfA, ← hfσ, ← Category.assoc, sq.w, Category.assoc]
  let T := joinExtensionsRestrictTo t hw
  let I := joinExtensionsRestrictTo (∂Δ[n]).ι hb
  have hI : leftFibrations I := by
    subst hb
    simpa only [I, joinExtensionsRestrictTo, eqToHom_refl, Category.comp_id] using
      leftFibrations_joinExtensionsRestrict_of_mono (∂Δ[n]).ι fσ
  let πY := joinExtensionsProjection fb
  have hT : T ≫ πY = joinExtensionsProjection fA := joinExtensionsRestrictTo_projection t hw
  -- A right cone `q` on the diagram restricted to `A`.
  obtain ⟨g, hg⟩ := hA fA
  obtain ⟨q, -⟩ := exists_joinMap g hg
  -- A right cone `c` on the simplex and an edge `E` from `q ∘ t` to `c` on the boundary.
  obtain ⟨c, E, hE₁, hE₀⟩ := hmove fσ fb hb (q ≫ T)
  -- Move `q` along the image of `E` in `C`.
  obtain ⟨Q, hQ₁, hQ⟩ := exists_edge_lift (leftFibrations_joinExtensionsProjection fA) q
    (E ≫ πY) (by rw [reassoc_of% hE₁, hT])
  -- Compare the two edges out of `q ∘ t` over the same edge of `C`.
  obtain ⟨τ, hτ₂, hτ₁, -⟩ := exists_hornTwoZero_lift
    (leftFibrations_joinExtensionsProjection fb) E (Q ≫ T) (by rw [hE₁, reassoc_of% hQ₁])
    (stdSimplex.map (SimplexCategory.σ 1) ≫ E ≫ πY)
    (by rw [← Category.assoc, δ_σ_one 2 (.inr rfl), Category.id_comp])
    (by rw [← Category.assoc, δ_σ_one 1 (.inl rfl), Category.id_comp, Category.assoc, hT, hQ])
  -- Move `c` so that it agrees with the moved cone on the boundary.
  obtain ⟨Γ, -, hΓ⟩ := exists_edge_lift hI c (stdSimplex.δ 0 ≫ τ) (by
    rw [← Category.assoc, δ_one_δ_zero, Category.assoc, hτ₂, hE₀])
  have key : (stdSimplex.δ 0 ≫ Q) ≫ T = (stdSimplex.δ 0 ≫ Γ) ≫ I := by
    simp only [Category.assoc, hΓ]
    rw [← Category.assoc (stdSimplex.δ 0) (stdSimplex.δ 0), δ_zero_δ_zero, Category.assoc, hτ₁]
  -- Glue the two cones.
  have hpb := isPullback_joinExtensionsRestrictTo_of_isPushout sq hfA hfσ hw hb
  let w := hpb.lift (stdSimplex.δ 0 ≫ Q) (stdSimplex.δ 0 ≫ Γ) key
  exact ⟨joinMap w, joinMap_inl w⟩

/-! ### Moves from cones on boundaries -/

private theorem joinPoints_inl :
    joinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (joinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
  rw [joinStdIso_inl]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem joinPoints_inr :
    joinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (joinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
  rw [joinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

/-- If `P` is the right cone on `∂Δⁿ` with `Δⁿ` attached along `∂Δⁿ`, then right cones on `P`
give moves of boundary cones. -/
private theorem boundaryMove_of_isPushout {C P : SSet.{u}} {n : ℕ}
    {a : join (∂Δ[n] : SSet.{u}) Δ[0] ⟶ P} {b : Δ[n] ⟶ P}
    (sq : IsPushout (joinInl (∂Δ[n] : SSet.{u}) Δ[0]) (∂Δ[n]).ι a b) (hP : HasCones C P) :
    BoundaryMove C n := by
  intro fσ fb hb y₀
  subst hb
  have hy := joinMap_inl y₀
  obtain ⟨v, hv⟩ := hP (sq.desc (joinMap y₀) fσ hy)
  have hva : joinInl _ Δ[0] ≫ joinFunctor.map (a ×ₘ 𝟙 Δ[0]) ≫ v = joinMap y₀ := by
    rw [← Category.assoc, joinInl_naturality, Category.assoc, hv, sq.inl_desc]
  have hc : joinInl Δ[n] Δ[0] ≫ joinFunctor.map (b ×ₘ 𝟙 Δ[0]) ≫ v = fσ := by
    rw [← Category.assoc, joinInl_naturality, Category.assoc, hv, sq.inr_desc]
  obtain ⟨c, hc'⟩ := exists_joinMap _ hc
  -- Reassociate `(∂Δⁿ ⋆ Δ⁰) ⋆ Δ⁰ ≅ ∂Δⁿ ⋆ Δ¹` to read the cone on the cone as an edge.
  let e₀ := joinStdIso.{u} 0 0
  let α := joinAssociator (∂Δ[n] : SSet.{u}) Δ[0] Δ[0]
  have he₁ : stdSimplex.δ 1 ≫ e₀.inv = joinInl Δ[0] Δ[0] := by
    rw [← joinPoints_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he₀ : stdSimplex.δ 0 ≫ e₀.inv = joinInr Δ[0] Δ[0] := by
    rw [← joinPoints_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hα₁ : joinFunctor.map (𝟙 _ ×ₘ joinInl Δ[0] Δ[0]) ≫ α.inv = joinInl _ Δ[0] := by
    rw [← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hα₀ : joinFunctor.map (𝟙 _ ×ₘ joinInr Δ[0] Δ[0]) ≫ α.inv =
      joinFunctor.map (joinInl _ Δ[0] ×ₘ 𝟙 Δ[0]) := by
    rw [← simplicialJoinMapInl_comp_associator, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let Emap : join (∂Δ[n] : SSet.{u}) Δ[1] ⟶ C :=
    joinFunctor.map (𝟙 _ ×ₘ e₀.inv) ≫ α.inv ≫ joinFunctor.map (a ×ₘ 𝟙 Δ[0]) ≫ v
  have hE : joinInl _ Δ[1] ≫ Emap = (∂Δ[n]).ι ≫ fσ := by
    have h1 := joinInl_naturality (𝟙 (∂Δ[n] : SSet.{u})) e₀.inv
    have h2 := joinInl_naturality (𝟙 (∂Δ[n] : SSet.{u})) (joinInl (Δ[0] : SSet.{u}) Δ[0])
    rw [Category.id_comp] at h1 h2
    simp only [Emap, reassoc_of% h1]
    rw [← h2, Category.assoc, reassoc_of% hα₁, hva, hy]
  obtain ⟨E, hE'⟩ := exists_joinMap Emap hE
  refine ⟨c, E, joinMap_injective ?_, joinMap_injective ?_⟩
  · change joinMap (stdSimplex.map _ ≫ E) = _
    rw [joinMap_precomp, hE']
    simp only [Emap, ← Functor.map_comp_assoc, prod_comp, Category.id_comp]
    erw [he₁]
    rw [reassoc_of% hα₁, hva]
  · change joinMap (stdSimplex.map _ ≫ E) = _
    rw [joinMap_precomp, hE', joinMap_restrictTo, hc']
    simp only [Emap, ← Functor.map_comp_assoc, prod_comp, Category.id_comp]
    erw [he₀]
    rw [reassoc_of% hα₀, ← Functor.map_comp_assoc, prod_comp, Category.id_comp, sq.w]

private noncomputable def isInitial_boundaryZero : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

private instance isIso_joinInr_boundaryZero (X : SSet.{u}) :
    IsIso (joinInr (∂Δ[0] : SSet.{u}) X) := by
  let e := isInitial_boundaryZero.{u}.uniqueUpToIso initialIsInitial
  have key : joinInr (∂Δ[0] : SSet.{u}) X ≫ joinFunctor.map (e.hom ×ₘ 𝟙 X) =
      joinInr (⊥_ SSet.{u}) X := by
    rw [joinInr_naturality, Category.id_comp]
  have : IsIso (joinFunctor.map (e.hom ×ₘ 𝟙 X)) :=
    (joinFunctor.mapIso (e.prod (Iso.refl X))).isIso_hom
  have : IsIso (joinInr (∂Δ[0] : SSet.{u}) X ≫ joinFunctor.map (e.hom ×ₘ 𝟙 X)) := by
    rw [key]
    exact isIso_simplicialJoinInr_initial X
  exact IsIso.of_isIso_comp_right _ (joinFunctor.map (e.hom ×ₘ 𝟙 X))

/-- `∂Δ¹` is the right cone on the empty boundary `∂Δ⁰` with a vertex attached. This is the
case missing from `suffixPointJoinBoundary_isPushout`, which starts at `∂Δ²`. -/
private theorem boundaryOne_isPushout :
    IsPushout (joinInl (∂Δ[0] : SSet.{u}) Δ[0]) (∂Δ[0]).ι
      (inv (joinInr (∂Δ[0] : SSet.{u}) Δ[0]) ≫ boundary.ι 0) (boundary.ι 1) := by
  refine IsPushout.mk' boundary.hom_ext₀ (fun T φ φ' h₁ h₂ ↦ ?_) (fun T α β _ ↦ ?_)
  · apply boundary.hom_ext
    intro i
    fin_cases i
    · simpa using congrArg (joinInr (∂Δ[0] : SSet.{u}) Δ[0] ≫ ·) h₁
    · exact h₂
  · refine ⟨boundaryOneOfVertices (yonedaEquiv β)
      (yonedaEquiv (joinInr (∂Δ[0] : SSet.{u}) Δ[0] ≫ α)), ?_, ?_⟩
    · simp only [Category.assoc, boundaryOneOfVertices_face, ↓reduceIte,
        IsIso.inv_hom_id_assoc]
    · rw [boundaryOneOfVertices_face]
      exact ite_eq_right (by decide)

private theorem boundaryMove_of_hasCones {C : SSet.{u}}
    (h : ∀ m, HasCones C (∂Δ[m] : SSet.{u})) (n : ℕ) : BoundaryMove C n := by
  cases n with
  | zero => exact boundaryMove_of_isPushout boundaryOne_isPushout (h 1)
  | succ n => exact boundaryMove_of_isPushout (suffixPointJoinBoundary_isPushout n) (h (n + 2))

/-- In positive dimension the inclusion `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁` is the base of the right cone. -/
private theorem joinInl_comp_suffixPointJoinBoundaryIso (n : ℕ) :
    joinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ (suffixPointJoinBoundaryIso n).hom =
      boundaryToLastHorn (n + 1) := by
  rw [← cancel_mono (horn (n + 2) (Fin.last (n + 2))).ι, boundaryToLastHorn_comp_ι,
    Category.assoc, suffixPointJoinBoundaryIso_hom_ι, ← Category.assoc, joinInl_naturality,
    Category.assoc, suffixPointJoinStdIso_base]

/-- Extensions along `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁` are the right cones on `∂Δⁿ`. -/
private theorem hasCones_boundary {C : SSet.{u}}
    (h : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C, boundaryToLastHorn n ≫ g = f)
    (m : ℕ) : HasCones C (∂Δ[m] : SSet.{u}) := by
  intro f
  cases m with
  | zero =>
    obtain ⟨g, -⟩ := h 0 f
    exact ⟨stdSimplex.isTerminalObj₀.from _ ≫ horn.ι 1 0 (by decide) ≫ g, boundary.hom_ext₀⟩
  | succ n =>
    obtain ⟨g, hg⟩ := h (n + 1) f
    exact ⟨(suffixPointJoinBoundaryIso n).hom ≫ g, by
      rw [← Category.assoc, joinInl_comp_suffixPointJoinBoundaryIso, hg]⟩

/-! ### Induction over the cells of a finite simplicial set -/

/-- The nondegenerate `d`-simplices of `K` attached at once to its `d`-skeleton, as in
Mathlib's `relativeCellComplexOfMono`. -/
private noncomputable def skeletalCells (K : SSet.{u}) (d : ℕ) :
    HomotopicalAlgebra.AttachCells.{u} (fun (_ : Unit) ↦ (boundary.{u} d).ι)
      (relativeCellComplexOfMono.r (⊥ : K.Subcomplex).ι d) where
  ι := relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι d
  π _ := ()
  cofan₁ := _
  cofan₂ := _
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := relativeCellComplexOfMono.l _ d
  g₁ := relativeCellComplexOfMono.t _ d
  g₂ := relativeCellComplexOfMono.b _ d
  isPushout := relativeCellComplexOfMono.isPushout _ d

/-- Attach finitely many cells of one dimension, one at a time. -/
private theorem HasCones.of_attachCells {C X Y : SSet.{u}} [C.Quasicategory] {d : ℕ}
    (hmove : BoundaryMove C d) {f : X ⟶ Y}
    (c : HomotopicalAlgebra.AttachCells.{u} (fun (_ : Unit) ↦ (boundary.{u} d).ι) f)
    [Finite c.ι] (hX : HasCones C X) : HasCones C Y := by
  classical
  have : Fintype c.ι := Fintype.ofFinite _
  have key (s : Finset c.ι) : HasCones C (c.partialAttachment ↑s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact hX.of_iso c.partialAttachmentEmptyIso.symm
    | insert a s ha ih =>
      rw [Finset.coe_insert]
      exact hasCones_of_isPushout hmove
        (c.partialTransition_isPushout_insert ↑s a (Finset.mem_coe.not.2 ha)).flip ih
  have h := key Finset.univ
  rw [Finset.coe_univ] at h
  exact h.of_iso c.partialAttachmentUnivIso

/-- Right cones on all boundaries give right cones on all finite simplicial sets. -/
private theorem hasCones_of_finite {C K : SSet.{u}} [C.Quasicategory] [K.Finite]
    (h : ∀ m, HasCones C (∂Δ[m] : SSet.{u})) : HasCones C K := by
  let i := (⊥ : K.Subcomplex).ι
  have hd (d : ℕ) : HasCones C (skeletonOfMono i d : SSet.{u}) := by
    induction d with
    | zero =>
      have h0 : skeletonOfMono i 0 = ⊥ := by
        rw [skeletonOfMono_zero]
        exact Subfunctor.range_ι _
      exact (h 0).of_iso ((Subcomplex.isInitialBot.uniqueUpToIso isInitial_boundaryZero).symm ≪≫
        Subcomplex.eqToIso h0.symm)
    | succ d ih =>
      have : Finite (skeletalCells K d).ι :=
        Finite.of_injective (fun c : relativeCellComplexOfMono.Cell i d ↦ c.simplex)
          (fun _ _ ↦ relativeCellComplexOfMono.Cell.ext)
      exact HasCones.of_attachCells (boundaryMove_of_hasCones h d) (skeletalCells K d) ih
  obtain ⟨N, _⟩ := hasDimensionLT_of_finite K
  have htop : skeletonOfMono i N = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ N]
    intro j hj
    rw [skeletonOfMono_obj_eq_top i hj]
    exact Set.subset_univ _
  exact ((hd N).of_iso (Subcomplex.eqToIso htop)).of_iso (Subcomplex.topIso K)

/-! ### HTT Lemma 5.3.1.14 -/

/-- The reduction at the start of the printed proof of HTT Lemma 5.3.1.14. An ∞-category is
filtered if and only if every diagram indexed by the boundary of a simplex extends over its
right cone. -/
theorem isFiltered_iff_rightCone_boundary (C : SSet.{u}) [C.Quasicategory] :
    IsFiltered C ↔ ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : simplicialRightCone (∂Δ[n] : SSet.{u}) ⟶ C,
        simplicialRightConeDiagram.app (∂Δ[n] : SSet.{u}) ≫ g = f :=
  ⟨fun hC _ f ↦ ((isFiltered_iff C).1 hC).2 inferInstance f,
    fun h ↦ (isFiltered_iff C).2 ⟨inferInstance, fun _ _ f ↦ hasCones_of_finite h f⟩⟩

/-- The converse implication of HTT Lemma 5.3.1.14. An ∞-category in which every map
`∂Δⁿ ⟶ C` extends along the inclusion `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁`, for every `n ≥ 0`, is filtered. -/
theorem isFiltered_of_extend_boundaryToLastHorn {C : SSet.{u}} [C.Quasicategory]
    (h : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C, boundaryToLastHorn n ≫ g = f) :
    IsFiltered C :=
  (isFiltered_iff_rightCone_boundary C).2 (hasCones_boundary h)

/-- HTT Lemma 5.3.1.14. An ∞-category `C` is filtered if and only if every map `∂Δⁿ ⟶ C`
extends along the inclusion `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁`, for every `n ≥ 0`. -/
theorem isFiltered_iff_extend_boundaryToLastHorn (C : SSet.{u}) [C.Quasicategory] :
    IsFiltered C ↔ ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C, boundaryToLastHorn n ≫ g = f :=
  ⟨fun hC n f ↦ hC.extend_boundaryToLastHorn n f, isFiltered_of_extend_boundaryToLastHorn⟩

end HigherToposTheory
