module

public import HigherToposTheory.Chapter5.UndercategoryMappingFiber
public import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion

/-!
# Summands of mapping spaces with contractible fibers (HTT Lemma 7.2.2.24, reduction)

[HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750)
(April 9, 2017, printed pp. 732–733) considers an Eilenberg-MacLane object `u : 1 ⟶ K(A, n)`, an
`n`-gerbe `X` with an isomorphism `φ : πₙ X ≃ X × A`, the summand `Map^φ(K(A, n), X)` of
`Map(K(A, n), X)` on the maps compatible with `φ`, and the map
`θ_φ : Map^φ(K(A, n), X) → Map(1, X)` given by composition with `u`.

The printed proof has two steps.

1. The homotopy fiber of `θ : Map(K(A, n), X) → Map(1, X)` over a point `f : 1 ⟶ X` is the mapping
   space `Map_{X_{1/}}(u, f)` of the undercategory. This is HTT Lemma 5.5.5.12
   (`UndercategoryMappingFiber.precompositionFiberIso`).
2. By HTT Proposition 7.2.2.12, this mapping space is the discrete set of endomorphisms `v` of `A`,
   and the fiber of `θ_φ` is the summand where `v = id_A`; so every fiber of `θ_φ` is
   contractible and `θ_φ` is a homotopy equivalence.

This module formalizes the first step and the conclusion for an arbitrary quasicategory, an
arbitrary arrow `u` and an arbitrary union of components `Map^P` of the space modeling
`Map(K, X)`: if, for every point `f`, the `P`-summand of `Map_{X_{1/}}(u, f)` is contractible,
then `θ_P` is a trivial Kan fibration
(`UndercategoryMappingFiber.rlp_monomorphisms_summandPrecompositionMap`).

The second step is not formalized: the homotopy sheaf `πₙ X` as an abelian group object of
`Disc(X_{/X})`, the notion of an Eilenberg-MacLane object classified by `A`, and Proposition
7.2.2.12 are not available. The contractibility of the summands is therefore an explicit
hypothesis, and HTT Lemma 7.2.2.24 itself is not claimed.

The space `CompositionSpace u y` models `Map(K, X)` through the trivial Kan fibration
`terminalComparison`, and `precompositionMap u y` is the Kan fibration modeling `θ`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (componentSubcomplex componentSubcomplexMap
  componentSubcomplexMap_ι isPullback_componentSubcomplexMap componentSubcomplex_fibration
  leftMappingSpace rlp_monomorphisms_of_fibration_of_trivial_vertexFibers)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.UndercategoryMappingFiber

noncomputable section

/-- A union of components is carried by an isomorphism to the union of the corresponding
components. -/
def componentSubcomplexIso {A B : SSet.{u}} (e : A ≅ B) (R : π₀ A → Prop) :
    (componentSubcomplex R : SSet.{u}) ≅
      (componentSubcomplex (fun c ↦ R (mapπ₀ e.inv c)) : SSet.{u}) where
  hom := componentSubcomplexMap e.hom R _ (fun c hc ↦ by
    rwa [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply])
  inv := componentSubcomplexMap e.inv _ R (fun _ hc ↦ hc)
  hom_inv_id := (cancel_mono (componentSubcomplex R).ι).1 (by
    rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
      Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := (cancel_mono (componentSubcomplex _).ι).1 (by
    rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
      Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp])

/-- Contractibility, in the form of the right lifting property against monomorphisms, is
invariant under isomorphism. -/
theorem rlp_monomorphisms_terminal_from_of_iso {A B : SSet.{u}} (e : A ≅ B)
    (h : (monomorphisms SSet.{u}).rlp (terminal.from A)) :
    (monomorphisms SSet.{u}).rlp (terminal.from B) := by
  rw [show terminal.from B = e.inv ≫ terminal.from A from terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ _) h

variable {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C)

/-- The restriction `θ_P : Map^P(K, X) ⟶ Map(1, X)` of the Kan fibration modeling precomposition
with the arrow `f` to the union of components selected by `P`. -/
def summandPrecompositionMap (P : π₀ (CompositionSpace f y) → Prop) :
    (componentSubcomplex P : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y) :=
  (componentSubcomplex P).ι ≫ precompositionMap f y

/-- The restriction of the precomposition fibration to a union of components is a Kan
fibration. -/
theorem fibration_summandPrecompositionMap [C.Quasicategory] (P : π₀ (CompositionSpace f y) → Prop) :
    Fibration (summandPrecompositionMap f y P) := by
  let := componentSubcomplex_fibration P
  let := fibration_precompositionMap f y
  unfold summandPrecompositionMap
  infer_instance

/-- The strict fiber of `θ_P` over a point `v` is the union of the components of the strict fiber
of `θ` over `v` which lie in `P`. -/
def summandFiberIso (P : π₀ (CompositionSpace f y) → Prop)
    (v : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y)) :
    pullback (summandPrecompositionMap f y P) v ≅
      (componentSubcomplex (fun c ↦ P (mapπ₀ (pullback.fst (precompositionMap f y) v) c)) :
        SSet.{u}) :=
  let k := pullback.fst (precompositionMap f y) v
  have hTop := (isPullback_componentSubcomplexMap k (fun c ↦ P (mapπ₀ k c)) P
    (fun _ ↦ Iff.rfl)).flip
  have hBot := IsPullback.of_hasPullback (precompositionMap f y) v
  (hTop.paste_vert hBot).isoPullback.symm

/-- **HTT Lemma 5.5.5.12, applied to a summand.** Let `f` be an arrow with source `x` and
`g : x ⟶ y` an arrow to the fixed target. The union of components of the undercategory mapping
space `Map_{C_{x/}}(f, g)` corresponding to `P`: a component belongs to it if its image in the
space `CompositionSpace f y` modeling `Map(K, X)` lies in `P`. -/
def undercategorySummand (P : π₀ (CompositionSpace f y) → Prop) (g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) (hy : targetPoint ≫ g = y) :
    (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)).Subcomplex :=
  componentSubcomplex fun c ↦ P (mapπ₀ ((precompositionFiberIso f g h).inv ≫
    pullback.fst (precompositionMap f (targetPoint ≫ g)) (originalPoint f g h) ≫
      eqToHom (by rw [hy])) c)

private theorem pointFiberIso_eqToHom {a y y' : (Δ[0] : SSet.{u}) ⟶ C} (e : y' = y) :
    (pointFiberIso a y').hom ≫ eqToHom (by rw [e]) =
      eqToHom (by rw [e]) ≫ (pointFiberIso a y).hom := by
  subst e
  simp

private theorem eqToHom_fst {p : (Δ[0] : SSet.{u}) ⟶ C} {y y' : (Δ[0] : SSet.{u}) ⟶ C}
    (e : y' = y) :
    eqToHom (by rw [e]) ≫ pullback.fst (simplicialUndercategoryProjection p) y =
      pullback.fst (simplicialUndercategoryProjection p) y' := by
  subst e
  simp

/-- Every point of the source mapping space `Map(x, y)` is represented by an actual arrow
`g : x ⟶ y`. -/
theorem exists_eq_originalPoint
    (v : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y)) :
    ∃ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y), v = originalPoint f g h ≫ eqToHom (by rw [hy]) := by
  let w := v ≫ (pointFiberIso (sourcePoint ≫ f) y).inv
  let c := SSet.yonedaEquiv (w ≫ pullback.fst _ _)
  let gh := simplicialUndercategoryVertexEquiv (sourcePoint ≫ f) c
  have hc : SSet.const c = w ≫ pullback.fst _ _ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hslice : sliceArrow f gh.1 gh.2 = c := by
    rw [sliceArrow]
    exact (simplicialUndercategoryVertexEquiv (sourcePoint ≫ f)).symm_apply_apply c
  have hy : targetPoint ≫ gh.1 = y := by
    have h₁ : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialUndercategoryProjection (sourcePoint ≫ f) = targetPoint ≫ gh.1 := by
      rw [simplicialUndercategoryProjection_homEquiv]
      have he : (simplicialUndercategoryHomEquiv (sourcePoint ≫ f) Δ[0]
          (SSet.const c)).val = gh.1 := by
        rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
      rw [he]
    rw [← h₁, hc, Category.assoc, pullback.condition, ← Category.assoc w]
    rw [show (w ≫ pullback.snd _ _ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  refine ⟨gh.1, gh.2, hy, ?_⟩
  have hw : w = originalPointStrict f gh.1 gh.2 ≫ eqToHom (by rw [hy]) := by
    apply pullback.hom_ext
    · rw [Category.assoc (originalPointStrict _ _ _), eqToHom_fst hy, originalPointStrict_fst,
        hslice, hc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [originalPoint, Category.assoc, pointFiberIso_eqToHom hy, ← Category.assoc, ← hw]
  simp [w]

/-- **HTT Lemma 7.2.2.24, homotopy-theoretic part.** Let `f : x ⟶ k` be an arrow of a
quasicategory (in the source: `u : 1 ⟶ K(A, n)`), let `y` be an object (the gerbe `X`), and
let `P` select a union of components of the space `CompositionSpace f y` modeling `Map(k, y)`
(the summand `Map^φ(K(A, n), X)`). Suppose that for every arrow `g : x ⟶ y` the summand of the
undercategory mapping space `Map_{C_{x/}}(f, g)` selected by `P` is contractible (in the source:
by Proposition 7.2.2.12 this mapping space is the discrete set of endomorphisms of `A`, and the
summand is the point `id_A`). Then precomposition with `f` restricted to the summand,
`θ_P : Map^P(k, y) ⟶ Map(x, y)`, is a trivial Kan fibration. -/
theorem rlp_monomorphisms_summandPrecompositionMap [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop)
    (hP : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y),
      (monomorphisms SSet.{u}).rlp
        (terminal.from (undercategorySummand f y P g h hy : SSet.{u}))) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap f y P) := by
  let := fibration_summandPrecompositionMap f y P
  refine rlp_monomorphisms_of_fibration_of_trivial_vertexFibers _ (fun v ↦ ?_)
  obtain ⟨g, h, hy, rfl⟩ := exists_eq_originalPoint f y v
  subst hy
  rw [eqToHom_refl, Category.comp_id]
  refine rlp_monomorphisms_terminal_from_of_iso (summandFiberIso f _ P _).symm ?_
  refine rlp_monomorphisms_terminal_from_of_iso
    (componentSubcomplexIso (precompositionFiberIso f g h) _).symm ?_
  have hsub : componentSubcomplex (fun c ↦ P (mapπ₀ (pullback.fst
      (precompositionMap f (targetPoint ≫ g)) (originalPoint f g h))
        (mapπ₀ (precompositionFiberIso f g h).inv c))) =
      undercategorySummand f _ P g h rfl := by
    unfold undercategorySummand
    congr 1
    funext c
    rw [eqToHom_refl, Category.comp_id, mapπ₀_comp_apply]
  rw [hsub]
  exact hP g h rfl

/-- **HTT Lemma 7.2.2.24, homotopy-theoretic part, as a homotopy equivalence.** Under the
hypotheses of `rlp_monomorphisms_summandPrecompositionMap`, `θ_P` has a simplicial homotopy
inverse. -/
theorem hasSimplicialHomotopyInverse_summandPrecompositionMap [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop)
    (hP : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y),
      (monomorphisms SSet.{u}).rlp
        (terminal.from (undercategorySummand f y P g h hy : SSet.{u}))) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (summandPrecompositionMap f y P) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_summandPrecompositionMap f y P hP)

end

end HigherToposTheory.UndercategoryMappingFiber
