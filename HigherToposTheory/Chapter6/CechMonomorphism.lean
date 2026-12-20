module

public import HigherToposTheory.Chapter6.MonomorphismCriteria
public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Descent of equivalences and the monomorphism half of HTT 6.2.3.4

[HTT Proposition 6.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)
(April 9, 2017, printed p. 586) has two parts. Let `V` be a colimit of the simplicial object `U•`
underlying a Čech nerve of `p : U → X`, and let `p₀ : V → X` be the induced map. The first part
says that `p₀` is a monomorphism. The second part, its universal property among monomorphisms
into `X`, is `CechTruncation.nonempty_edge_apex_iff`.

This module reduces the first part to a statement about the single object `U₀`, using the
universality of colimits once. All squares are edges of `Fun(Δ¹, C)` that are Cartesian for target
evaluation (HTT Lemma 6.1.1.1).

- `isEquivalenceEdge_apex_of_isCartesianTransformation`: **equivalences descend along universal
  colimits**. Let `β` be a Cartesian transformation whose target is a colimit diagram. If its
  arrows at the vertices of the diagram are equivalences, so is its arrow at the cone point. By
  universality the source of `β` is again a colimit diagram (HTT Lemma 6.1.3.3), and
  `isIso_apex_of_isColimitDiagram` compares the two colimits.
- `isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero`: over `N(Δ)ᵒᵖ` it is
  enough to know this at `[0]`. Every vertex `[n]` has an edge to `[0]`, and equivalences are
  stable under base change (`isEquivalenceEdge_source_of_isCartesianEdge`).
- `CechTruncation.isMonomorphism_apexEdge_of_exists`: in the setting of `CechTruncation`, the map
  `p₀ : V → X` is a monomorphism as soon as the base change of `p₀` along the map `U₀ → X` is an
  equivalence. Pull the whole diagram `U• → V → X` back along `p₀`. The arrow over `V` is the base
  change `V ×_X V → V` of `p₀` along itself, and it is an equivalence by descent from its value at
  `[0]`. Then `p₀` is a monomorphism by `isMonomorphism_of_isCartesianEdge`.

The source proof also shows that this base change is an equivalence. It identifies the pullbacks
`U₀ ×_V U₀` and `U₀ ×_X U₀` with `U₁` through the two Čech nerves and applies universality a second
time. That step is not formalized here.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **Equivalences descend along universal colimits.** Let `C` have universal `K`-indexed
colimits and let `β : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` be a Cartesian transformation whose target
`β ≫ arrowEndpoint C 1` is a colimit diagram. If the arrows of `β` at the vertices of `K` are
equivalences, then so is the arrow of `β` at the cone point. -/
theorem isEquivalenceEdge_apex_of_isCartesianTransformation {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape K C) (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hβ : IsCartesianTransformation β) (hd : IsColimitDiagram (β ≫ arrowEndpoint C 1))
    (hK : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (arrowVertexEquiv C ((simplicialJoinInl K Δ[0] ≫ β).app (op ⦋0⦌) k))) :
    IsEquivalenceEdge
      (arrowVertexEquiv C (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ β))) := by
  have h₀ := (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β hβ hd
  rw [← isIso_homMk_arrowVertexEdge_iff]
  exact isIso_apex_of_isColimitDiagram β h₀ hd fun k ↦
    (isIso_homMk_arrowVertexEdge_iff _).2 (hK k)

/-- **Descent along `N(Δ)ᵒᵖ`-indexed colimits, tested at `[0]`.** In the setting of
`isEquivalenceEdge_apex_of_isCartesianTransformation` for `K = N(Δ)ᵒᵖ`, it suffices that the arrow
of `β` at the vertex `[0]` is an equivalence. -/
theorem isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero {C : SSet.{u}}
    [C.Quasicategory] (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {β : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj C}
    (hβ : IsCartesianTransformation β) (hd : IsColimitDiagram (β ≫ arrowEndpoint C 1))
    (h₀ : IsEquivalenceEdge (arrowVertexEquiv C
      ((simplicialJoinInl _ Δ[0] ≫ β).app (op ⦋0⦌) (CechTruncation.degreeVertex 0)))) :
    IsEquivalenceEdge
      (arrowVertexEquiv C (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ β))) := by
  refine isEquivalenceEdge_apex_of_isCartesianTransformation hU hColim hβ hd fun k ↦ ?_
  obtain ⟨g⟩ := CechTruncation.nonempty_edge_degreeVertex_zero k
  let e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) :=
    SSet.yonedaEquiv.symm g.edge ≫ simplicialJoinInl _ Δ[0]
  have hc := (isCartesianTransformation_iff_cartesianEdges β).1 hβ e
  have hv (i : Fin 2) {x : (simplexCategoryNerve.{u}).op _⦋0⦌}
      (hx : (simplexCategoryNerve.{u}).op.δ i g.edge = x) :
      SSet.yonedaEquiv (stdSimplex.δ i ≫ e ≫ β) = (simplicialJoinInl _ Δ[0] ≫ β).app (op ⦋0⦌) x := by
    dsimp only [e]
    simp only [Category.assoc]
    rw [← Category.assoc (stdSimplex.δ i), stdSimplex.δ_comp_yonedaEquiv_symm, hx,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := isEquivalenceEdge_source_of_isCartesianEdge hc (by rw [hv 0 g.tgt_eq]; exact h₀)
  rwa [hv 1 g.src_eq] at h

namespace CechTruncation

variable {K C : SSet.{u}}

/-- The edge `V → X` of `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` from its inner cone point to its outer cone
point. In the setting of HTT Proposition 6.2.3.4 this is `p₀`. -/
@[expose] def apexEdge
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ

/-- The edge `k → X` of `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` from a vertex `k` of `K` to the outer cone point.
In the setting of HTT Proposition 6.2.3.4, at `k = [0]` this is `p : U₀ → X`. -/
@[expose] def baseEdge
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      ((SSet.const k ≫ simplicialJoinInl K Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ

private theorem δ_zero_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

/-- The target of the edge of a join `L ⋆ Δ⁰` from a vertex `a` of `L` to the cone point. -/
private theorem δ_zero_comp_joinEdge {L : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ L) :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) = simplicialJoinInr L Δ[0] := by
  rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality,
    Category.id_comp]

/-- The source of the edge of a join `L ⋆ Δ⁰` from a vertex `a` of `L` to the cone point. -/
private theorem δ_one_comp_joinEdge {L : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ L) :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) = a ≫ simplicialJoinInl L Δ[0] := by
  rw [← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality]

/-- **HTT Proposition 6.2.3.4, first part, reduced to `U₀`.** Let `C` have universal
`N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits. Let `Φ : (N(Δ)ᵒᵖ ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C`
be a diagram `U• → V → X` whose inner cone exhibits `V` as a colimit of `U•`. Suppose that the
base change of `p₀ : V → X` (`apexEdge Φ`) along `p : U₀ → X` (`baseEdge Φ [0]`) is an
equivalence: some edge `E` of `Fun(Δ¹, C)` over `p` into the arrow `p₀`, Cartesian for target
evaluation, has an equivalence as its source arrow. Then `p₀` is a monomorphism.

This holds for every simplicial object `U•` and every cone over it with apex `X`. Since Cartesian
lifts are unique up to equivalence (`isEquivalenceEdge_source_iff_of_isCartesianEdge`), the
hypothesis does not depend on the choice of `E`. -/
theorem isMonomorphism_apexEdge_of_exists [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (h : ∃ E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianEdge (arrowEndpoint C 1) E ∧
      E ≫ arrowEndpoint C 1 = baseEdge Φ (degreeVertex 0) ∧
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) = apexEdge Φ ∧
      IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)))) :
    IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (apexEdge Φ))) := by
  obtain ⟨E₁, hE₁, hE₁t, hE₁tgt, hE₁s⟩ := h
  let N := (simplexCategoryNerve.{u}).op
  let L := simplicialJoin N (Δ[0] : SSet.{u})
  let fv : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.const ((arrowVertexEquiv C).symm (apexEdge Φ))
  have hfv : arrowVertexEquiv C (SSet.yonedaEquiv fv) = apexEdge Φ := by
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have hf : fv ≫ arrowEndpoint C 1 = simplicialJoinInr L Δ[0] ≫ Φ := by
    rw [arrowEndpoint_of_point, hfv, edgeEndpointPoint_one, apexEdge]
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp]
  obtain ⟨β, hβ, hβt, hβapex⟩ := exists_isCartesianTransformation_of_apex hU.1 Φ fv hf
  have hcart (a : (Δ[0] : SSet.{u}) ⟶ L) : IsCartesianEdge (arrowEndpoint C 1)
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β) := by
    have := (isCartesianTransformation_iff_cartesianEdges β).1 hβ
      ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    simpa only [Category.assoc] using this
  have htgt (a : (Δ[0] : SSet.{u}) ⟶ L) : arrowVertexEquiv C (SSet.yonedaEquiv
      (stdSimplex.δ 0 ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β)) = apexEdge Φ := by
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp,
      hβapex, hfv]
  have hsrc (a : (Δ[0] : SSet.{u}) ⟶ L) :
      stdSimplex.δ 1 ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β =
      a ≫ simplicialJoinInl L Δ[0] ≫ β := by
    simp only [← Category.assoc]
    rw [δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality]
  -- The pullback of `p₀` along itself is the arrow of `β` over `V`.
  let βin := simplicialJoinInl L Δ[0] ≫ β
  have hβin : IsCartesianTransformation βin := fun e ↦ by
    simpa only [Category.assoc] using hβ (e ≫ simplicialJoinInl L Δ[0])
  have hβin_t : βin ≫ arrowEndpoint C 1 = simplicialJoinInl L Δ[0] ≫ Φ := by
    rw [Category.assoc, hβt]
  have hq := isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero hU hColim
    hβin (hβin_t ▸ hΦ) (by
      let a : (Δ[0] : SSet.{u}) ⟶ L := SSet.const (degreeVertex 0) ≫ simplicialJoinInl N Δ[0]
      have h' := (isEquivalenceEdge_source_iff_of_isCartesianEdge hE₁ (hcart a) (by
          apply SSet.yonedaEquiv.injective
          apply (arrowVertexEquiv C).injective
          rw [hE₁tgt, htgt]) (by
          rw [hE₁t, Category.assoc, Category.assoc, hβt]; rfl)).1 hE₁s
      rw [hsrc] at h'
      simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, a] at h'
      exact h')
  have hE := hcart (simplicialJoinInr N Δ[0])
  refine isMonomorphism_of_isCartesianEdge _ hE ?_ ?_ ?_
  · rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply, Category.assoc, Category.assoc, hβt]
    rfl
  · rw [htgt, SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
  · rw [hsrc]
    exact hq

end CechTruncation

end

end HigherToposTheory
