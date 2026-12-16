module

public import HigherToposTheory.Chapter4.GrothendieckSimplices
public import HigherToposTheory.Chapter4.Necklaces

/-!
# The left column of the HHR §6.2 square

Hebestreit, Heuts and Ruit, *A short proof of the straightening theorem* (arXiv:2111.00069),
§6.2, prove HTT Proposition 2.2.4.1 (their Theorem 6.5) by relating the comparison
`|Hom^R_S(s, t)|_Q ⟶ C[S](s, t)` to the forgetful functor `Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}` on
nerves (their Propositions 6.6 and 6.9). This gives a square whose vertical edges identify the
nerve of each necklace category with the corresponding mapping space. This module constructs
the left vertical edge for the Book's printed comparison `rightMappingComparison s t`. It proves
that the edge consists of weak homotopy equivalences for every simplicial set `K` in place of
`Hom^R_S(s, t)`. It is unit H1 of the plan on Hub issue #1871 (Hub issue #1919) and is not a
statement of HTT.

## The statement

Fix a family of shapes `real : Shape → DoublyPointedSSet` and a simplicial set `K`.

* `ShapedSimplices real K` is the category of shaped simplices over `K`: the Grothendieck
  construction of `σ ↦ ShapedOver real Iⁿ` over `Δ/K`, that is `shapedIntervalFunctor real K`.
  For `K = Hom^R_S(s, t)` it is `NecklaceRightMapping real S s t`, which is `Nec/I•/S_{s,t}`
  when the shapes are the necklaces.
* `shapedSimplicesHom real K` sends `(σ, p : real a ⟶ Iⁿ)` to the coherent Hom
  `C[real a](0, 1)`, through the functor `DoublyPointedSSet.realizedHomFunctor`.
* `shapedSimplicesCocone real K` is a cocone of these Homs with vertex
  `|K|_Q = rightMappingRealization.obj K`. Its leg at `(σ, p)` applies `C[p]` to land in
  `C[Iⁿ](0, 1) = Qⁿ`, then the generator `Qⁿ ⟶ |Δ[n]|_Q`, then the realization of `σ`.
* The left column is the zigzag `N(ShapedSimplices real K) ⟵ N(El F) ⟶ |K|_Q` of unit B
  (`HigherToposTheory.Chapter4.GrothendieckSimplices`) for this cocone. Its first map is the
  projection `Grothendieck.forget`; its second is `shapedSimplicesLastVertex real K`, which is
  `diagramSimplicesLastVertex` of the cocone.

`simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex` and
`simplicialGeometricWeakEquivalences_shapedSimplices_zigzag` prove that both maps are weak
homotopy equivalences under two hypotheses:

* `hval`: each `C[real a](0, 1)` is weakly contractible. This holds for categorical intervals
  (`IsCategoricalInterval.isWeaklyContractible_realizedHom`), so it follows from the hypothesis
  `hreal` of `HigherToposTheory.Chapter4.NecklaceReplacement`.
* `hfib`: each `ShapedOver real Iⁿ` has a weakly contractible nerve. This is the hypothesis
  `hfib` of HHR Lemma 6.12(b) and Proposition 6.9 in the Book.

`shapedSimplicesZigzagIso` is the resulting isomorphism in the homotopy category of Kan
complexes. For the necklaces, `hval` holds by HHR Lemma 6.11
(`isCategoricalInterval_necklaceShape`), so
`simplicialGeometricWeakEquivalences_shapedSimplices_zigzag_necklaceShape` needs only `hfib`.

The same span, with the same cocone, is proposed in a design note by ochachacha on Hub issue
#1919. That note also points out that the left column must keep the weight generators that
unit H2 uses, so it cannot be replaced by a composite through `K`.

## Comparison with the plan

The plan on Hub issue #1871 calls the left column the last-vertex map combined with the shape
forgetful functor. That composite is `N(ShapedSimplices real K) ⟶ N(Δ/K) ⟶ K`. It ends at `K`,
not at `|K|_Q`, the source of `rightMappingComparison s t`. No map from
`N(ShapedSimplices real K)` to `|K|_Q` is available, so the column has to pass through `N(El F)`,
whose map to `|K|_Q` is compatible with `rightMappingComparison` on generators. The plan's
composite enters only the proof, as
`simplicialGeometricWeakEquivalences_shapedSimplicesForget_comp_lastVertex`, and it is compared
with the left column only in the homotopy category of Kan complexes. The plan also lists only
`hfib`; the projection from `N(El F)` needs `hval` as well.

## How it enters the square of unit H2

Let `K = Hom^R_S(s, t)`. Let `F_L = shapedSimplicesHom real K`, and let `F_R` be the diagram
`x ↦ C[real x.shape](0, 1)` on `Nec/S_{s,t}`, with the canonical cocone over `C[S](s, t)` whose
leg at `x` is `C[x.arrow]`. Unit H2 uses the diagram

```
  N(Nec/I•/S_{s,t}) ──────── forget ────────▶ N(Nec/S_{s,t})
          ▲                                          ▲
          │                                          │
      N(El F_L) ─────────────────────────────▶ N(El F_R)
          │                                          │
          ▼                                          ▼
  |Hom^R_S(s, t)|_Q ── rightMappingComparison ──▶ C[S](s, t)
```

* The left column is this module.
* `F_L` is `F_R` restricted along `necklaceRightForget` (`necklaceRightForget_comp_shape`, by
  `rfl`). So the middle row is the functor induced by `necklaceRightForget`, and the upper square
  commutes.
* Each leg of `shapedSimplicesCocone` followed by `rightMappingComparison s t` is the leg of the
  canonical cocone at the image under `necklaceRightForget`
  (`shapedSimplicesCocone_app_comp_rightMappingComparison`, from the Book's
  `rightMappingComparison_generator`). With the naturality of unit B's map to the vertex, the
  lower square commutes. The naturality of unit B under a change of indexing category is left to
  unit H2.
* The top edge is HHR Proposition 6.9
  (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget`), and the right column is
  unit G (the Dugger–Spivak comparison). Two-out-of-three then makes
  `rightMappingComparison s t` a weak homotopy equivalence.

The square is used for one `K`, so naturality of the left column in `K` is not stated.

## The proof

HHR build their left column from Bousfield–Kan homotopy colimits. They compare the homotopy
colimit of the contractible values `C[NL](0, 1)` with the strict colimit by Dugger and Spivak's
Theorem 5.3 for each `Iⁿ`, and use that Q-realization preserves weak equivalences because `Q` is
Reedy cofibrant. The Book has none of these tools, and the proof here takes a different route.

* `N(El F) ⟶ N(ShapedSimplices real K)` is a weak homotopy equivalence by unit B, given `hval`.
* `N(ShapedSimplices real K) ⟶ N(Δ/K)` is one by the fibre criterion for Grothendieck
  constructions, given `hfib`. This is HHR Lemma 6.12(b) for an arbitrary `K`.
* `N(Δ/K) ⟶ K` is one by the last-vertex theorem of unit A
  (`HigherToposTheory.Chapter4.LastVertexMap`).
* The projection `|K|_Q ⟶ K` is one for every `K`. This is HTT Proposition 2.2.2.7 in the Book
  (`coherentRightMappingProjection_geometricWeakEquivalence`).

The left column followed by `|K|_Q ⟶ K` and the composite of the first three maps both come from
functors `El F ⥤ Δ/K`. These are related by the natural transformation
`shapedSimplicesProjectionTrans`, whose component at `(σ, p, x)` is
`x ≫ C[p] ≫ (Qⁿ ⟶ Δ[n])` over `K`. So the two maps agree in the homotopy category of Kan complexes
(`toKanHomotopyCategory_map_shapedSimplicesLastVertex_comp_projection`), and two-out-of-three
finishes the proof. The plan and the design note proposed instead to show that both sides preserve
colimits and monomorphisms in `K`, and to reduce to `K = Δ[n]` by the shared simplex tests. That
is not needed: the reduction to standard simplices already happens inside unit A and Proposition
2.2.2.7. The two maps to `K` are homotopic but not equal. Take `σ = 𝟙 Δ[1]` and a vertex of
`Q¹` in the image of the face `Q⁰ ⟶ Q¹` at `0`. It projects to the vertex `0` of `Δ[1]`, while
the last vertex of `σ` is `1`. So the natural transformation is not an identity.

## Status and sources

HTT does not state these results, and the proof follows no source text, so this is a
**non-source route**. The module is Book-local. It uses only the Book's coherent realization,
its Q-realization and the generic units A and B, so it is a candidate for moving to
lean-formalizations together with them (Hub issue #1898). The lemmas
`ShapedSimplices.fiberHom_id_hom_left` and `ShapedSimplices.fiberHom_comp_hom_left` are the
versions for an arbitrary `K` of `NecklaceRightMapping.fiberHom_id_hom_left` and
`NecklaceRightMapping.fiberHom_comp_hom_left`, with the same proofs; the latter are their cases
`K = Hom^R_S(s, t)`.
-/

public section

open CategoryTheory Limits Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.RightMappingComparison
  (realizedHom realizedHomMap realizedHomMap_id realizedHomMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Coherent Homs of doubly pointed simplicial sets -/

namespace DoublyPointedSSet

/-- The coherent Hom `C[X](0, 1)` between the two marked vertices, as a functor of the doubly
pointed simplicial set `X`. A doubly pointed map acts by its coherent realization. -/
@[expose, simps]
def realizedHomFunctor : DoublyPointedSSet.{u} ⥤ SSet.{u} where
  obj X := realizedHom coherentRealization coherentRealizationObjectsIso X.src X.tgt
  map f := realizedHomMap coherentRealization coherentRealizationObjectsIso f.hom f.map_src
    f.map_tgt
  map_id _ := realizedHomMap_id _ _ rfl _ _
  map_comp _ _ := (realizedHomMap_comp _ _ rfl _ _ _ _ _ _).symm

end DoublyPointedSSet

open DoublyPointedSSet (realizedHomFunctor)

/-! ### The weight `Qⁿ = C[Iⁿ](0, 1)` and its realization -/

section Weight

/-- The generator `Qⁿ ⟶ |Δ[n]|_Q` of the Q-realization of `Δ[n]`, where `Qⁿ = C[Iⁿ](0, 1)`. It
is the inverse of the shared identification of the realization of `Δ[n]` with `Qⁿ`, that is,
the unit of the left Kan extension along the standard simplices. -/
abbrev rightMappingIntervalGenerator (n : ℕ) :
    realizedHomFunctor.obj (rightMappingInterval.{u} n) ⟶ rightMappingRealization.obj Δ[n] :=
  (Quasicategories.rightMappingRealizationStdSimplexIso coherentRealization.{u}
    coherentRealizationObjectsIso).inv.app ⦋n⦌

/-- The generators are natural in the maps `Δ[m] ⟶ Δ[n]`, which act on `Qⁿ` through the
interval maps `Iᵐ ⟶ Iⁿ`. -/
@[reassoc]
theorem realizedHomFunctor_map_rightMappingIntervalMap_comp_generator {m n : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    realizedHomFunctor.map (rightMappingIntervalMap f) ≫ rightMappingIntervalGenerator n =
      rightMappingIntervalGenerator m ≫ rightMappingRealization.map f := by
  obtain ⟨k, rfl⟩ : ∃ k : ⦋m⦌ ⟶ ⦋n⦌, stdSimplex.map k = f :=
    ⟨_, stdSimplex.fullyFaithful.map_preimage f⟩
  exact (Quasicategories.rightMappingRealizationStdSimplexIso coherentRealization.{u}
    coherentRealizationObjectsIso).inv.naturality k

/-- The projection `Qⁿ ⟶ Δ[n]`: the generator followed by the projection `|Δ[n]|_Q ⟶ Δ[n]`
of HTT Proposition 2.2.2.7. -/
abbrev rightMappingIntervalProjection (n : ℕ) :
    realizedHomFunctor.obj (rightMappingInterval.{u} n) ⟶ Δ[n] :=
  rightMappingIntervalGenerator n ≫ coherentRightMappingProjection.app Δ[n]

/-- The projections `Qⁿ ⟶ Δ[n]` are natural in the maps `Δ[m] ⟶ Δ[n]`. -/
@[reassoc]
theorem realizedHomFunctor_map_rightMappingIntervalMap_comp_projection {m n : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    realizedHomFunctor.map (rightMappingIntervalMap f) ≫ rightMappingIntervalProjection n =
      rightMappingIntervalProjection m ≫ f := by
  rw [realizedHomFunctor_map_rightMappingIntervalMap_comp_generator_assoc, Category.assoc,
    coherentRightMappingProjection.naturality f]
  rfl

end Weight

/-! ### Shaped simplices -/

section ShapedSimplices

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (K : SSet.{u})

/-- The category of shaped simplices over `K`: the Grothendieck construction of
`σ ↦ ShapedOver real Iⁿ` over the category of simplices `Δ/K`. An object is a simplex
`σ : Δ[n] ⟶ K` with a shaped object `real a ⟶ Iⁿ`. For `K = Hom^R_S(s, t)` it is
`NecklaceRightMapping real S s t`, the category `Nec/I•/S_{s,t}` of HHR §6.2. -/
abbrev ShapedSimplices : Type u :=
  Grothendieck (shapedIntervalFunctor real K)

variable {real K}

/-- The map of shaped objects over the interval of a morphism of shaped simplices, after
postcomposition with the interval map of its map of simplices. -/
abbrev ShapedSimplices.fiberHom {X Y : ShapedSimplices real K} (f : X ⟶ Y) :
    ShapedOver.mk (real := real) X.fiber.shape
        (X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left) ⟶ Y.fiber :=
  f.fiber

/-- The map of shapes of a morphism of shaped simplices lies over the interval map of its map of
simplices. -/
theorem ShapedSimplices.fiberHom_w {X Y : ShapedSimplices real K} (f : X ⟶ Y) :
    (fiberHom f).hom.left ≫ Y.fiber.arrow =
      X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left :=
  ShapedOver.w _

/-- The map of shapes of an identity of shaped simplices is the identity. -/
theorem ShapedSimplices.fiberHom_id_hom_left (X : ShapedSimplices real K) :
    (fiberHom (𝟙 X)).hom.left = 𝟙 (real X.fiber.shape) := by
  dsimp only [fiberHom]
  rw [Grothendieck.id_fiber]
  have h : X.fiber.arrow ≫ rightMappingIntervalMap (𝟙 X.base : X.base ⟶ X.base).hom.left =
      X.fiber.arrow := by
    rw [CategoryOfSimplices.id_hom_left, rightMappingIntervalMap_id, Category.comp_id]
  exact ShapedOver.eqToHom_mk_hom_left h

/-- The map of shapes of a composite of shaped simplices is the composite of the maps of
shapes. -/
theorem ShapedSimplices.fiberHom_comp_hom_left {X Y Z : ShapedSimplices real K} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (fiberHom (f ≫ g)).hom.left = (fiberHom f).hom.left ≫ (fiberHom g).hom.left := by
  dsimp only [fiberHom]
  rw [Grothendieck.comp_fiber]
  have h : X.fiber.arrow ≫ rightMappingIntervalMap (f.base ≫ g.base).hom.left =
      (X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left) ≫
        rightMappingIntervalMap g.base.hom.left := by
    rw [CategoryOfSimplices.comp_hom_left, rightMappingIntervalMap_comp, Category.assoc]
  exact (congrArg (· ≫ (fiberHom f).hom.left ≫ (fiberHom g).hom.left)
    (ShapedOver.eqToHom_mk_hom_left h)).trans (Category.id_comp _)

variable (real K)

/-- The shape of a shaped simplex `(σ, real a ⟶ Iⁿ)`, the doubly pointed simplicial set
`real a`. A morphism acts by its map of shapes. -/
-- Reducible: `(shapedSimplicesShape real K).obj X` must be seen as `real X.fiber.shape` when
-- maps of shapes are composed with the maps of the fibres.
@[expose, reducible]
def shapedSimplicesShape : ShapedSimplices real K ⥤ DoublyPointedSSet.{u} where
  obj X := real X.fiber.shape
  map f := (ShapedSimplices.fiberHom f).hom.left
  map_id X := ShapedSimplices.fiberHom_id_hom_left X
  map_comp f g := ShapedSimplices.fiberHom_comp_hom_left f g

variable {real K} in
/-- The map of shapes of a morphism of shaped simplices lies over the interval map of its map
of simplices. -/
@[reassoc]
theorem shapedSimplicesShape_map_comp_arrow {X Y : ShapedSimplices real K} (f : X ⟶ Y) :
    (shapedSimplicesShape real K).map f ≫ Y.fiber.arrow =
      X.fiber.arrow ≫ rightMappingIntervalMap f.base.hom.left :=
  ShapedSimplices.fiberHom_w f

/-- The diagram `(σ, real a ⟶ Iⁿ) ↦ C[real a](0, 1)` of coherent Homs of the shapes. -/
abbrev shapedSimplicesHom : ShapedSimplices real K ⥤ SSet.{u} :=
  shapedSimplicesShape real K ⋙ realizedHomFunctor

/-- The cocone of the coherent Homs of the shapes over the Q-realization `|K|_Q`. The leg at
`(σ, p : real a ⟶ Iⁿ)` is `C[p] : C[real a](0, 1) ⟶ C[Iⁿ](0, 1) = Qⁿ`, followed by the
generator `Qⁿ ⟶ |Δ[n]|_Q` and the realization of `σ`. -/
@[expose, simps]
def shapedSimplicesCocone :
    shapedSimplicesHom real K ⟶ (Functor.const _).obj (rightMappingRealization.obj K) where
  app X := realizedHomFunctor.map X.fiber.arrow ≫ rightMappingIntervalGenerator X.base.dim ≫
    rightMappingRealization.map X.base.simplex
  naturality X Y f := by
    change realizedHomFunctor.map ((shapedSimplicesShape real K).map f) ≫
        realizedHomFunctor.map Y.fiber.arrow ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp_assoc, shapedSimplicesShape_map_comp_arrow,
      Functor.map_comp_assoc,
      realizedHomFunctor_map_rightMappingIntervalMap_comp_generator_assoc, ← Functor.map_comp,
      CategoryOfSimplices.w]

/-- **The left column of the HHR §6.2 square**, the map `N(El F) ⟶ |K|_Q` of unit B for the
cocone `shapedSimplicesCocone real K`. -/
abbrev shapedSimplicesLastVertex :
    nerve (DiagramSimplices (shapedSimplicesHom real K)) ⟶ rightMappingRealization.obj K :=
  diagramSimplicesLastVertex (shapedSimplicesCocone real K)

/-! ### Comparison with the projection to `K` -/

/-- The natural transformation from the comparison functor of the cocone, followed by the
projection `|K|_Q ⟶ K` of HTT Proposition 2.2.2.7, to the projection of `El F` to `Δ/K`. At
`(σ, p, x)` with `x : Δ[k] ⟶ C[real a](0, 1)` it is the map
`x ≫ C[p] ≫ (Qⁿ ⟶ Δ[n]) : Δ[k] ⟶ Δ[n]` over `K`. -/
@[expose]
def shapedSimplicesProjectionTrans :
    diagramSimplicesComparison (shapedSimplicesCocone real K ≫
        (Functor.const _).map (coherentRightMappingProjection.app K)) ⟶
      Grothendieck.forget (shapedSimplicesHom real K ⋙ categoryOfSimplicesFunctor) ⋙
        Grothendieck.forget (shapedIntervalFunctor real K) where
  app E := CategoryOfSimplices.homMk
    (E.simplex ≫ realizedHomFunctor.map E.base.fiber.arrow ≫
      rightMappingIntervalProjection E.base.base.dim) (by
      change _ = E.simplex ≫ (realizedHomFunctor.map E.base.fiber.arrow ≫
        rightMappingIntervalGenerator E.base.base.dim ≫
          rightMappingRealization.map E.base.base.simplex) ≫ coherentRightMappingProjection.app K
      rw [rightMappingIntervalProjection]
      simp only [Category.assoc]
      rw [coherentRightMappingProjection.naturality]
      rfl)
  naturality E E' g := CategoryOfSimplices.hom_ext (by
    change DiagramSimplices.homLeft g ≫ E'.simplex ≫ realizedHomFunctor.map E'.base.fiber.arrow ≫
        rightMappingIntervalProjection E'.base.base.dim =
      (E.simplex ≫ realizedHomFunctor.map E.base.fiber.arrow ≫
        rightMappingIntervalProjection E.base.base.dim) ≫ g.base.base.hom.left
    rw [DiagramSimplices.w_assoc]
    change E.simplex ≫ realizedHomFunctor.map ((shapedSimplicesShape real K).map g.base) ≫
      realizedHomFunctor.map E'.base.fiber.arrow ≫ _ = _
    rw [← Functor.map_comp_assoc, shapedSimplicesShape_map_comp_arrow, Functor.map_comp_assoc,
      realizedHomFunctor_map_rightMappingIntervalMap_comp_projection]
    simp only [Category.assoc])

/-- In the homotopy category of Kan complexes, the left column followed by the projection
`|K|_Q ⟶ K` is the projection of `El F` to the shaped simplices, followed by the shape
forgetful functor to `Δ/K` and the last-vertex map. The two maps to `N(Δ/K)` are related by
`shapedSimplicesProjectionTrans`. -/
theorem toKanHomotopyCategory_map_shapedSimplicesLastVertex_comp_projection :
    toKanHomotopyCategory.map (shapedSimplicesLastVertex real K) ≫
        toKanHomotopyCategory.map (coherentRightMappingProjection.app K) =
      toKanHomotopyCategory.map (nerveMap
          (Grothendieck.forget (shapedSimplicesHom real K ⋙ categoryOfSimplicesFunctor))) ≫
        toKanHomotopyCategory.map (nerveMap (Grothendieck.forget (shapedIntervalFunctor real K)) ≫
          categoryOfSimplicesLastVertex K) := by
  rw [← Functor.map_comp, shapedSimplicesLastVertex, ← diagramSimplicesLastVertex_comp_const_map,
    diagramSimplicesLastVertex, Functor.map_comp,
    toKanHomotopyCategory_map_nerveMap_eq_of_zigzag
      (Zigzag.of_hom (shapedSimplicesProjectionTrans real K)), ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

variable {real} in
/-- **The last-vertex map combined with the shape forgetful functor.** If the shaped objects
over every interval `Iⁿ` have a weakly contractible nerve, then
`N(ShapedSimplices real K) ⟶ N(Δ/K) ⟶ K` is a weak homotopy equivalence. The first map is a
weak homotopy equivalence by the fibre criterion for Grothendieck constructions, which is HHR
Lemma 6.12(b) for an arbitrary `K`, and the second by the last-vertex theorem. -/
theorem simplicialGeometricWeakEquivalences_shapedSimplicesForget_comp_lastVertex
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences
      (nerveMap (Grothendieck.forget (shapedIntervalFunctor real K)) ≫
        categoryOfSimplicesLastVertex K) := by
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget
      (shapedIntervalFunctor real K) fun x ↦ hfib x.dim)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp]
  infer_instance

variable {real} in
/-- **The left column of the HHR §6.2 square is a weak homotopy equivalence for every simplicial
set `K`.** Assume that the coherent Hom `C[real a](0, 1)` of every shape is weakly contractible
and that the shaped objects over every interval `Iⁿ` have a weakly contractible nerve. Then the
map `N(El F) ⟶ |K|_Q` of the cocone `shapedSimplicesCocone real K` is a weak homotopy
equivalence. -/
theorem simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex real K) := by
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget (shapedSimplicesHom real K)
      fun X ↦ hval X.fiber.shape)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_shapedSimplicesForget_comp_lastVertex K hfib)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence K)
  have : IsIso (toKanHomotopyCategory.map (shapedSimplicesLastVertex real K) ≫
      toKanHomotopyCategory.map (coherentRightMappingProjection.app K)) := by
    rw [toKanHomotopyCategory_map_shapedSimplicesLastVertex_comp_projection]
    infer_instance
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map (coherentRightMappingProjection.app K))

variable {real} in
/-- **The zigzag `N(ShapedSimplices real K) ⟵ N(El F) ⟶ |K|_Q`.** Under the hypotheses of
`simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex`, both maps are weak homotopy
equivalences. The first needs only the contractibility of the coherent Homs of the shapes. -/
theorem simplicialGeometricWeakEquivalences_shapedSimplices_zigzag
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences
        (nerveMap (Grothendieck.forget (shapedSimplicesHom real K ⋙ categoryOfSimplicesFunctor))) ∧
      simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex real K) :=
  ⟨simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget _ fun X ↦ hval X.fiber.shape,
    simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex K hval hfib⟩

variable {real} in
/-- The left column as an isomorphism between `N(ShapedSimplices real K)` and `|K|_Q` in the
homotopy category of Kan complexes: the inverse of the projection from `El F`, followed by the
map `N(El F) ⟶ |K|_Q`. -/
@[expose]
def shapedSimplicesZigzagIso
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    toKanHomotopyCategory.obj (nerve (ShapedSimplices real K)) ≅
      toKanHomotopyCategory.obj (rightMappingRealization.obj K) :=
  have h₁ := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_shapedSimplices_zigzag K hval hfib).1
  have h₂ := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_shapedSimplices_zigzag K hval hfib).2
  (@asIso _ _ _ _ (toKanHomotopyCategory.map
      (nerveMap (Grothendieck.forget (shapedSimplicesHom real K ⋙ categoryOfSimplicesFunctor))))
      h₁).symm ≪≫
    @asIso _ _ _ _ (toKanHomotopyCategory.map (shapedSimplicesLastVertex real K)) h₂

variable {real} in
/-- The zigzag isomorphism is the inverse of the projection followed by the left column. -/
theorem toKanHomotopyCategory_map_forget_comp_shapedSimplicesZigzagIso_hom
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hfib : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver real (rightMappingInterval.{u} n)))) :
    toKanHomotopyCategory.map
        (nerveMap (Grothendieck.forget (shapedSimplicesHom real K ⋙ categoryOfSimplicesFunctor))) ≫
        (shapedSimplicesZigzagIso K hval hfib).hom =
      toKanHomotopyCategory.map (shapedSimplicesLastVertex real K) := by
  simp [shapedSimplicesZigzagIso]

end ShapedSimplices

/-! ### Necklaces -/

/-- **The left column for necklaces.** The coherent Homs of the necklaces are weakly
contractible, since necklaces are categorical intervals (HHR Lemma 6.11). So if the necklaces
over every interval `Iⁿ` form a category with weakly contractible nerve, then both maps of the
zigzag `N(Nec/I•/K) ⟵ N(El F) ⟶ |K|_Q` are weak homotopy equivalences, for every simplicial set
`K`. -/
theorem simplicialGeometricWeakEquivalences_shapedSimplices_zigzag_necklaceShape (K : SSet.{u})
    (hfib : ∀ n : ℕ,
      IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap
        (Grothendieck.forget (shapedSimplicesHom necklaceShape K ⋙ categoryOfSimplicesFunctor))) ∧
      simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex necklaceShape K) :=
  simplicialGeometricWeakEquivalences_shapedSimplices_zigzag K
    (fun T ↦ (isCategoricalInterval_necklaceShape T).isWeaklyContractible_realizedHom) hfib

/-! ### The interface with the right column -/

section RightMappingSpace

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) {S : SSet.{u}} (s t : S _⦋0⦌)

/-- For `K = Hom^R_S(s, t)`, the shape of a shaped simplex is the shape of its image under
`necklaceRightForget : Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}`. So the diagram of the left column is the
diagram `x ↦ C[real x.shape](0, 1)` on `Nec/S_{s,t}` restricted along `necklaceRightForget`. -/
theorem necklaceRightForget_comp_shape :
    necklaceRightForget real S s t ⋙ ShapedOver.toPtdOver real S s t ⋙
        Over.forget (DoublyPointedSSet.mk S s t) =
      shapedSimplicesShape real (rightMappingSpace s t) :=
  rfl

/-- **The right square of HHR §6.2 commutes on generators.** For `K = Hom^R_S(s, t)`, the leg of
`shapedSimplicesCocone` at `(σ, p : real a ⟶ Iⁿ)` followed by the Book's comparison
`rightMappingComparison s t : |Hom^R_S(s, t)|_Q ⟶ C[S](s, t)` is the coherent realization
`C[real a](0, 1) ⟶ C[S](s, t)` of the composite `real a ⟶ Iⁿ ⟶ (S, s, t)`, which is the
object of `Nec/S_{s,t}` given by `necklaceRightForget`. -/
theorem shapedSimplicesCocone_app_comp_rightMappingComparison
    (X : NecklaceRightMapping real S s t) :
    (shapedSimplicesCocone real (rightMappingSpace s t)).app X ≫ rightMappingComparison s t =
      realizedHomFunctor.map ((necklaceRightForget real S s t).obj X).arrow := by
  have h := rightMappingComparison_generator s t X.base.simplex
  rw [shapedSimplicesCocone_app, Category.assoc, Category.assoc]
  exact (congrArg (realizedHomFunctor.map X.fiber.arrow ≫ ·) h).trans
    (realizedHomFunctor.map_comp X.fiber.arrow (rightMappingSimplexHom X.base.simplex)).symm

end RightMappingSpace

end

end HigherToposTheory
