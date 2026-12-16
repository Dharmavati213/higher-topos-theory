module

public import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter4.NecklaceReplacement
public import HigherToposTheory.Chapter4.RightMappingLeftColumn

/-!
# The HHR §6.2 square for the printed comparison, given the strict-fibre premise

Hebestreit, Heuts and Ruit, *A short proof of the straightening theorem* (arXiv:2111.00069),
§6.2, prove HTT Proposition 2.2.4.1 (their Theorem 6.5) with a square of weak homotopy
equivalences whose bottom edge is the comparison `|Hom^R_S(s, t)|_Q ⟶ C[S](s, t)`. This module
builds that square in the Book for the printed map `rightMappingComparison s t`. It shows that
the map is a weak homotopy equivalence for every quasicategory `S`, **assuming one premise that
is not proved here**. Every theorem below that mentions the premise is **conditional**. None of
them proves HTT Proposition 2.2.4.1 on its own. This is unit H2 of the plan on Hub issue #1871
(Hub issue #1929).

## The premise

`NecklaceStrictFibersContractible` is the following statement. Let `P` be a doubly pointed
simplicial set, `r` a natural number and `z : Δ[r] ⟶ C[P](0, 1)` a simplex. Consider the
canonical necklace cocone `shapedOverCocone necklaceShape P`. It is indexed by the category
`ShapedOver necklaceShape P` of necklaces `T ⟶ P`, written `Nec/P` below. Its value at `T ⟶ P`
is `C[T](α, ω)`, and its leg there is the coherent realization of `T ⟶ P`
(`DoublyPointedSSet.realizedHomFunctor.map`). The premise asks that the strict fibre over `z` of
the comparison functor of this cocone, unit B's `ComparisonFiber`
(`HigherToposTheory.Chapter4.GrothendieckSimplices`), have a weakly contractible nerve. It is
required for all `P`, `r` and `z`.

This premise is the only input of the route that this module does not prove. It is a result of
Dugger and Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814): their Proposition 4.3
together with their Proposition 4.10. Proposition 4.3 says that `C[P](0, 1)` is the colimit of
the cocone, so every strict fibre is non-empty and connected. Proposition 4.10 then gives that
the strict fibres are contractible.

The premise is discharged downstream by `necklaceStrictFibersContractible` in
`HigherToposTheory.Chapter4.NecklaceNormalForm` (unit F2, Hub issue #1933). That proof uses the
colimit statement of unit D2 (Hub issue #1923, Proposition 4.3 / Corollary 4.4) and the flagged
necklaces and flanked representatives of unit F1 (Hub issue #1925, §4 of the same paper). It
remains a named premise here so that this module does not have to import F2. The unconditional
theorem is `HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison`, in
that module. The consequences below are stated without the premise in
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences` (unit U6 of the plan on Hub issue
#1871, Hub issue #1942).

## The square

Let `K = Hom^R_S(s, t)`. The diagram is

```
  N(Nec/I•/S_{s,t}) ───── N(necklaceRightForget) ─────▶ N(Nec/S_{s,t})
          ▲                                                  ▲
          │ forget                                           │ forget
      N(El F_L) ──────── N(diagramSimplicesReindex) ──────▶ N(El F_R)
          │                                                  │
          ▼                                                  ▼
  |Hom^R_S(s, t)|_Q ───── rightMappingComparison s t ────▶ C[S](s, t)
```

* `F_R = shapedOverHom necklaceShape (S, s, t)` sends a necklace `T ⟶ S` to `C[T](α, ω)`. Its
  cocone over `C[S](s, t)` is `shapedOverCocone`. Unit H1's diagram `F_L = shapedSimplicesHom`
  is `F_R` restricted along `necklaceRightForget`, by `rfl`.
* The middle edge is `diagramSimplicesReindex`, Mathlib's `Grothendieck.pre` for a change of
  index category. It commutes with the projections to the index categories
  (`diagramSimplicesReindex_comp_forget`). It carries the comparison functor of a cocone to that
  of the whiskered cocone (`diagramSimplicesReindex_comp_diagramSimplicesComparison`). Both hold
  by `rfl`. Unit H1 left this naturality of unit B in the index category to the present unit.
* So the upper square commutes strictly. The lower square commutes strictly as well
  (`shapedSimplicesLastVertex_comp_rightMappingComparison`). Unit H1's cocone followed by
  `rightMappingComparison s t` is the cocone `shapedOverCocone` whiskered by
  `necklaceRightForget` (`shapedSimplicesCocone_comp_rightMappingComparison`, from H1's equation
  on generators). Unit B's map to the vertex is natural in the vertex.

Two-out-of-three in the homotopy category of Kan complexes, applied first to the upper and then
to the lower square, shows that the bottom edge is a weak homotopy equivalence when the other
five maps are. `simplicialGeometricWeakEquivalences_of_diagramSimplicesReindex` states
this for an arbitrary change of index category. In the square above the five maps are handled as
follows.

* The left column is unit H1. It needs the hypothesis `hfib`, that every `N(Nec/Iⁿ)` is weakly
  contractible.
* The top edge is HHR Proposition 6.9 in the Book
  (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom`). It needs
  `N(Nec/X)` to be weakly contractible whenever `C[X](0, 1)` is.
* The right column is unit B's zigzag for the necklace cocone over `(S, s, t)`. The projection
  is a weak homotopy equivalence since necklaces are categorical intervals (HHR Lemma 6.11,
  `isCategoricalInterval_necklaceShape`). The map to `C[S](s, t)` is one by the premise at
  `(S, s, t)`.

The same holds for the zigzag `N(Nec/P) ⟵ N(El F_P) ⟶ C[P](0, 1)` at an arbitrary `P`. Its
projection is a weak homotopy equivalence by HHR Lemma 6.11 (`hval`, supplied by
`isCategoricalInterval_necklaceShape`), not by the premise. Only the map to `C[P](0, 1)` uses the
premise, at `P`. Then `N(Nec/P)` is weakly contractible exactly when `C[P](0, 1)` is
(`NecklaceStrictFibersContractible.isWeaklyContractible_nerve_shapedOver_iff`). This gives the
hypothesis of Proposition 6.9. Since `C[Iⁿ](0, 1) = Qⁿ` is weakly contractible, it also gives
`hfib`. This is the form of HHR Remark 6.8 that the route needs.

The statements without the premise take an arbitrary family of shapes `real` with explicit
hypotheses (`simplicialGeometricWeakEquivalences_rightMappingComparison_of_shapedOver`). The
necklace statements take the premise and live in the namespace `NecklaceStrictFibersContractible`.

## Consequences

Under the premise, and again **conditionally**, the module derives the following.

* For every quasicategory, the first factor `f′` of the Book's reduction of Proposition 2.2.4.1
  is a weak homotopy equivalence
  (through `simplicialGeometricWeakEquivalences_rightMappingComparison_iff`).
* `rightMappingComparison a b` is a weak homotopy equivalence for every quasicategory and all
  vertices `a` and `b`. This is the hypothesis on all quasicategories of
  `SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison` and of the conditional
  comparison of Book PR #247, written `H` in the latter.
* The results that assume `H` then hold under the premise: Corollary 1.2.12.5, the final case of
  Example 1.2.12.7, one direction of Proposition 2.2.5.8 and step (3) of the proof of
  Theorem 2.2.5.1.

## Status and sources

The route is HHR §6.2 and their Theorem 6.5. HTT proves Proposition 2.2.4.1 differently, through
the straightening of `S_{/y} → S`. So with respect to HTT this is a **non-source route**. HHR
obtain their vertical edges from homotopy colimits, which they compare with strict colimits by
results of Dugger and Spivak. Here every square commutes strictly, and that comparison is
replaced by the strict-fibre premise. This design follows the H2 handoff by ochachacha on hub
issue #1871, which checked the argument in a local Lean probe on Book PR #267. The module is
Book-local.
The reindexing results are generic and belong with unit B, so they are candidates for moving to
`HigherToposTheory.Chapter4.GrothendieckSimplices` and, with it, to lean-formalizations (Hub issue
#1898). `shapedOverHom necklaceShape (K, a, b)` is the diagram of necklace homs of unit D1 (Hub
issue #1915), called `necklaceHomDiagram K a b` there. The two agree by `rfl` on the branch of
that unit. The diagram is defined here by composing existing functors, so that this unit does not
depend on D1.
-/

public section

open CategoryTheory Limits Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories (toKanHomotopyCategory IsFinal)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom)
open scoped Simplicial

universe u

namespace HigherToposTheory

open DoublyPointedSSet (realizedHomFunctor)

noncomputable section

/-! ### Change of index category

The change of index category `diagramSimplicesReindex` follows the H2 handoff by ochachacha on
hub issue #1871. -/

section Reindex

variable {𝒜 ℬ : Type u} [Category.{u} 𝒜] [Category.{u} ℬ] (G : 𝒜 ⥤ ℬ) (D : ℬ ⥤ SSet.{u})

/-- The functor of categories of simplices induced by a change of index category `G : 𝒜 ⥤ ℬ`.
It sends `(a, x)` with `x : Δ[n] ⟶ D(G a)` to `(G a, x)` and keeps the maps of standard
simplices. It is Mathlib's `Grothendieck.pre`. -/
abbrev diagramSimplicesReindex : DiagramSimplices (G ⋙ D) ⥤ DiagramSimplices D :=
  Grothendieck.pre (D ⋙ categoryOfSimplicesFunctor) G

/-- The change of index category commutes with the projections to the index categories. -/
theorem diagramSimplicesReindex_comp_forget :
    diagramSimplicesReindex G D ⋙ diagramSimplicesForget D =
      diagramSimplicesForget (G ⋙ D) ⋙ G :=
  rfl

/-- The upper square of HHR §6.2 for an arbitrary change of index category, on nerves. -/
theorem nerveMap_diagramSimplicesReindex_comp_forget :
    nerveMap (diagramSimplicesReindex G D) ≫ nerveMap (diagramSimplicesForget D) =
      nerveMap (diagramSimplicesForget (G ⋙ D)) ≫ nerveMap G :=
  rfl

variable {D} {Z : SSet.{u}} (ι : D ⟶ (Functor.const ℬ).obj Z)

/-- Changing the index category along `G` carries the comparison functor of a cocone `ι` to the
comparison functor of the whiskered cocone `G ⋙ ι`. -/
theorem diagramSimplicesReindex_comp_diagramSimplicesComparison :
    diagramSimplicesReindex G D ⋙ diagramSimplicesComparison ι =
      diagramSimplicesComparison (Functor.whiskerLeft G ι) :=
  rfl

/-- The map `N(DiagramSimplices D) ⟶ Z` is natural in the index category. -/
theorem nerveMap_diagramSimplicesReindex_comp_diagramSimplicesLastVertex :
    nerveMap (diagramSimplicesReindex G D) ≫ diagramSimplicesLastVertex ι =
      diagramSimplicesLastVertex (Functor.whiskerLeft G ι) :=
  rfl

/-- **Two-out-of-three for a change of index category.** Let `ι : D ⟶ const Z` be a cocone on
`D : ℬ ⥤ SSet` and `ι' : G ⋙ D ⟶ const Z'` a cocone on its restriction along `G : 𝒜 ⥤ ℬ`, and
let `f : Z' ⟶ Z` satisfy `ι' ≫ f = G ⋙ ι`. Suppose that `N(G)` is a weak homotopy equivalence,
that the values of `D` are weakly contractible, that the strict fibres of the comparison functor
of `ι` have weakly contractible nerves, and that `N(El (G ⋙ D)) ⟶ Z'` is a weak homotopy
equivalence. Then `f` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_diagramSimplicesReindex {Z' : SSet.{u}}
    (ι' : G ⋙ D ⟶ (Functor.const 𝒜).obj Z') (f : Z' ⟶ Z)
    (hfac : ι' ≫ (Functor.const 𝒜).map f = Functor.whiskerLeft G ι)
    (hG : simplicialGeometricWeakEquivalences (nerveMap G))
    (hD : ∀ b, IsWeaklyContractible (D.obj b))
    (hι : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z)))
    (hι' : simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex ι')) :
    simplicialGeometricWeakEquivalences f := by
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget (G ⋙ D)
      fun a ↦ hD (G.obj a))
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hG
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget D hD)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex ι hι)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hι'
  have : IsIso (toKanHomotopyCategory.map (nerveMap (diagramSimplicesReindex G D))) := by
    have : IsIso (toKanHomotopyCategory.map (nerveMap (diagramSimplicesReindex G D)) ≫
        toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget D))) := by
      rw [← Functor.map_comp, nerveMap_diagramSimplicesReindex_comp_forget, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (toKanHomotopyCategory.map (nerveMap (diagramSimplicesForget D)))
  have hsq : diagramSimplicesLastVertex ι' ≫ f =
      nerveMap (diagramSimplicesReindex G D) ≫ diagramSimplicesLastVertex ι := by
    rw [← diagramSimplicesLastVertex_comp_const_map, hfac]
    rfl
  have : IsIso (toKanHomotopyCategory.map (diagramSimplicesLastVertex ι') ≫
      toKanHomotopyCategory.map f) := by
    rw [← Functor.map_comp, hsq, Functor.map_comp]
    infer_instance
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (diagramSimplicesLastVertex ι')) _

end Reindex

/-! ### The cocone of shaped objects over a doubly pointed simplicial set -/

section ShapedOver

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (P : DoublyPointedSSet.{u})

/-- The shape `real a` of a shaped object `real a ⟶ P`. A morphism acts by its map of shapes. -/
abbrev shapedOverShape : ShapedOver real P ⥤ DoublyPointedSSet.{u} :=
  inducedFunctor _ ⋙ Over.forget P

/-- The diagram `(real a ⟶ P) ↦ C[real a](0, 1)` of coherent Homs of the shapes. For the
necklaces and `P = (K, a, b)` it is the diagram of necklace homs of Dugger and Spivak. -/
abbrev shapedOverHom : ShapedOver real P ⥤ SSet.{u} :=
  shapedOverShape real P ⋙ realizedHomFunctor

/-- The canonical cocone of the coherent Homs of the shapes over `C[P](0, 1)`. Its leg at
`p : real a ⟶ P` is the coherent realization `C[p] : C[real a](0, 1) ⟶ C[P](0, 1)`. For the
necklaces it is the cocone `rightCocone P` of the H2 handoff. -/
@[expose, simps]
def shapedOverCocone :
    shapedOverHom real P ⟶ (Functor.const _).obj (realizedHomFunctor.obj P) where
  app x := realizedHomFunctor.map x.arrow
  naturality x y f := by
    change realizedHomFunctor.map f.hom.left ≫ realizedHomFunctor.map y.arrow = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp, ShapedOver.w]

/-- **The zigzag `N(ShapedOver real P) ⟵ N(El F) ⟶ C[P](0, 1)`.** If the coherent Homs of the
shapes are weakly contractible (`hval`), the projection is a weak homotopy equivalence. If the
strict fibres of the comparison functor of the canonical cocone have weakly contractible nerves
(`hι`), so is the map to `C[P](0, 1)`. -/
theorem simplicialGeometricWeakEquivalences_shapedOver_zigzag
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hι : ∀ (r : ℕ) (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P),
      IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone real P) z))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesForget (shapedOverHom real P))) ∧
      simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex (shapedOverCocone real P)) :=
  simplicialGeometricWeakEquivalences_diagramSimplices_zigzag _ (fun x ↦ hval x.shape) hι

/-- The zigzag `N(ShapedOver real P) ⟵ N(El F) ⟶ C[P](0, 1)` as an isomorphism in the homotopy
category of Kan complexes. -/
@[expose]
def shapedOverZigzagIso
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hι : ∀ (r : ℕ) (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P),
      IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone real P) z))) :
    toKanHomotopyCategory.obj (nerve (ShapedOver real P)) ≅
      toKanHomotopyCategory.obj (realizedHomFunctor.obj P) :=
  diagramSimplicesZigzagIso (shapedOverCocone real P) (fun x ↦ hval x.shape) hι

/-- Under the hypotheses of `simplicialGeometricWeakEquivalences_shapedOver_zigzag`, the nerve
of `ShapedOver real P` is weakly contractible exactly when `C[P](0, 1)` is. -/
theorem isWeaklyContractible_nerve_shapedOver_iff
    (hval : ∀ a, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso (real a).src (real a).tgt))
    (hι : ∀ (r : ℕ) (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P),
      IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone real P) z))) :
    IsWeaklyContractible (nerve (ShapedOver real P)) ↔
      IsWeaklyContractible (realizedHomFunctor.obj P) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_shapedOver_zigzag real P hval hι).1).symm.trans
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_shapedOver_zigzag real P hval hι).2)

end ShapedOver

/-! ### The square for the printed comparison -/

section Square

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) {S : SSet.{u}} (s t : S _⦋0⦌)

/-- Unit H1's diagram on `Nec/I•/S_{s,t}` is the diagram of coherent Homs of the shapes over
`(S, s, t)` restricted along `necklaceRightForget`. -/
theorem necklaceRightForget_comp_shapedOverHom :
    necklaceRightForget real S s t ⋙ shapedOverHom real (DoublyPointedSSet.mk S s t) =
      shapedSimplicesHom real (rightMappingSpace s t) :=
  rfl

/-- Unit H1's cocone over `|Hom^R_S(s, t)|_Q` followed by `rightMappingComparison s t` is the
canonical cocone over `C[S](s, t)` whiskered by `necklaceRightForget`. -/
theorem shapedSimplicesCocone_comp_rightMappingComparison :
    shapedSimplicesCocone real (rightMappingSpace s t) ≫
        (Functor.const _).map (rightMappingComparison s t) =
      Functor.whiskerLeft (necklaceRightForget real S s t)
        (shapedOverCocone real (DoublyPointedSSet.mk S s t)) := by
  ext X : 2
  exact shapedSimplicesCocone_app_comp_rightMappingComparison real s t X

/-- **The lower square of HHR §6.2 commutes strictly.** Unit H1's left column followed by
`rightMappingComparison s t` is the change of index category along `necklaceRightForget`
followed by unit B's map `N(El F_R) ⟶ C[S](s, t)` for the canonical cocone. -/
theorem shapedSimplicesLastVertex_comp_rightMappingComparison :
    shapedSimplicesLastVertex real (rightMappingSpace s t) ≫ rightMappingComparison s t =
      nerveMap (diagramSimplicesReindex (necklaceRightForget real S s t)
          (shapedOverHom real (DoublyPointedSSet.mk S s t))) ≫
        diagramSimplicesLastVertex (shapedOverCocone real (DoublyPointedSSet.mk S s t)) := by
  rw [shapedSimplicesLastVertex, ← diagramSimplicesLastVertex_comp_const_map,
    shapedSimplicesCocone_comp_rightMappingComparison]
  rfl

/-- **The upper square of HHR §6.2 commutes strictly.** -/
theorem nerveMap_diagramSimplicesReindex_necklaceRightForget_comp_forget :
    nerveMap (diagramSimplicesReindex (necklaceRightForget real S s t)
          (shapedOverHom real (DoublyPointedSSet.mk S s t))) ≫
        nerveMap (diagramSimplicesForget (shapedOverHom real (DoublyPointedSSet.mk S s t))) =
      nerveMap (diagramSimplicesForget (shapedSimplicesHom real (rightMappingSpace s t))) ≫
        nerveMap (necklaceRightForget real S s t) :=
  rfl

/-- **The HHR §6.2 square for a family of shapes.** Let `S` be a quasicategory with vertices `s`
and `t`. Assume that

* `hreal`: every shape is a categorical interval;
* `hU4`: the shaped objects over every doubly pointed `X` with weakly contractible `C[X](0, 1)`
  form a category with weakly contractible nerve;
* `hι`: the strict fibres of the comparison functor of the canonical cocone over `C[S](s, t)`
  have weakly contractible nerves.

Then the printed comparison `rightMappingComparison s t` is a weak homotopy equivalence. The
left column is unit H1, the top edge is HHR Proposition 6.9 and the right column is unit B. -/
theorem simplicialGeometricWeakEquivalences_rightMappingComparison_of_shapedOver [S.Quasicategory]
    (hreal : ∀ a, IsCategoricalInterval (real a).toSSet (real a).src (real a).tgt)
    (hU4 : ∀ X : DoublyPointedSSet.{u}, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso X.src X.tgt) →
        IsWeaklyContractible (nerve (ShapedOver real X)))
    (hι : ∀ (r : ℕ) (z : (Δ[r] : SSet.{u}) ⟶
        realizedHom coherentRealization coherentRealizationObjectsIso s t),
      IsWeaklyContractible
        (nerve (ComparisonFiber (shapedOverCocone real (DoublyPointedSSet.mk S s t)) z))) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  simplicialGeometricWeakEquivalences_of_diagramSimplicesReindex
    (necklaceRightForget real S s t) (shapedOverCocone real (DoublyPointedSSet.mk S s t))
    (shapedSimplicesCocone real (rightMappingSpace s t)) (rightMappingComparison s t)
    (shapedSimplicesCocone_comp_rightMappingComparison real s t)
    (simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom real S s t
      hreal hU4)
    (fun x ↦ (hreal x.shape).isWeaklyContractible_realizedHom) hι
    (simplicialGeometricWeakEquivalences_shapedSimplicesLastVertex (rightMappingSpace s t)
      (fun a ↦ (hreal a).isWeaklyContractible_realizedHom)
      (fun n ↦ hU4 _ (isWeaklyContractible_realizedHom_rightMappingInterval n)))

end Square

/-! ### The strict-fibre premise for necklaces -/

/-- **The canonical strict-fibre premise for necklaces.** For every doubly pointed simplicial
set `P`, every `r` and every simplex `z : Δ[r] ⟶ C[P](0, 1)`, the strict fibre over `z` of the
comparison functor of the canonical necklace cocone `shapedOverCocone necklaceShape P` has a
weakly contractible nerve.

It is Dugger–Spivak Proposition 4.3 together with their Proposition 4.10: the first gives that
the strict fibres are non-empty and connected, the second that they are contractible. This
module does not prove it. It is discharged downstream by `necklaceStrictFibersContractible` in
`HigherToposTheory.Chapter4.NecklaceNormalForm` (unit F2, Hub issue #1933), which builds on
units D2 (Hub issue #1923) and F1 (Hub issue #1925). It remains a named premise here so that
this module does not have to import F2. The theorems of this module that assume it are
conditional. The unconditional form of the main one is
`HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison`. -/
@[expose]
def NecklaceStrictFibersContractible : Prop :=
  ∀ (P : DoublyPointedSSet.{u}) (r : ℕ) (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P),
    IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone necklaceShape P) z))

namespace NecklaceStrictFibersContractible

variable (h : NecklaceStrictFibersContractible.{u})
include h

/-- **The right zigzag, conditional on the premise.** For every doubly pointed `P`, both maps
of `N(Nec/P) ⟵ N(El F_P) ⟶ C[P](0, 1)` are weak homotopy equivalences. Only the map to
`C[P](0, 1)` uses the premise. The projection is one by HHR Lemma 6.11. -/
theorem simplicialGeometricWeakEquivalences_shapedOver_zigzag (P : DoublyPointedSSet.{u}) :
    simplicialGeometricWeakEquivalences
        (nerveMap (diagramSimplicesForget (shapedOverHom necklaceShape P))) ∧
      simplicialGeometricWeakEquivalences
        (diagramSimplicesLastVertex (shapedOverCocone necklaceShape P)) :=
  HigherToposTheory.simplicialGeometricWeakEquivalences_shapedOver_zigzag necklaceShape P
    (fun T ↦ (isCategoricalInterval_necklaceShape T).isWeaklyContractible_realizedHom) (h P)

/-- The right zigzag as an isomorphism between `N(Nec/P)` and `C[P](0, 1)` in the homotopy
category of Kan complexes, conditional on the premise. -/
@[expose]
def shapedOverZigzagIso (P : DoublyPointedSSet.{u}) :
    toKanHomotopyCategory.obj (nerve (ShapedOver necklaceShape P)) ≅
      toKanHomotopyCategory.obj (realizedHomFunctor.obj P) :=
  HigherToposTheory.shapedOverZigzagIso necklaceShape P
    (fun T ↦ (isCategoricalInterval_necklaceShape T).isWeaklyContractible_realizedHom) (h P)

/-- **HHR Remark 6.8 in the form used by the route, conditional on the premise.** For every
doubly pointed `P`, the nerve of `Nec/P` is weakly contractible exactly when `C[P](0, 1)` is. -/
theorem isWeaklyContractible_nerve_shapedOver_iff (P : DoublyPointedSSet.{u}) :
    IsWeaklyContractible (nerve (ShapedOver necklaceShape P)) ↔
      IsWeaklyContractible (realizedHomFunctor.obj P) :=
  HigherToposTheory.isWeaklyContractible_nerve_shapedOver_iff necklaceShape P
    (fun T ↦ (isCategoricalInterval_necklaceShape T).isWeaklyContractible_realizedHom) (h P)

/-- The hypothesis `hU4` of HHR Proposition 6.9 in the form
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom`, for necklaces
and conditional on the premise. -/
theorem isWeaklyContractible_nerve_shapedOver_of_realizedHom (X : DoublyPointedSSet.{u})
    (hX : IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso X.src X.tgt)) :
    IsWeaklyContractible (nerve (ShapedOver necklaceShape X)) :=
  (isWeaklyContractible_nerve_shapedOver_iff h X).2 hX

/-- The hypothesis `hfib` of units H1 and U5d for necklaces, conditional on the premise: the
necklaces over each interval `Iⁿ` form a category with weakly contractible nerve. -/
theorem isWeaklyContractible_nerve_shapedOver_rightMappingInterval (n : ℕ) :
    IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n))) :=
  isWeaklyContractible_nerve_shapedOver_of_realizedHom h _
    (isWeaklyContractible_realizedHom_rightMappingInterval n)

/-- **HHR Proposition 6.9 for necklaces, conditional on the premise.** For a quasicategory `S`,
the forgetful functor `Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}` is a weak homotopy equivalence on
nerves. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget (S : SSet.{u})
    [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget necklaceShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom necklaceShape S
    s t isCategoricalInterval_necklaceShape (isWeaklyContractible_nerve_shapedOver_of_realizedHom h)

/-- **The left column for necklaces, conditional on the premise.** For every simplicial set `K`,
both maps of unit H1's zigzag `N(Nec/I•/K) ⟵ N(El F) ⟶ |K|_Q` are weak homotopy
equivalences. -/
theorem simplicialGeometricWeakEquivalences_shapedSimplices_zigzag (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences
        (nerveMap (diagramSimplicesForget (shapedSimplicesHom necklaceShape K))) ∧
      simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex necklaceShape K) :=
  simplicialGeometricWeakEquivalences_shapedSimplices_zigzag_necklaceShape K
    (isWeaklyContractible_nerve_shapedOver_rightMappingInterval h)

/-- **The printed map of HTT Proposition 2.2.4.1 is a weak homotopy equivalence, conditional on
the premise.** For a quasicategory `S` with vertices `s` and `t`, if
`NecklaceStrictFibersContractible` holds, then `rightMappingComparison s t` is a weak homotopy
equivalence. The proof is the HHR §6.2 square, a non-source route. The premise is discharged by
`necklaceStrictFibersContractible` in `HigherToposTheory.Chapter4.NecklaceNormalForm` (unit F2),
and the unconditional theorem is
`HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison`. Its consequences
are stated without the premise in `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`.
-/
theorem simplicialGeometricWeakEquivalences_rightMappingComparison {S : SSet.{u}}
    [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  simplicialGeometricWeakEquivalences_rightMappingComparison_of_shapedOver necklaceShape s t
    isCategoricalInterval_necklaceShape (isWeaklyContractible_nerve_shapedOver_of_realizedHom h)
    (h (DoublyPointedSSet.mk S s t))

/-! ### Consequences, all conditional on the premise -/

/-- The hypothesis on all quasicategories that
`SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison` and
`SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences` assume, conditional on the
premise. -/
theorem forall_simplicialGeometricWeakEquivalences_rightMappingComparison :
    ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b) :=
  fun _ _ a b ↦ simplicialGeometricWeakEquivalences_rightMappingComparison h a b

/-- The first factor `f′` of the Book's reduction of HTT Proposition 2.2.4.1 is a weak homotopy
equivalence, conditional on the premise. This is the instance of Proposition 2.2.3.15 that the
reduction needs: the shared slice projection `S_{/t} → S` at the vertex `s`. -/
theorem simplicialGeometricWeakEquivalences_fiberToStraightening {S : SSet.{u}}
    [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (Quasicategories.Straightening.fiberToStraightening
      coherentRealization coherentRealizationObjectsIso
      (Quasicategories.Straightening.sliceProjection t) s) :=
  (simplicialGeometricWeakEquivalences_rightMappingComparison_iff s t).1
    (simplicialGeometricWeakEquivalences_rightMappingComparison h s t)

/-- **HTT Corollary 1.2.12.5 for a quasicategory, conditional on the premise.** A vertex is
final in the sense of Definition 1.2.12.1 exactly when it is strongly final. -/
theorem isHFinal_iff_isFinal {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison y fun x ↦
    simplicialGeometricWeakEquivalences_rightMappingComparison h x y

/-- **The first assertion of HTT Corollary 1.2.12.5, conditional on the premise.** A strongly
final vertex of a simplicial set is final. -/
theorem isHFinal_of_isFinal {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y) :
    SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison hy
    (forall_simplicialGeometricWeakEquivalences_rightMappingComparison h)

/-- **The final case of HTT Example 1.2.12.7, conditional on the premise.** An object of a small
category is final in the nerve, in the sense of Definition 1.2.12.1, exactly when it is
terminal. -/
theorem isHFinal_nerve_iff_nonempty_isTerminal {C : Type u} [Category.{u} C] (X : C) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_rightMappingComparison X fun Y ↦
    simplicialGeometricWeakEquivalences_rightMappingComparison h Y _

/-- **One direction of HTT Proposition 2.2.5.8, conditional on the premise.** Every map in the
shared `SSet.categoricalEquivalences` is a categorical equivalence in the sense of HTT
Definition 1.1.5.14. -/
theorem isCategoricalEquivalence_of_categoricalEquivalences {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : categoricalEquivalences f) : SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences
    (forall_simplicialGeometricWeakEquivalences_rightMappingComparison h) f hf

/-- **Step (3) of the proof of HTT Theorem 2.2.5.1, conditional on the premise.** A map with the
right lifting property against all monomorphisms is a categorical equivalence in the sense of
HTT Definition 1.1.5.14. -/
theorem isCategoricalEquivalence_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    SimplicialMap.IsCategoricalEquivalence p :=
  SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms
    (forall_simplicialGeometricWeakEquivalences_rightMappingComparison h) hp

end NecklaceStrictFibersContractible

end

end HigherToposTheory
