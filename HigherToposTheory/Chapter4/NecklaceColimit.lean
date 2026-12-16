module

public import HigherToposTheory.Chapter4.NecklaceHomCategory
import HigherToposTheory.Chapter1.CoherentPosetHom
import LeanFormalizations.Quasicategories.SimplicialThickeningJoin

/-!
# Coherent homs as colimits over necklaces

This module proves that the necklace simplicial category `𝓗_K` of
`HigherToposTheory.Chapter4.NecklaceHomCategory` is the coherent realization `C[K]`, naturally in
the simplicial set `K`. It is unit D2 of the Dugger–Spivak route to HTT Proposition 2.2.4.1 (hub
issue #1923, tracker hub issue #1871) and is not a statement of HTT. It formalizes Dugger and
Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814), Proposition 4.3, and the form of
their Corollary 4.4 that later units use: the coherent hom `C[K](a, b)` is the colimit of the
coherent homs `C[T](α, ω)` over the necklaces `T ⟶ (K, a, b)`.

## The comparison

Write `Nec(K, a, b)` for the category of necklaces `T ⟶ (K, a, b)`. A necklace `x` induces the
map `realizedHomMap` from `C[T](α, ω)` to `C[K](a, b)`. These maps form the canonical cocone
`necklaceHomCocone K a b`, and they induce `necklaceHomToRealized K a b : E_K(a, b) ⟶ C[K](a, b)`
on the colimit. With the objects of `C[K]` labelled by the vertices of `K`, these maps form the
simplicial functor `necklaceHomToCoherent K : 𝓗_K ⟶ C[K]`. Compatibility with identities and
composition is checked on generators. The wedge `T ∨ T' ⟶ K` restricts to the two necklaces, so
composition on generators maps to composition in `C[K]`. The functors are natural in `K`
(`necklaceHomCategoryToCoherent : 𝓗 ⟶ C`).

## Standard simplices

For the standard simplex `Δ[n]` and vertices `i ≤ j`, the interval face `[i, j] → Δ[n]` is a
terminal necklace from `i` to `j` (`isTerminalIntervalNecklace`). The vertices of a necklace map
monotonically to `Δ[n]`, because each edge `[k, k + 1]` of the necklace maps to an edge. So every
necklace from `i` to `j` lands in the face and factors through it uniquely. The face is a
necklace with one bead, or the point when `i = j`. The coherent realization of the inclusion
`Δ[j - i] ⟶ Δ[n]` is an isomorphism on homs, because the ordinal thickening of a convex order
embedding is (`isIso_simplicialThickening_map` of lean-formalizations). For `j < i` there are no
necklaces from `i` to `j` (`isEmpty_necklace_stdSimplex`), and `C[Δ[n]](i, j)` is empty
(`isEmpty_realizedHom_stdSimplex`). Hence `φ_{Δ[n]}` is an isomorphism on every hom. It is
bijective on objects, so it is an isomorphism of simplicial categories
(`isIso_necklaceHomToCoherent_stdSimplex`). This argument follows a design note by ochachacha
on hub issue #1903; the pairs `(1, 2)` and `(2, 1)` in `Δ[2]` are its test cases.

## The inverse

The Book defines `C` as the left Kan extension of the ordinal thickening along the standard
simplices. A map out of `C` is therefore determined by its restriction to the standard
simplices, and any compatible family on the standard simplices extends. On the standard
simplices, `φ` is an isomorphism, so the unit of the Kan extension followed by `φ⁻¹` extends to
`ψ : C ⟶ 𝓗` (`coherentToNecklaceHomCategory`). Its adjunct under `C ⊣ N` is the map
`h_K : K ⟶ N(𝓗_K)` (`necklaceNerveMap`). Unwinding the adjunction, `h_K` sends an `n`-simplex
`σ` to the composite of `C[Δ[n]] ⟶ 𝓗_{Δ[n]}` with `𝓗_σ`; this description is not stated in
Lean.

* *`φ ∘ ψ = 𝟙`.* Both maps out of the Kan extension agree on the standard simplices
  (`coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent`). In adjunct form,
  `h_K` followed by `N(φ_K)` is the unit of `C ⊣ N`.
* *`ψ ∘ φ = 𝟙`.* This is checked on homs and on generators
  (`necklaceHomToRealized_comp_realizedToNecklaceHom`). By naturality of `φ` and `ψ`, the
  generator of a necklace `x : T ⟶ K` is the image of the generator of the identity necklace of
  `T`. The identity is terminal among the necklaces in `T` from `α` to `ω`
  (`isTerminalNecklaceId`, via `ShapedOver.isTerminalMk`). So the colimit leg at the identity
  is an isomorphism inverse to `φ_T`, and `ψ_T` agrees with it on `C[T](α, ω)`
  (`realizedToNecklaceHom_necklaceShape`).

`necklaceHomCategoryIso : 𝓗 ≅ C` is the resulting natural isomorphism.

## The hom-level statement

Each comparison of homs `necklaceHomToRealized K a b` is an isomorphism, so the canonical cocone is
a colimit cocone (`isColimitNecklaceHomCocone`). This is the form used by units F1, G and H2 of
tracker #1871.

## Comparison with Dugger and Spivak

Dugger and Spivak start from necklaces, where the identity is a terminal necklace. They then map
the colimit over the simplices of `S` of the necklace categories of the simplices to `E_S`. This
map is injective because its composite with `E_S ⟶ C(S)` is an isomorphism. It is surjective by
naturality applied to the identity necklaces. The route here is the same. Their colimit map is
`ψ`; injectivity is `φ ∘ ψ = 𝟙` and surjectivity is `ψ ∘ φ = 𝟙`. Their first step is used for
the standard simplices at all pairs of vertices. There the identity of `Δ[n]` is terminal only
between `0` and `n`. For the other pairs, the interval face plays its role, as in the note on
hub #1903. Here the colimit over simplices is the Book's Kan extension, not a colimit of
simplicial categories, and the two identities are equalities of maps.

## Implementation notes

* The private lemmas on the vertices of a necklace in `Δ[n]` (`necklace_app_apply`,
  `monotone_necklace_app`) restate `app_apply_eq_necklaceVertexFun` and
  `necklaceVertexFun_monotone` of `HigherToposTheory.Chapter4.NecklaceMaps` (unit E1, on Book
  main). That module is not in the base of this branch. Once it is, the private lemmas should be
  replaced by it.
* The private lemmas `eId_comp_homMap` and `eComp_comp_homMap` restate the private lemmas
  `homMap_comp_eId` and `homMap_comp_eComp` of `HigherToposTheory.Chapter4.NecklaceHomCategory`
  for transports along `homMap`. The private lemma `ι_mk_eq` restates its `ι_mk_app_eq` for maps.
* Several proofs use `Eq.trans` with explicit terms instead of `rw`. The objects of the necklace
  diagrams agree with coherent homs only after unfolding exposed definitions, and `rw` then
  produces terms that are not type correct at reducible transparency.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory EnrichedCategory
open LeanFormalizations.Quasicategories.RightMappingComparison
  (realizedHom realizedHomMap homMap homMap_comp vertex vertex_map realizedHomMap_id
    realizedHomMap_comp)
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The coherent hom `C[X](x, y)`. -/
local notation "𝓒" => realizedHom coherentRealization coherentRealizationVerticesIso
/-- The object of the coherent realization at a vertex. -/
local notation "𝓥" => vertex coherentRealization coherentRealizationVerticesIso
/-- The map of coherent homs induced by a map of simplicial sets. -/
local notation "ρ" => realizedHomMap coherentRealization coherentRealizationVerticesIso

/-! ### Enriched functors -/

section EnrichedFunctors

variable {A B C : SmallSimplicialCategory.{u}}

/-- Equal enriched functors have the same maps on homs, after transport along the equality of
the objects. -/
theorem homMap_eq_map_of_eq {F G : A ⟶ B} (e : F = G) {a b : A} (ha : F.obj a = G.obj a)
    (hb : F.obj b = G.obj b) : homMap F ha hb = G.map a b := by
  subst e
  exact Category.comp_id _

/-- `homMap` depends only on the enriched functor. -/
theorem homMap_congr {F G : A ⟶ B} (e : F = G) {a b : A} {c d : B} (ha : F.obj a = c)
    (hb : F.obj b = d) (ha' : G.obj a = c) (hb' : G.obj b = d) :
    homMap F ha hb = homMap G ha' hb' := by
  subst e
  rfl

private theorem comp_eqToHom_comp_eqToHom {X Y Z : SSet.{u}} (f : X ⟶ Y) (h₁ : Y = Z)
    (h₂ : Z = Y) : (f ≫ eqToHom h₁) ≫ eqToHom h₂ = f := by
  subst h₁
  simp

/-- An enriched functor preserves identities after transport to a prescribed object. -/
private theorem eId_comp_homMap (F : A ⟶ B) {a : A} {c : B} (ha : F.obj a = c) :
    eId SSet.{u} a ≫ homMap F ha ha = eId SSet.{u} c := by
  subst ha
  simpa only [homMap, eqToHom_refl, Category.comp_id] using F.map_id a

/-- An enriched functor commutes with composition after transport to prescribed objects. -/
private theorem eComp_comp_homMap (F : A ⟶ B) {a b c : A} {a' b' c' : B} (ha : F.obj a = a')
    (hb : F.obj b = b') (hc : F.obj c = c') :
    eComp SSet.{u} a b c ≫ homMap F ha hc =
      (homMap F ha hb ⊗ₘ homMap F hb hc) ≫ eComp SSet.{u} a' b' c' := by
  subst ha hb hc
  simpa only [homMap, eqToHom_refl, Category.comp_id] using F.map_comp a b c

/-- **Lifting along an enriched functor that is an isomorphism on homs.** If `F : A ⟶ B` is an
isomorphism on all homs, an enriched functor `G : C ⟶ B` lifts along `F` to any choice `o` of
objects of `A` over the objects of `G`. -/
@[expose] def liftOfIsIsoMap (F : A ⟶ B) [∀ a b, IsIso (F.map a b)] (G : C ⟶ B) (o : C → A)
    (ho : ∀ c, F.obj (o c) = G.obj c) : C ⟶ A where
  obj := o
  map c d := homMap G (ho c).symm (ho d).symm ≫ inv (F.map (o c) (o d))
  map_id c := by
    rw [← cancel_mono (F.map (o c) (o c)), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, F.map_id]
    exact eId_comp_homMap G _
  map_comp c d e := by
    rw [← cancel_mono (F.map (o c) (o e))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, EnrichedFunctor.map_comp,
      tensorHom_comp_tensorHom_assoc]
    exact eComp_comp_homMap G _ _ _

theorem liftOfIsIsoMap_comp (F : A ⟶ B) [∀ a b, IsIso (F.map a b)] (G : C ⟶ B) (o : C → A)
    (ho : ∀ c, F.obj (o c) = G.obj c) : liftOfIsIsoMap F G o ho ≫ F = G :=
  EnrichedFunctor.ext _ ho fun c d ↦ by
    change ((homMap G (ho c).symm (ho d).symm ≫ inv (F.map (o c) (o d))) ≫ F.map _ _) ≫ _ = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, homMap]
    exact comp_eqToHom_comp_eqToHom _ _ _

/-- An enriched functor that is injective on objects and a monomorphism on homs is a
monomorphism of small simplicial categories. -/
theorem eq_of_comp_eq_comp_of_injective_obj (F : A ⟶ B) (hF : Function.Injective F.obj)
    [∀ a b, Mono (F.map a b)] {G₁ G₂ : C ⟶ A} (h : G₁ ≫ F = G₂ ≫ F) : G₁ = G₂ := by
  have hobj (c : C) : G₁.obj c = G₂.obj c := hF (congrArg (fun H : C ⟶ B ↦ H.obj c) h)
  refine EnrichedFunctor.ext _ hobj fun c d ↦ ?_
  change homMap G₁ (hobj c) (hobj d) = G₂.map c d
  rw [← cancel_mono (F.map (G₂.obj c) (G₂.obj d))]
  have e := homMap_comp (F := G₁) (G := F) (H := G₁ ≫ F) rfl (hobj c) (hobj d) rfl rfl
    (congrArg F.obj (hobj c)) (congrArg F.obj (hobj d))
  exact (congrArg (homMap G₁ (hobj c) (hobj d) ≫ ·) (Category.comp_id _).symm).trans
    (e.trans (homMap_eq_map_of_eq h _ _))

/-- **An enriched functor that is bijective on objects and an isomorphism on homs is an
isomorphism** of small simplicial categories. -/
theorem isIso_of_bijective_obj (F : A ⟶ B) (hF : Function.Bijective F.obj)
    [∀ a b, IsIso (F.map a b)] : IsIso F := by
  let R := liftOfIsIsoMap F (𝟙 B) (Function.surjInv hF.2) (Function.surjInv_eq hF.2)
  have hR : R ≫ F = 𝟙 B := liftOfIsIsoMap_comp _ _ _ _
  refine ⟨R, eq_of_comp_eq_comp_of_injective_obj F hF.1 ?_, hR⟩
  rw [Category.assoc, hR, Category.comp_id, Category.id_comp]

/-- If `F ≫ E = E' ≫ G` with `E` and `E'` isomorphisms and `G` an isomorphism on homs, then `F`
is an isomorphism on homs. -/
theorem isIso_map_of_comp_eq {A' B' : SmallSimplicialCategory.{u}} {F : A ⟶ B} {E : B ⟶ B'}
    {E' : A ⟶ A'} {G : A' ⟶ B'} (h : F ≫ E = E' ≫ G) [IsIso E] [IsIso E']
    [∀ a b, IsIso (G.map a b)] (a b : A) : IsIso (F.map a b) := by
  have : IsIso (E.map (F.obj a) (F.obj b)) := EndpointChain.homMap_isIso (asIso E) _ _
  have : IsIso (E'.map a b) := EndpointChain.homMap_isIso (asIso E') _ _
  have e := homMap_eq_map_of_eq h.symm (a := a) (b := b)
    (congrArg (fun H : A ⟶ B' ↦ H.obj a) h.symm) (congrArg (fun H : A ⟶ B' ↦ H.obj b) h.symm)
  have : IsIso ((E' ≫ G).map a b) := by
    change IsIso (E'.map a b ≫ G.map _ _)
    infer_instance
  have : IsIso (homMap (E' ≫ G) (congrArg (fun H : A ⟶ B' ↦ H.obj a) h.symm)
      (congrArg (fun H : A ⟶ B' ↦ H.obj b) h.symm)) := by
    unfold homMap
    infer_instance
  rw [e] at this
  change IsIso (F.map a b ≫ E.map _ _) at this
  exact IsIso.of_isIso_comp_right _ (E.map (F.obj a) (F.obj b))

end EnrichedFunctors

/-- A map of simplicial sets into one that is empty in each degree is an isomorphism. -/
private theorem isIso_of_isEmpty_obj {X Y : SSet.{u}} (f : X ⟶ Y) (h : ∀ d, IsEmpty (Y.obj d)) :
    IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  exact ⟨fun x ↦ (h d).elim (f.app d x), fun y ↦ (h d).elim y⟩

/-! ### Coherent homs -/

section Realized

variable {X Y : SSet.{u}}

/-- The map of coherent homs induced by an isomorphism is an isomorphism. -/
instance isIso_realizedHomMap_of_isIso (f : X ⟶ Y) [IsIso f] {x y : X _⦋0⦌} {s t : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t) : IsIso (ρ f hx hy) := by
  have : IsIso ((coherentRealization.map f).map (𝓥 x) (𝓥 y)) :=
    EndpointChain.homMap_isIso (coherentRealization.mapIso (asIso f)) _ _
  unfold realizedHomMap homMap
  infer_instance

end Realized

/-! ### The comparison `𝓗_K ⟶ C[K]` -/

section Comparison

open NecklaceShape

variable (K : SSet.{u})

/-- **The canonical cocone** on the coherent homs of the necklaces `T ⟶ (K, a, b)`: its point is
the coherent hom `C[K](a, b)`, and its leg at a necklace `x : T ⟶ (K, a, b)` is the map
`C[T](α, ω) ⟶ C[K](a, b)` induced by `x`. -/
@[expose] def necklaceHomCocone (a b : K _⦋0⦌) : Cocone (necklaceHomDiagram K a b) where
  pt := 𝓒 a b
  ι :=
    { app x := ρ x.arrow.hom x.arrow.map_src x.arrow.map_tgt
      naturality x y f := by
        have := realizedHomMap_comp coherentRealization coherentRealizationVerticesIso
          (congrArg DoublyPointedSSet.Hom.hom (ShapedOver.w f)) f.hom.left.map_src
          f.hom.left.map_tgt y.arrow.map_src y.arrow.map_tgt x.arrow.map_src x.arrow.map_tgt
        exact this.trans (Category.comp_id _).symm }

/-- **The comparison of homs** `E_K(a, b) ⟶ C[K](a, b)` (Dugger–Spivak (4.1)): the map out of the
colimit induced by the canonical cocone. -/
@[expose] def necklaceHomToRealized (a b : K _⦋0⦌) : necklaceHom K a b ⟶ 𝓒 a b :=
  colimit.desc _ (necklaceHomCocone K a b)

variable {K}

@[reassoc (attr := simp)]
theorem ι_necklaceHomToRealized {a b : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    colimit.ι (necklaceHomDiagram K a b) x ≫ necklaceHomToRealized K a b =
      ρ x.arrow.hom x.arrow.map_src x.arrow.map_tgt :=
  colimit.ι_desc _ _

theorem necklaceHomToRealized_app_ι_app {a b : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    {n : SimplexCategoryᵒᵖ} (p : ((necklaceHomDiagram K a b).obj x).obj n) :
    (necklaceHomToRealized K a b).app n ((colimit.ι (necklaceHomDiagram K a b) x).app n p) =
      (ρ x.arrow.hom x.arrow.map_src x.arrow.map_tgt).app n p :=
  congr($(ι_necklaceHomToRealized x).app n p)

/-- The comparison preserves identities. -/
theorem necklaceHomId_necklaceHomToRealized (a : K _⦋0⦌) :
    necklaceHomId K a ≫ necklaceHomToRealized K a a = eId SSet.{u} (𝓥 a) := by
  ext n ⟨⟩
  exact (necklaceHomToRealized_app_ι_app _ _).trans (realizedHomMap_app_nilHomId_app _ _ _)

/-- The comparison is compatible with composition. -/
theorem necklaceHomComp_necklaceHomToRealized (a b c : K _⦋0⦌) :
    necklaceHomComp K a b c ≫ necklaceHomToRealized K a c =
      (necklaceHomToRealized K a b ⊗ₘ necklaceHomToRealized K b c) ≫
        eComp SSet.{u} (𝓥 a) (𝓥 b) (𝓥 c) := by
  refine necklaceHom_tensor_hom_ext fun x y ↦ ?_
  ext n ⟨p, q⟩
  change (necklaceHomToRealized K a c).app n ((necklaceHomComp K a b c).app n
      ((colimit.ι (necklaceHomDiagram K a b) x).app n p,
        (colimit.ι (necklaceHomDiagram K b c) y).app n q)) =
    (eComp SSet.{u} (𝓥 a) (𝓥 b) (𝓥 c)).app n
      ((necklaceHomToRealized K a b).app n ((colimit.ι (necklaceHomDiagram K a b) x).app n p),
        (necklaceHomToRealized K b c).app n ((colimit.ι (necklaceHomDiagram K b c) y).app n q))
  rw [necklaceHomComp_app_ι_app, necklaceHomToRealized_app_ι_app,
    necklaceHomToRealized_app_ι_app, necklaceHomToRealized_app_ι_app]
  have hm := (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (necklaceShape x.shape).tgt)
    (wedgeInl_wedgeDesc_hom x.arrow y.arrow)).trans x.arrow.map_tgt
  refine (realizedHomMap_app_wedgeHomComp_app x.shape y.shape (wedgeDesc x.arrow y.arrow).hom
    (wedgeDesc x.arrow y.arrow).map_src hm (wedgeDesc x.arrow y.arrow).map_tgt p q).trans ?_
  rw [realizedHomMap_congr (wedgeInl_wedgeDesc_hom x.arrow y.arrow),
    realizedHomMap_congr (wedgeInr_wedgeDesc_hom x.arrow y.arrow)]

variable (K)

/-- **The comparison functor** `φ_K : 𝓗_K ⟶ C[K]` (Dugger–Spivak (4.1)). It sends a vertex to
its object of the coherent realization and is `necklaceHomToRealized` on homs. -/
@[expose] def necklaceHomToCoherent : necklaceHomCategory K ⟶ coherentRealization.obj K where
  obj a := 𝓥 a
  map a b := necklaceHomToRealized K a b
  map_id a := necklaceHomId_necklaceHomToRealized a
  map_comp a b c := necklaceHomComp_necklaceHomToRealized a b c

theorem necklaceHomToCoherent_obj (a : necklaceHomCategory K) :
    (necklaceHomToCoherent K).obj a = 𝓥 a :=
  rfl

theorem necklaceHomToCoherent_map (a b : necklaceHomCategory K) :
    (necklaceHomToCoherent K).map a b = necklaceHomToRealized K a b :=
  rfl

/-- The comparison functor is bijective on objects. -/
theorem bijective_necklaceHomToCoherent_obj : Function.Bijective (necklaceHomToCoherent K).obj :=
  (isIso_iff_bijective (coherentRealizationVerticesIso.inv.app K)).1 inferInstance

variable {K} {K' : SSet.{u}}

/-- **Naturality of the comparison on homs.** -/
theorem necklaceHomMap_necklaceHomToRealized (f : K ⟶ K') (a b : K _⦋0⦌) :
    necklaceHomMap f a b ≫ necklaceHomToRealized K' _ _ =
      necklaceHomToRealized K a b ≫ ρ f rfl rfl := by
  refine colimit.hom_ext fun x ↦ ?_
  have h : ρ x.arrow.hom x.arrow.map_src x.arrow.map_tgt ≫ ρ f rfl rfl =
      ρ (x.arrow.hom ≫ f) (congrArg (f.app (op ⦋0⦌)) x.arrow.map_src)
        (congrArg (f.app (op ⦋0⦌)) x.arrow.map_tgt) :=
    realizedHomMap_comp coherentRealization coherentRealizationVerticesIso rfl _ _ _ _ _ _
  exact (ι_necklaceHomMap_assoc f x _).trans ((ι_necklaceHomToRealized _).trans
    (h.symm.trans (ι_necklaceHomToRealized_assoc x _).symm))

/-- **The natural comparison** `φ : 𝓗 ⟶ C` of functors `sSet ⥤ sCat` (Dugger–Spivak (4.1)). -/
@[expose] def necklaceHomCategoryToCoherent :
    necklaceHomCategoryFunctor.{u} ⟶ coherentRealization where
  app K := necklaceHomToCoherent K
  naturality K K' f := EnrichedFunctor.ext _ (fun a ↦ (vertex_map _ _ f a).symm) fun a b ↦ by
    change (necklaceHomMap f a b ≫ necklaceHomToRealized K' _ _) ≫ _ =
      necklaceHomToRealized K a b ≫ (coherentRealization.map f).map (𝓥 a) (𝓥 b)
    refine (congrArg (· ≫ eqToHom _) (necklaceHomMap_necklaceHomToRealized f a b)).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (necklaceHomToRealized K a b ≫ ·) (comp_eqToHom_comp_eqToHom _ _ _))

theorem necklaceHomCategoryToCoherent_app :
    necklaceHomCategoryToCoherent.app K = necklaceHomToCoherent K :=
  rfl

end Comparison

/-! ### Terminal necklaces -/

section Terminal

/-- **Terminal shaped objects.** A shaped object over `B` whose map is a monomorphism, and whose
range contains the range of every shaped object over `B`, is terminal: every shaped object
factors uniquely through it. -/
def isTerminalMkOfMono {Shape : Type u} {real : Shape → DoublyPointedSSet.{u}}
    {B : DoublyPointedSSet.{u}} {s : Shape} (e : real s ⟶ B) [Mono e.hom]
    (h : ∀ x : ShapedOver real B, Subcomplex.range x.arrow.hom ≤ Subcomplex.range e.hom) :
    IsTerminal (ShapedOver.mk (real := real) s e) := by
  have hinj : Function.Injective (e.hom.app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app e.hom).1 inferInstance _)
  have hι : inv (Subcomplex.toRange e.hom) ≫ e.hom = (Subcomplex.range e.hom).ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι e.hom).symm
  let l (x : ShapedOver real B) : (real x.shape).toSSet ⟶ (real s).toSSet :=
    Subcomplex.lift x.arrow.hom (h x) ≫ inv (Subcomplex.toRange e.hom)
  have hl (x : ShapedOver real B) : l x ≫ e.hom = x.arrow.hom := by
    simp only [l, Category.assoc, hι, Subcomplex.lift_ι]
  have hl₀ (x : ShapedOver real B) (v : (real x.shape).toSSet _⦋0⦌) :
      e.hom.app (op ⦋0⦌) ((l x).app (op ⦋0⦌) v) = x.arrow.hom.app (op ⦋0⦌) v :=
    congr($(hl x).app (op ⦋0⦌) v)
  refine IsTerminal.ofUniqueHom (fun x ↦ ShapedOver.homMk
      ⟨l x, hinj ((hl₀ x _).trans (x.arrow.map_src.trans e.map_src.symm)),
        hinj ((hl₀ x _).trans (x.arrow.map_tgt.trans e.map_tgt.symm))⟩
      (DoublyPointedSSet.hom_ext (hl x))) fun x m ↦ ?_
  refine ShapedOver.hom_ext (DoublyPointedSSet.hom_ext ?_)
  exact (cancel_mono e.hom).1
    ((congrArg DoublyPointedSSet.Hom.hom (ShapedOver.w m)).trans (hl x).symm)

variable {K : SSet.{u}} {a b : K _⦋0⦌}

/-- If the category of necklaces from `a` to `b` in `K` has a terminal object whose leg is an
isomorphism, then the comparison of homs `E_K(a, b) ⟶ C[K](a, b)` is an isomorphism. -/
theorem isIso_necklaceHomToRealized_of_isTerminal {x : ShapedOver necklaceShape ⟨K, a, b⟩}
    (hx : IsTerminal x) [IsIso (ρ x.arrow.hom x.arrow.map_src x.arrow.map_tgt)] :
    IsIso (necklaceHomToRealized K a b) := by
  have := isIso_ι_of_isTerminal hx (necklaceHomDiagram K a b)
  have : IsIso (colimit.ι (necklaceHomDiagram K a b) x ≫ necklaceHomToRealized K a b) := by
    rwa [ι_necklaceHomToRealized]
  exact IsIso.of_isIso_comp_left (colimit.ι (necklaceHomDiagram K a b) x) _

/-- The identity of a necklace `T` is terminal among the necklaces in `T` from its first to its
last vertex (Dugger–Spivak, proof of Proposition 4.3). -/
def isTerminalNecklaceId (T : NecklaceShape.{u}) :
    IsTerminal (ShapedOver.mk (real := necklaceShape) (B := necklaceShape T) T (𝟙 _)) :=
  ShapedOver.isTerminalMk _

end Terminal

/-! ### Necklaces in standard simplices -/

section StdSimplex

open NecklaceShape

/-- Each edge `[k, k + 1]` of `Δ[N]`, `N = n₀ + ⋯ + nₖ`, lies in the necklace. -/
private theorem segmentFace_one_le_necklaceSubcomplex (L : List ℕ) (k : ℕ) (hk : k + 1 ≤ L.sum) :
    segmentFace.{u} k 1 L.sum ≤ necklaceSubcomplex L := by
  induction L generalizing k with
  | nil => simp at hk
  | cons n L ih =>
    rw [List.sum_cons] at hk
    change segmentFace k 1 (n + L.sum) ≤ segmentFace 0 n (n + L.sum) ⊔ _
    by_cases h : k + 1 ≤ n
    · refine le_sup_of_le_left ?_
      rw [segmentFace, segmentFace, stdSimplex.face_le_face_iff]
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · refine le_sup_of_le_right ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
      rw [← segmentFace_image n j 1 L.sum (n + L.sum) (by omega) le_rfl]
      exact Subcomplex.image_monotone _ (ih j (by omega))

/-- Every vertex of `Δ[N]` lies in the necklace. -/
private theorem vertex_mem_necklaceSubcomplex (L : List ℕ) (t : Fin (L.sum + 1)) :
    stdSimplex.obj₀Equiv.symm t ∈ (necklaceSubcomplex.{u} L).obj (op ⦋0⦌) := by
  by_cases h : (t : ℕ) + 1 ≤ L.sum
  · exact segmentFace_one_le_necklaceSubcomplex L t h _
      ((obj₀Equiv_symm_mem_segmentFace_iff _ _ _ _).2 ⟨le_rfl, by omega⟩)
  · obtain rfl : t = Fin.last _ := Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega)
    exact obj₀Equiv_symm_last_mem_necklaceSubcomplex L

/-- The edge from `t` to `t + 1` lies in the necklace. -/
private theorem edge_mem_necklaceSubcomplex (L : List ℕ) (t : Fin L.sum) :
    stdSimplex.edge L.sum t.castSucc t.succ (Fin.castSucc_le_succ t) ∈
      (necklaceSubcomplex.{u} L).obj (op ⦋1⦌) := by
  refine segmentFace_one_le_necklaceSubcomplex L t (by omega) _ ?_
  rw [mem_segmentFace_iff]
  intro i
  fin_cases i <;> simp [stdSimplex.edge]

variable {T : NecklaceShape.{u}} {n : ℕ}

/-- The vertex `t` of a necklace `T`, for a vertex `t` of `Δ[T.dim]`. -/
private abbrev necklaceVertexAt (T : NecklaceShape.{u}) (t : Fin (T.dim + 1)) :
    (necklaceShape T).toSSet _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm t, vertex_mem_necklaceSubcomplex T.beads t⟩

/-- The `k`-th vertex of the image of a simplex `y` of a necklace in `Δ[n]` is the image of the
`k`-th vertex of `y`. -/
private theorem necklace_app_apply (g : (necklaceShape T).toSSet ⟶ Δ[n]) {d : ℕ}
    (y : (necklaceShape T).toSSet _⦋d⦌) (k : Fin (d + 1)) :
    g.app _ y k = stdSimplex.obj₀Equiv (g.app _ (necklaceVertexAt T (y.1 k))) := by
  have hy : (necklaceShape T).toSSet.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op y =
      necklaceVertexAt T (y.1 k) := by
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← hy, NatTrans.naturality_apply]
  rfl

/-- A map from a necklace to `Δ[n]` is monotone on vertices. -/
private theorem monotone_necklace_app (g : (necklaceShape T).toSSet ⟶ Δ[n]) :
    Monotone fun t ↦ stdSimplex.obj₀Equiv (g.app _ (necklaceVertexAt T t)) := by
  rw [Fin.monotone_iff_le_succ]
  intro t
  let e : (necklaceShape T).toSSet _⦋1⦌ :=
    ⟨stdSimplex.edge _ t.castSucc t.succ (Fin.castSucc_le_succ t),
      edge_mem_necklaceSubcomplex T.beads t⟩
  have := stdSimplex.monotone_apply (g.app _ e) (Fin.zero_le (1 : Fin 2))
  dsimp only at this
  rwa [necklace_app_apply, necklace_app_apply] at this

/-- **The vertices of a necklace in `Δ[n]` lie between its endpoints**: every vertex of a simplex
of `T` maps into the interval between the images of the first and last vertices. -/
private theorem necklace_app_apply_mem_Icc (g : (necklaceShape T).toSSet ⟶ Δ[n]) {d : ℕ}
    (y : (necklaceShape T).toSSet _⦋d⦌) (k : Fin (d + 1)) :
    stdSimplex.obj₀Equiv (g.app _ (necklaceShape T).src) ≤ g.app _ y k ∧
      g.app _ y k ≤ stdSimplex.obj₀Equiv (g.app _ (necklaceShape T).tgt) := by
  rw [necklace_app_apply]
  exact ⟨monotone_necklace_app g (Fin.zero_le _), monotone_necklace_app g (Fin.le_last _)⟩

/-- The necklace with a single bead `Δ[m]`, or the point `Δ[0]` if `m = 0`. -/
@[expose] def simplexShape (m : ℕ) : NecklaceShape.{u} :=
  match m with
  | 0 => nil
  | m + 1 => bead (m + 1) m.succ_pos

theorem dim_simplexShape (m : ℕ) : (simplexShape.{u} m).dim = m := by
  cases m <;> rfl

/-- The necklace of `simplexShape m` is all of its simplex. -/
theorem necklaceSubcomplex_simplexShape (m : ℕ) :
    necklaceSubcomplex.{u} (simplexShape.{u} m).beads = ⊤ := by
  cases m with
  | zero => rfl
  | succ m => exact necklaceSubcomplex_singleton _

instance isIso_ι_simplexShape (m : ℕ) :
    IsIso (necklaceSubcomplex.{u} (simplexShape.{u} m).beads).ι := by
  have (A : (Δ[(simplexShape.{u} m).dim] : SSet.{u}).Subcomplex) (h : A = ⊤) : IsIso A.ι := by
    subst h
    exact inferInstanceAs (IsIso (Subcomplex.topIso _).hom)
  exact this _ (necklaceSubcomplex_simplexShape m)

theorem stdSimplex_map_subinterval_app_vertex (k m n : ℕ) (h : k + m ≤ n)
    (a : Fin (m + 1)) :
    (stdSimplex.{u}.map (subinterval k m h)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) =
      stdSimplex.obj₀Equiv.symm ⟨k + a, by omega⟩ := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (stdSimplex_map_subinterval_app_apply k m n h _ 0)

theorem add_dim_simplexShape_le {i j : Fin (n + 1)} (h : i ≤ j) :
    (i : ℕ) + (simplexShape.{u} ((j : ℕ) - i)).dim ≤ n := by
  rw [dim_simplexShape]
  have := j.isLt
  rw [Fin.le_def] at h
  omega

/-- The inclusion of the interval face `[i, j]` of `Δ[n]`, as a map out of the necklace
`simplexShape (j - i)`. -/
@[expose] def intervalNecklaceHom (i j : Fin (n + 1)) (h : i ≤ j) :
    (necklaceShape (simplexShape.{u} ((j : ℕ) - i))).toSSet ⟶ Δ[n] :=
  (necklaceSubcomplex _).ι ≫ stdSimplex.map (subinterval i _ (add_dim_simplexShape_le h))

instance (i j : Fin (n + 1)) (h : i ≤ j) : Mono (intervalNecklaceHom.{u} i j h) := by
  have := mono_stdSimplex_map_subinterval.{u} i _ n (add_dim_simplexShape_le.{u} h)
  exact @mono_comp _ _ _ _ _ (necklaceSubcomplex _).ι (Subcomplex.instMonoι _) _ this

/-- **The interval face** `[i, j] → Δ[n]`, for `i ≤ j`, as a necklace in `Δ[n]` from `i` to
`j`. -/
@[expose] def intervalNecklace (i j : Fin (n + 1)) (h : i ≤ j) :
    ShapedOver necklaceShape ⟨Δ[n], stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j⟩ :=
  ShapedOver.mk (simplexShape.{u} ((j : ℕ) - i)) (DoublyPointedSSet.homMk
    (intervalNecklaceHom i j h)
    ((stdSimplex_map_subinterval_app_vertex _ _ _ _ 0).trans
      (congrArg stdSimplex.obj₀Equiv.symm (Fin.ext (by simp))))
    ((stdSimplex_map_subinterval_app_vertex _ _ _ _ _).trans
      (congrArg stdSimplex.obj₀Equiv.symm (Fin.ext (by
        have := j.isLt
        rw [Fin.le_def] at h
        simp [dim_simplexShape]
        omega)))))

/-- **The interval face is terminal** among the necklaces in `Δ[n]` from `i` to `j` (a design
note by ochachacha on hub issue #1903): every vertex of a necklace from `i` to `j` lies in
`[i, j]`, so the necklace factors uniquely through the face. -/
def isTerminalIntervalNecklace (i j : Fin (n + 1)) (h : i ≤ j) :
    IsTerminal (intervalNecklace.{u} i j h) := by
  refine isTerminalMkOfMono (real := necklaceShape) _ fun x ↦ ?_
  rintro ⟨d⟩ _ ⟨y, rfl⟩
  induction d using SimplexCategory.rec with | _ d
  have hb := necklace_app_apply_mem_Icc x.arrow.hom y
  rw [x.arrow.map_src, x.arrow.map_tgt, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
  have hw : x.arrow.hom.app _ y ∈
      (Subcomplex.range (stdSimplex.map (subinterval i _ (add_dim_simplexShape_le.{u} h)))).obj
        (op ⦋d⦌) := by
    rw [range_subinterval, mem_segmentFace_iff]
    intro k
    have := hb k
    rw [Fin.le_def, Fin.le_def] at this
    rw [dim_simplexShape]
    omega
  obtain ⟨w, hw⟩ := hw
  exact ⟨⟨w, by rw [necklaceSubcomplex_simplexShape]; trivial⟩, hw⟩

private theorem strictMono_subinterval (k m n : ℕ) (h : k + m ≤ n) :
    StrictMono (show ULift.{u} (Fin (m + 1)) →o ULift.{u} (Fin (n + 1)) from
      (subinterval k m h).toOrderHom.uliftMap) := by
  intro a b hab
  change (subinterval k m h).toOrderHom a.down < (subinterval k m h).toOrderHom b.down
  have : (a.down : ℕ) < b.down := hab
  rw [Fin.lt_def, subinterval_apply, subinterval_apply]
  omega

private theorem ordConnected_subinterval (k m n : ℕ) (h : k + m ≤ n) :
    (Set.range (show ULift.{u} (Fin (m + 1)) →o ULift.{u} (Fin (n + 1)) from
      (subinterval k m h).toOrderHom.uliftMap)).OrdConnected := by
  constructor
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ z ⟨hz₁, hz₂⟩
  have h₁ : (subinterval k m h).toOrderHom a.down ≤ z.down := hz₁
  have h₂ : z.down ≤ (subinterval k m h).toOrderHom b.down := hz₂
  rw [Fin.le_def, subinterval_apply] at h₁ h₂
  have := b.down.isLt
  refine ⟨⟨⟨(z.down : ℕ) - k, by omega⟩⟩, ULift.ext (Fin.ext ?_)⟩
  change (((subinterval k m h).toOrderHom ⟨(z.down : ℕ) - k, _⟩ : Fin (n + 1)) : ℕ) = z.down
  rw [subinterval_apply]
  change k + ((z.down : ℕ) - k) = z.down
  omega

/-- The coherent realization of a segment inclusion `Δ[m] ⟶ Δ[n]` is an isomorphism on homs: so
is its ordinal thickening (`isIso_simplicialThickening_map`). -/
instance isIso_realizedHomMap_subinterval (k m n : ℕ) (h : k + m ≤ n) {x y : Δ[m] _⦋0⦌}
    {s t : Δ[n] _⦋0⦌} (hx : (stdSimplex.{u}.map (subinterval k m h)).app (op ⦋0⦌) x = s)
    (hy : (stdSimplex.{u}.map (subinterval k m h)).app (op ⦋0⦌) y = t) :
    IsIso (ρ (stdSimplex.map (subinterval k m h)) hx hy) := by
  have hsq : coherentRealization.map (stdSimplex.map (subinterval k m h)) ≫
      coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌ =
      coherentRealizationStdSimplexIso.{u}.hom.app ⦋m⦌ ≫
        cosimplicialThickening.map (subinterval k m h) :=
    coherentRealizationStdSimplexIso.hom.naturality _
  have (a b : cosimplicialThickening.{u}.obj ⦋m⦌) :
      IsIso ((cosimplicialThickening.map (subinterval k m h)).map a b) :=
    LeanFormalizations.Quasicategories.isIso_simplicialThickening_map _
      (strictMono_subinterval k m n h) (ordConnected_subinterval k m n h) a b
  have := isIso_map_of_comp_eq hsq (𝓥 x) (𝓥 y)
  unfold realizedHomMap homMap
  infer_instance

instance (i j : Fin (n + 1)) (h : i ≤ j) :
    IsIso (ρ (intervalNecklace.{u} i j h).arrow.hom (intervalNecklace i j h).arrow.map_src
      (intervalNecklace i j h).arrow.map_tgt) := by
  have e := realizedHomMap_comp coherentRealization coherentRealizationVerticesIso
    (f := (necklaceSubcomplex (simplexShape.{u} ((j : ℕ) - i)).beads).ι)
    (g := stdSimplex.map (subinterval i _ (add_dim_simplexShape_le h)))
    (h := (intervalNecklace.{u} i j h).arrow.hom) rfl rfl rfl
    (intervalNecklace i j h).arrow.map_src (intervalNecklace i j h).arrow.map_tgt
    (intervalNecklace i j h).arrow.map_src (intervalNecklace i j h).arrow.map_tgt
  have h₁ : IsIso (ρ (necklaceSubcomplex (simplexShape.{u} ((j : ℕ) - i)).beads).ι
      (x := (necklaceShape (simplexShape.{u} ((j : ℕ) - i))).src)
      (y := (necklaceShape (simplexShape.{u} ((j : ℕ) - i))).tgt) rfl rfl) :=
    isIso_realizedHomMap_of_isIso _ _ _
  have h₂ : IsIso (ρ (stdSimplex.map (subinterval i _ (add_dim_simplexShape_le.{u} h)))
      (intervalNecklace i j h).arrow.map_src (intervalNecklace i j h).arrow.map_tgt) :=
    isIso_realizedHomMap_subinterval _ _ _ _ _ _
  exact cast (congrArg IsIso e) (IsIso.comp_isIso' h₁ h₂)

/-- **There are no necklaces in `Δ[n]` from `i` to `j < i`** (a design note by ochachacha on hub
issue #1903): the vertices of a necklace map monotonically. -/
theorem isEmpty_necklace_stdSimplex {i j : Fin (n + 1)} (h : j < i) :
    IsEmpty (ShapedOver necklaceShape
      (⟨Δ[n], stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j⟩ :
        DoublyPointedSSet.{u})) := by
  refine ⟨fun x ↦ ?_⟩
  have hb := (necklace_app_apply_mem_Icc x.arrow.hom (necklaceShape x.shape).tgt 0).1
  change stdSimplex.obj₀Equiv (x.arrow.hom.app _ (necklaceShape x.shape).src) ≤
    stdSimplex.obj₀Equiv (x.arrow.hom.app _ (necklaceShape x.shape).tgt) at hb
  rw [x.arrow.map_src, x.arrow.map_tgt, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
  exact absurd hb (not_le.2 h)

/-- **The coherent hom from `i` to `j < i` in a standard simplex is empty**: so is the hom of
its ordinal thickening. -/
theorem isEmpty_realizedHom_stdSimplex {i j : Fin (n + 1)} (h : j < i) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((𝓒 (stdSimplex.obj₀Equiv.symm i : (Δ[n] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm j)).obj d) := by
  refine ⟨fun p ↦ ?_⟩
  induction d using Opposite.rec with | op d
  let E := coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌
  let x : SimplicialThickening (ULift.{u} (Fin (n + 1))) := E.obj (𝓥 (stdSimplex.obj₀Equiv.symm i))
  let y : SimplicialThickening (ULift.{u} (Fin (n + 1))) := E.obj (𝓥 (stdSimplex.obj₀Equiv.symm j))
  let q : (nerve (x ⟶ y)).obj (op d) :=
    (E.map (𝓥 (stdSimplex.obj₀Equiv.symm i)) (𝓥 (stdSimplex.obj₀Equiv.symm j))).app _ p
  have hle := SimplicialThickening.Path.le (show SimplicialThickening.Path x.as y.as from q.obj 0)
  have hi := coherentRealizationStdSimplexIso_obj_vertex.{u} i
  have hj := coherentRealizationStdSimplexIso_obj_vertex.{u} j
  have : ULift.up.{u} i ≤ ULift.up j := by
    rw [← hi, ← hj]
    exact hle
  exact absurd this (not_le.2 h)

/-- **The comparison of homs is an isomorphism for standard simplices** (Dugger–Spivak, proof of
Proposition 4.3): for `i ≤ j` the interval face is a terminal necklace, and for `i > j` both
homs are empty. -/
instance isIso_necklaceHomToRealized_stdSimplex (a b : (Δ[n] : SSet.{u}) _⦋0⦌) :
    IsIso (necklaceHomToRealized Δ[n] a b) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  rcases le_or_gt i j with h | h
  · exact isIso_necklaceHomToRealized_of_isTerminal (isTerminalIntervalNecklace.{u} i j h)
  · exact isIso_of_isEmpty_obj _ (isEmpty_realizedHom_stdSimplex h)

/-- **The comparison functor is an isomorphism for standard simplices.** -/
instance isIso_necklaceHomToCoherent_stdSimplex (m : SimplexCategory) :
    IsIso (necklaceHomToCoherent (stdSimplex.{u}.obj m)) := by
  induction m using SimplexCategory.rec with | _ m
  have (a b : necklaceHomCategory Δ[m]) : IsIso ((necklaceHomToCoherent Δ[m]).map a b) :=
    isIso_necklaceHomToRealized_stdSimplex a b
  exact isIso_of_bijective_obj _ (bijective_necklaceHomToCoherent_obj _)

end StdSimplex

/-! ### The inverse `C[K] ⟶ 𝓗_K` -/

section Inverse

open NecklaceShape

/-- The unit `Θ ⟶ Δ ⋙ C` of the left Kan extension `C = Lan_Δ Θ` of the ordinal thickening `Θ`
along the standard simplices, which defines the coherent realization. -/
abbrev coherentRealizationUnit :
    cosimplicialThickening.{u} ⟶ uliftYoneda.{u} ⋙ coherentRealization.{u} :=
  (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtensionUnit cosimplicialThickening.{u}

instance : coherentRealization.{u}.IsLeftKanExtension coherentRealizationUnit :=
  inferInstanceAs (((uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtension
    cosimplicialThickening.{u}).IsLeftKanExtension _)

instance : IsIso (Functor.whiskerLeft uliftYoneda.{u} necklaceHomCategoryToCoherent) := by
  have (m : SimplexCategory) :
      IsIso ((Functor.whiskerLeft uliftYoneda.{u} necklaceHomCategoryToCoherent).app m) :=
    isIso_necklaceHomToCoherent_stdSimplex m
  exact NatIso.isIso_of_isIso_app _

/-- **The inverse comparison** `ψ : C ⟶ 𝓗` (Dugger–Spivak, proof of Proposition 4.3). The
coherent realization is the left Kan extension of the ordinal thickening along the standard
simplices, so `ψ` is determined by its restriction to the standard simplices. There it is the
inverse of `φ_{Δ[n]}` after the identification of `C[Δ[n]]` with the thickening. Its adjunct
`K ⟶ N(𝓗_K)` (`necklaceNerveMap`) sends an `n`-simplex `σ` to the image under `σ` of this
simplicial functor `C[Δ[n]] ⟶ 𝓗_{Δ[n]}`. -/
@[expose] def coherentToNecklaceHomCategory :
    coherentRealization.{u} ⟶ necklaceHomCategoryFunctor :=
  coherentRealization.descOfIsLeftKanExtension coherentRealizationUnit necklaceHomCategoryFunctor
    (coherentRealizationUnit ≫ inv (Functor.whiskerLeft uliftYoneda necklaceHomCategoryToCoherent))

/-- `ψ` restricts on the standard simplices to the inverse of `φ`. -/
theorem coherentRealizationUnit_comp_whiskerLeft_coherentToNecklaceHomCategory :
    coherentRealizationUnit.{u} ≫ Functor.whiskerLeft uliftYoneda coherentToNecklaceHomCategory =
      coherentRealizationUnit ≫
        inv (Functor.whiskerLeft uliftYoneda necklaceHomCategoryToCoherent) :=
  coherentRealization.descOfIsLeftKanExtension_fac _ _ _

/-- **`φ ∘ ψ` is the identity of `C`.** Both sides are maps out of the left Kan extension `C`, and
they agree on the standard simplices. -/
theorem coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent :
    coherentToNecklaceHomCategory.{u} ≫ necklaceHomCategoryToCoherent = 𝟙 _ := by
  refine coherentRealization.hom_ext_of_isLeftKanExtension coherentRealizationUnit _ _ ?_
  rw [Functor.whiskerLeft_comp, ← Category.assoc,
    coherentRealizationUnit_comp_whiskerLeft_coherentToNecklaceHomCategory, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, Functor.whiskerLeft_id', Category.comp_id]

variable (K : SSet.{u})

theorem coherentToNecklaceHomCategory_app_comp :
    coherentToNecklaceHomCategory.app K ≫ necklaceHomToCoherent K = 𝟙 _ :=
  congr_app coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent K

variable {K}

/-- `ψ_K` sends the object of a vertex `a` to `a`. -/
theorem coherentToNecklaceHomCategory_app_obj (a : K _⦋0⦌) :
    (coherentToNecklaceHomCategory.app K).obj (𝓥 a) = a :=
  (bijective_necklaceHomToCoherent_obj K).1
    (congrArg (fun F : coherentRealization.obj K ⟶ coherentRealization.obj K ↦ F.obj (𝓥 a))
      (coherentToNecklaceHomCategory_app_comp K))

variable (K) in
/-- **The inverse comparison of homs** `C[K](a, b) ⟶ E_K(a, b)`: the action of `ψ_K` on homs. -/
@[expose] def realizedToNecklaceHom (a b : K _⦋0⦌) : 𝓒 a b ⟶ necklaceHom K a b :=
  homMap (coherentToNecklaceHomCategory.app K) (coherentToNecklaceHomCategory_app_obj a)
    (coherentToNecklaceHomCategory_app_obj b)

theorem realizedToNecklaceHom_comp_necklaceHomToRealized (a b : K _⦋0⦌) :
    realizedToNecklaceHom K a b ≫ necklaceHomToRealized K a b = 𝟙 _ := by
  have e := homMap_comp (F := coherentToNecklaceHomCategory.app K) (G := necklaceHomToCoherent K)
    rfl (coherentToNecklaceHomCategory_app_obj a) (coherentToNecklaceHomCategory_app_obj b)
    rfl rfl (congrArg (vertex coherentRealization coherentRealizationVerticesIso)
      (coherentToNecklaceHomCategory_app_obj a))
    (congrArg (vertex coherentRealization coherentRealizationVerticesIso)
      (coherentToNecklaceHomCategory_app_obj b))
  exact (congrArg (realizedToNecklaceHom K a b ≫ ·) (Category.comp_id _).symm).trans
    (e.trans (homMap_eq_map_of_eq (coherentToNecklaceHomCategory_app_comp K) _ _))

/-- **Naturality of the inverse comparison of homs.** -/
theorem realizedHomMap_realizedToNecklaceHom {K' : SSet.{u}} (f : K ⟶ K') (a b : K _⦋0⦌) :
    ρ f rfl rfl ≫ realizedToNecklaceHom K' (f.app _ a) (f.app _ b) =
      realizedToNecklaceHom K a b ≫ necklaceHomMap f a b := by
  have e₁ := homMap_comp (F := coherentRealization.map f)
    (G := coherentToNecklaceHomCategory.app K')
    (H := coherentRealization.map f ≫ coherentToNecklaceHomCategory.app K') rfl
    ((vertex_map _ _ f a).trans rfl) ((vertex_map _ _ f b).trans rfl)
    (coherentToNecklaceHomCategory_app_obj (f.app _ a))
    (coherentToNecklaceHomCategory_app_obj (f.app _ b))
    ((congrArg (coherentToNecklaceHomCategory.app K').obj (vertex_map _ _ f a)).trans
      (coherentToNecklaceHomCategory_app_obj (f.app _ a)))
    ((congrArg (coherentToNecklaceHomCategory.app K').obj (vertex_map _ _ f b)).trans
      (coherentToNecklaceHomCategory_app_obj (f.app _ b)))
  have e₂ := homMap_comp (F := coherentToNecklaceHomCategory.app K)
    (G := necklaceHomCategoryMap f)
    (H := coherentToNecklaceHomCategory.app K ≫ necklaceHomCategoryMap f) rfl
    (coherentToNecklaceHomCategory_app_obj a) (coherentToNecklaceHomCategory_app_obj b) rfl rfl
    (congrArg (f.app (op ⦋0⦌)) (coherentToNecklaceHomCategory_app_obj a))
    (congrArg (f.app (op ⦋0⦌)) (coherentToNecklaceHomCategory_app_obj b))
  refine e₁.trans ((homMap_congr (coherentToNecklaceHomCategory.naturality f) _ _ _ _).trans
    (e₂.symm.trans ?_))
  exact congrArg (realizedToNecklaceHom K a b ≫ ·) (Category.comp_id _)

/-- Two necklaces over `K` with the same shape and equal maps have the same generators. -/
private theorem ι_mk_eq {K : SSet.{u}} {a b : K _⦋0⦌} {T : NecklaceShape.{u}}
    {f g : necklaceShape T ⟶ ⟨K, a, b⟩} (h : f = g) :
    colimit.ι (necklaceHomDiagram K a b) (ShapedOver.mk T f) =
      colimit.ι (necklaceHomDiagram K a b) (ShapedOver.mk T g) := by
  subst h
  rfl

/-- On the coherent hom of a necklace from its first to its last vertex, `ψ` is the generator
of the identity necklace: the identity is a terminal necklace (Dugger–Spivak, proof of
Proposition 4.3). -/
theorem realizedToNecklaceHom_necklaceShape (T : NecklaceShape.{u}) :
    realizedToNecklaceHom (necklaceShape T).toSSet (necklaceShape T).src (necklaceShape T).tgt =
      colimit.ι (necklaceHomDiagram (necklaceShape T).toSSet (necklaceShape T).src
        (necklaceShape T).tgt) (ShapedOver.mk T (𝟙 (necklaceShape T))) := by
  have := isIso_ι_of_isTerminal (isTerminalNecklaceId T) (necklaceHomDiagram
    (necklaceShape T).toSSet (necklaceShape T).src (necklaceShape T).tgt)
  have h₁ : colimit.ι (necklaceHomDiagram (necklaceShape T).toSSet (necklaceShape T).src
      (necklaceShape T).tgt) (ShapedOver.mk T (𝟙 (necklaceShape T))) ≫
      necklaceHomToRealized _ _ _ = 𝟙 _ :=
    (ι_necklaceHomToRealized _).trans
      (realizedHomMap_id coherentRealization coherentRealizationVerticesIso rfl _ _)
  have h₂ := realizedToNecklaceHom_comp_necklaceHomToRealized (necklaceShape T).src
    (necklaceShape T).tgt
  exact ((IsIso.comp_inv_eq _).1 ((congrArg (realizedToNecklaceHom _ _ _ ≫ ·)
    (IsIso.eq_inv_of_hom_inv_id h₁).symm).trans h₂)).trans (Category.id_comp _)

/-- **`ψ ∘ φ` is the identity on homs.** On the generator of a necklace `x : T ⟶ K`, naturality
reduces the claim to the identity necklace of `T`, where it is
`realizedToNecklaceHom_necklaceShape`. -/
theorem necklaceHomToRealized_comp_realizedToNecklaceHom (a b : K _⦋0⦌) :
    necklaceHomToRealized K a b ≫ realizedToNecklaceHom K a b = 𝟙 _ := by
  refine colimit.hom_ext fun x ↦ ?_
  rw [Category.comp_id, ← Category.assoc, ι_necklaceHomToRealized]
  obtain ⟨T, ⟨g, hs, ht⟩⟩ := x
  change (necklaceShape T).toSSet ⟶ K at g
  change g.app _ _ = a at hs
  change g.app _ _ = b at ht
  subst hs ht
  refine (realizedHomMap_realizedToNecklaceHom g _ _).trans ?_
  rw [realizedToNecklaceHom_necklaceShape]
  exact (ι_necklaceHomMap g _).trans
    (ι_mk_eq (Category.id_comp (DoublyPointedSSet.homMk (Y := ⟨K, _, _⟩) g rfl rfl)))

theorem necklaceHomToCoherent_comp_coherentToNecklaceHomCategory_app :
    necklaceHomToCoherent K ≫ coherentToNecklaceHomCategory.app K = 𝟙 _ :=
  EnrichedFunctor.ext _ (fun a ↦ coherentToNecklaceHomCategory_app_obj a) fun a b ↦
    (Category.assoc _ _ _).trans (necklaceHomToRealized_comp_realizedToNecklaceHom a b)

end Inverse

/-! ### The isomorphism -/

section Iso

/-- **Dugger–Spivak Proposition 4.3.** The comparison `φ : 𝓗 ⟶ C` is a natural isomorphism: for
every simplicial set `K`, the necklace simplicial category `𝓗_K` is the coherent realization
`C[K]`. -/
@[expose] def necklaceHomCategoryIso : necklaceHomCategoryFunctor.{u} ≅ coherentRealization where
  hom := necklaceHomCategoryToCoherent
  inv := coherentToNecklaceHomCategory
  hom_inv_id := NatTrans.ext (funext fun _ ↦
    necklaceHomToCoherent_comp_coherentToNecklaceHomCategory_app)
  inv_hom_id := coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent

variable (K : SSet.{u})

instance : IsIso (necklaceHomToCoherent K) :=
  inferInstanceAs (IsIso (necklaceHomCategoryIso.app K).hom)

/-- **Dugger–Spivak Corollary 4.4, hom form.** The comparison of homs
`E_K(a, b) ⟶ C[K](a, b)` is an isomorphism. -/
instance isIso_necklaceHomToRealized (a b : K _⦋0⦌) : IsIso (necklaceHomToRealized K a b) :=
  EndpointChain.homMap_isIso (necklaceHomCategoryIso.app K) a b

/-- **Coherent homs are colimits over necklaces** (Dugger–Spivak Corollary 4.4). The coherent hom
`C[K](a, b)` is the colimit of the coherent homs `C[T](α, ω)` over the necklaces
`T ⟶ (K, a, b)`, with the legs induced by the necklaces. -/
def isColimitNecklaceHomCocone (a b : K _⦋0⦌) : IsColimit (necklaceHomCocone K a b) :=
  have : IsIso ((colimit.isColimit (necklaceHomDiagram K a b)).desc (necklaceHomCocone K a b)) :=
    isIso_necklaceHomToRealized K a b
  IsColimit.ofPointIso (colimit.isColimit _)

/-- **The map `h_K : K ⟶ N(𝓗_K)`**, the adjunct of `ψ_K` under the adjunction `C ⊣ N`. -/
@[expose] def necklaceNerveMap : K ⟶ simplicialNerveFunctor.obj (necklaceHomCategory K) :=
  coherentRealizationAdjunction.homEquiv _ _ (coherentToNecklaceHomCategory.app K)

/-- Followed by the nerve of `φ_K`, the map `h_K` is the unit of `C ⊣ N`: this is the adjunct form
of `ψ_K ≫ φ_K = 𝟙`. -/
theorem necklaceNerveMap_comp_map_necklaceHomToCoherent :
    necklaceNerveMap K ≫ simplicialNerveFunctor.map (necklaceHomToCoherent K) =
      coherentRealizationAdjunction.unit.app K :=
  (coherentRealizationAdjunction.homEquiv_naturality_right (coherentToNecklaceHomCategory.app K)
    (necklaceHomToCoherent K)).symm.trans
    ((congrArg (coherentRealizationAdjunction.homEquiv _ _)
      (coherentToNecklaceHomCategory_app_comp K)).trans
      (coherentRealizationAdjunction.homEquiv_id K))

end Iso

end

end HigherToposTheory
