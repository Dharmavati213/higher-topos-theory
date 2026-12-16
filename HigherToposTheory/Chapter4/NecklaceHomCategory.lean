module

public import HigherToposTheory.Chapter4.NecklaceWedges
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
# The necklace simplicial category

This module builds the simplicial category `𝓗_K` whose homs are colimits of coherent homs of
necklaces in a simplicial set `K`. It is unit D1 of the Dugger–Spivak route to HTT Proposition
2.2.4.1 (hub issue #1915, tracker hub issue #1871) and is not a statement of HTT. Dugger and
Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814), §4, introduce this simplicial
category as `E_S` in (4.1) and (4.2). Their Proposition 4.3 identifies it with the coherent
realization `C[S]`, and Corollary 4.4 reads off the simplices of `C[S](a, b)` from it. This
module formalizes Dugger–Spivak (4.1)–(4.2), together with their assertions that `E_S` is a
simplicial category functorial in `S`. Proposition 4.3 and Corollary 4.4 are unit D2. The route,
a colimit description of the composition checked on generators with the associator and unitors
of the wedge, follows a design note by ochachacha on hub #1903.

## The homs

For vertices `a` and `b` of `K`, write `Nec(K, a, b)` for the category
`ShapedOver necklaceShape (K, a, b)` of necklaces `T ⟶ (K, a, b)`, as in
`HigherToposTheory.Chapter4.NecklaceWedges`. The functor `necklaceHomDiagram K a b` sends a
necklace to the coherent hom `C[T](α, ω)` from its first to its last vertex. A map of necklaces
over `K` acts through the functoriality of the coherent realization (`realizedHomMap`). The
necklace hom `necklaceHom K a b` is the colimit of this functor. The colimit exists: the
category of necklaces is small, with objects and morphisms in `Type u`.

Dugger and Spivak index their colimit by all necklaces, beads of dimension `0` included, as a
full subcategory of the doubly pointed simplicial sets. The shapes of
`HigherToposTheory.Chapter4.Necklaces` are the necklaces in preferred form, and every necklace
is isomorphic to one in preferred form. So the two index categories are equivalent and the
colimits agree; this remark is not formalized.

## Composition

`NecklaceShape.wedgeHomComp T T'` composes on generators. It includes `C[T](α, ω)` and
`C[T'](α, ω)` into the coherent realization of the wedge `T ∨ T'` along the two wedge
inclusions, landing in the homs from the first vertex to the joint and from the joint to the
last vertex, and composes there. Maps of necklaces act compatibly
(`wedgeHomComp_naturality`), and a map out of the wedge sends this composite to the composite
of its two restrictions (`NecklaceShape.realizedHomMap_app_wedgeHomComp_app`).

The tensor product in `SSet` preserves colimits in each variable, so Mathlib's
`IsColimit.tensor₂` presents `necklaceHom K a b ⊗ necklaceHom K b c` as the colimit of the
tensor products of the coherent homs over pairs of necklaces. Composition `necklaceHomComp` is
the induced map: on a pair of generators `T ⟶ (K, a, b)` and `T' ⟶ (K, b, c)` it is
`wedgeHomComp T T'` followed by the generator of the wedge `T ∨ T' ⟶ (K, a, c)`
(`ι_tensorHom_ι_necklaceHomComp`). The identity `necklaceHomId K a` is the identity of the
coherent realization of the empty necklace at `a`, as a generator of `necklaceHom K a a`.

## The laws

Maps out of tensor products of necklace homs are determined on generators
(`necklaceHom_tensor_hom_ext`, `necklaceHom_tensor_tensor_hom_ext`), so the laws reduce to
statements about generators.

* *Associativity* (`necklaceHom_assoc`). On three generators the two composites land in the
  coherent homs of `(T₁ ∨ T₂) ∨ T₃` and `T₁ ∨ (T₂ ∨ T₃)`. The associator `wedgeAssocIso` is a
  map of necklaces over `K` between them, so the two generators of the necklace hom agree after
  applying it. Its three restriction equations (`wedgeInl_wedgeInl_wedgeAssocIso_hom` and the
  two others) identify the three incoming coherent homs, and associativity in the coherent
  realization of `T₁ ∨ (T₂ ∨ T₃)` finishes the proof
  (`NecklaceShape.realizedHomMap_wedgeAssocIso_app_wedgeHomComp_app`).
* *Units* (`necklaceHom_id_comp`, `necklaceHom_comp_id`). The left unitor `nil ∨ T ≅ T` is the
  identity on `T` and sends the empty necklace to the first vertex. The identity of the empty
  necklace therefore maps to an identity of `C[T]`, and the unit law of `C[T]` applies. The
  right unit is symmetric.

The triangle and pentagon identities of the wedge are not needed.

## The simplicial category and its functoriality

`necklaceHomCategory K` is the small simplicial category `SmallSimplicialCategory` on the
vertices `K _⦋0⦌` with these homs, compositions and identities, built with `EnrichedCat.of`
like `simplicialCategoryOfFixedObjects`. Like `coherentRealization.obj K`, it is an object of
`SmallSimplicialCategory`, whose morphisms under the Book's `Category` instance are simplicial
functors, so that unit D2 can compare the two in that category.

A map `φ : K ⟶ K'` sends a necklace `T ⟶ (K, a, b)` to its composite with `φ`
(`necklacePushforward`, which is `ShapedOver.map`). This induces `necklaceHomMap φ a b`, which
preserves identities and composition; for composition, `wedgeDesc_comp_homMk` identifies the
wedge of the composites with the composite of the wedge. Together they form the simplicial
functor `necklaceHomCategoryMap φ`, and `necklaceHomCategoryFunctor : SSet ⥤
SmallSimplicialCategory` is the resulting functor `K ↦ 𝓗_K`.

## Implementation notes

* The abbreviation `coherentRealizationVerticesIso` restates the Book's
  `coherentRealizationObjectsIso` with the type that `realizedHom` expects. It is reducible, so
  it is definitionally equal to the Book's term, and this module would also compile with the
  Book's term in its place. It is used for readability and so that rewriting stays stable in
  the units built on this one: the review of Book PR #266 observed that rewriting with
  `Iso.comp_inv_eq` can fail when the iso is spelled `coherentRealizationObjectsIso`.
  Consolidating the two spellings is tracked in hub #1898.
* The private lemmas `homMap_comp_eComp` and `homMap_comp_eId` restate the private lemmas
  `homMap_eComp` and `homMap_eId` of `HigherToposTheory.Chapter2.CoherentStraighteningAdjunction`.
  Making those public would remove the duplication.
* Equations between maps of simplicial sets are checked on simplices: the tensor product of
  simplicial sets is degreewise the cartesian product.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory EnrichedCategory
open LeanFormalizations.Quasicategories.RightMappingComparison
  (realizedHom realizedHomMap homMap vertex realizedHomMap_id realizedHomMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The Book's identification `coherentRealizationObjectsIso` of the objects of the coherent
realization with the vertices, restated with the type that `realizedHom` expects. It is
reducible, so it is definitionally equal to the Book's term. It is used for readability and for
stable rewriting downstream: the review of Book PR #266 observed that `Iso.comp_inv_eq` rewrites
can fail with the original spelling. Consolidation is tracked in hub #1898. -/
abbrev coherentRealizationVerticesIso :
    coherentRealization.{u} ⋙ LeanFormalizations.Quasicategories.RightMappingComparison.objects ≅
      LeanFormalizations.Quasicategories.RightMappingComparison.vertices :=
  coherentRealizationObjectsIso

/-- The coherent hom `C[X](x, y)`: the hom from `x` to `y` in the Book's coherent realization. -/
local notation "𝓒" => realizedHom coherentRealization coherentRealizationVerticesIso
/-- The object of the coherent realization at a vertex. -/
local notation "𝓥" => vertex coherentRealization coherentRealizationVerticesIso
/-- The map of coherent homs induced by a map of simplicial sets. -/
local notation "ρ" => realizedHomMap coherentRealization coherentRealizationVerticesIso

/-! ### Coherent homs and enriched composition -/

section Realized

/-! Generic; upstream candidate (hub #1898). The lemmas of this section hold for any simplicial
sets and do not involve necklaces. -/

/-- An enriched functor commutes with composition after transport to prescribed objects. -/
private theorem homMap_comp_eComp {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} A B) {a b c : A} {a' b' c' : B} (ha : F.obj a = a')
    (hb : F.obj b = b') (hc : F.obj c = c') :
    eComp SSet.{u} a b c ≫ homMap F ha hc =
      (homMap F ha hb ⊗ₘ homMap F hb hc) ≫ eComp SSet.{u} a' b' c' := by
  subst ha hb hc
  simpa only [homMap, eqToHom_refl, Category.comp_id] using F.map_comp a b c

/-- An enriched functor preserves identities after transport to a prescribed object. -/
private theorem homMap_comp_eId {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} A B) {a : A} {a' : B} (ha : F.obj a = a') :
    eId SSet.{u} a ≫ homMap F ha ha = eId SSet.{u} a' := by
  subst ha
  simpa only [homMap, eqToHom_refl, Category.comp_id] using F.map_id a

variable {X Y Z : SSet.{u}}

/-- A map of simplicial sets is compatible with composition in the coherent realizations, with
prescribed images of the three vertices. -/
theorem realizedHomMap_eComp (f : X ⟶ Y) {x y z : X _⦋0⦌} {s t w : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t) (hz : f.app (op ⦋0⦌) z = w) :
    eComp SSet.{u} (𝓥 x) (𝓥 y) (𝓥 z) ≫ ρ f hx hz =
      (ρ f hx hy ⊗ₘ ρ f hy hz) ≫ eComp SSet.{u} (𝓥 s) (𝓥 t) (𝓥 w) :=
  homMap_comp_eComp _ _ _ _

/-- A map of simplicial sets preserves the identities of the coherent realizations. -/
theorem realizedHomMap_eId (f : X ⟶ Y) {x : X _⦋0⦌} {s : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) : eId SSet.{u} (𝓥 x) ≫ ρ f hx hx = eId SSet.{u} (𝓥 s) :=
  homMap_comp_eId _ _

/-- `realizedHomMap_eComp` on simplices. -/
theorem realizedHomMap_app_eComp_app (f : X ⟶ Y) {x y z : X _⦋0⦌} {s t w : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t) (hz : f.app (op ⦋0⦌) z = w)
    {n : SimplexCategoryᵒᵖ} (p : (𝓒 x y).obj n) (q : (𝓒 y z).obj n) :
    (ρ f hx hz).app n ((eComp SSet.{u} (𝓥 x) (𝓥 y) (𝓥 z)).app n (p, q)) =
      (eComp SSet.{u} (𝓥 s) (𝓥 t) (𝓥 w)).app n ((ρ f hx hy).app n p, (ρ f hy hz).app n q) :=
  congr($(realizedHomMap_eComp f hx hy hz).app n (p, q))

/-- `realizedHomMap_eId` on simplices. -/
theorem realizedHomMap_app_eId_app (f : X ⟶ Y) {x : X _⦋0⦌} {s : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) {n : SimplexCategoryᵒᵖ} :
    (ρ f hx hx).app n ((eId SSet.{u} (𝓥 x)).app n PUnit.unit) =
      (eId SSet.{u} (𝓥 s)).app n PUnit.unit :=
  congr($(realizedHomMap_eId f hx).app n PUnit.unit)

/-- The maps of coherent homs compose. -/
theorem realizedHomMap_app_realizedHomMap_app {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {x y : X _⦋0⦌} {s t : Y _⦋0⦌} {a b : Z _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t)
    (hs : g.app (op ⦋0⦌) s = a) (ht : g.app (op ⦋0⦌) t = b)
    (ha : h.app (op ⦋0⦌) x = a) (hb : h.app (op ⦋0⦌) y = b) {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 x y).obj n) :
    (ρ g hs ht).app n ((ρ f hx hy).app n p) = (ρ h ha hb).app n p :=
  congr($(realizedHomMap_comp coherentRealization coherentRealizationVerticesIso e hx hy hs ht ha
    hb).app n p)

/-- The map of coherent homs depends only on the map of simplicial sets. -/
theorem realizedHomMap_congr {f g : X ⟶ Y} (e : f = g) {x y : X _⦋0⦌} {s t : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t) :
    ρ f hx hy = ρ g (e ▸ hx) (e ▸ hy) := by
  subst e
  rfl

end Realized

section Enriched

/-! Generic; upstream candidate (hub #1898). The laws of any simplicially enriched category, on
simplices. -/

variable {C : Type u} [EnrichedCategory SSet.{u} C] {n : SimplexCategoryᵒᵖ}

/-- Associativity of a simplicially enriched category on simplices. -/
theorem eComp_app_eComp_app {w x y z : C} (p : (w ⟶[SSet.{u}] x).obj n)
    (q : (x ⟶[SSet.{u}] y).obj n) (r : (y ⟶[SSet.{u}] z).obj n) :
    (eComp SSet.{u} w y z).app n ((eComp SSet.{u} w x y).app n (p, q), r) =
      (eComp SSet.{u} w x z).app n (p, (eComp SSet.{u} x y z).app n (q, r)) :=
  congr($(e_assoc SSet.{u} w x y z).app n (p, q, r))

/-- The left unit law of a simplicially enriched category on simplices. -/
theorem eComp_app_eId_app {x y : C} (p : (x ⟶[SSet.{u}] y).obj n) :
    (eComp SSet.{u} x x y).app n ((eId SSet.{u} x).app n PUnit.unit, p) = p :=
  congr($(e_id_comp SSet.{u} x y).app n p)

/-- The right unit law of a simplicially enriched category on simplices. -/
theorem eComp_app_app_eId {x y : C} (p : (x ⟶[SSet.{u}] y).obj n) :
    (eComp SSet.{u} x y y).app n (p, (eId SSet.{u} y).app n PUnit.unit) = p :=
  congr($(e_comp_id SSet.{u} x y).app n p)

end Enriched

/-! ### Tensor products of colimits of simplicial sets -/

section TensorColimit

/-! Generic; upstream candidate (hub #1898). Tensor products of cocones of simplicial sets. -/

variable {J₁ J₂ J₃ : Type u} [SmallCategory J₁] [SmallCategory J₂] [SmallCategory J₃]
  {F₁ : J₁ ⥤ SSet.{u}} {F₂ : J₂ ⥤ SSet.{u}} {F₃ : J₃ ⥤ SSet.{u}}
  {c₁ : Cocone F₁} {c₂ : Cocone F₂} {c₃ : Cocone F₃}

/-- The legs of the tensor product of two cocones are the tensor products of the legs. -/
theorem tensor₂_ι_app (j : J₁ × J₂) :
    (c₁.tensor₂ c₂).ι.app j = c₁.ι.app j.1 ⊗ₘ c₂.ι.app j.2 := by
  rw [tensorHom_def]
  rfl

/-- Maps out of the tensor product of two colimits of simplicial sets are determined by their
restrictions to the tensor products of the generators. -/
theorem tensorHom_ext_of_isColimit (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) {Z : SSet.{u}}
    {φ ψ : c₁.pt ⊗ c₂.pt ⟶ Z}
    (h : ∀ j₁ j₂, (c₁.ι.app j₁ ⊗ₘ c₂.ι.app j₂) ≫ φ = (c₁.ι.app j₁ ⊗ₘ c₂.ι.app j₂) ≫ ψ) :
    φ = ψ :=
  (IsColimit.tensor₂ h₁ h₂).hom_ext fun j ↦ by
    rw [tensor₂_ι_app]
    exact h j.1 j.2

/-- Maps out of the tensor product of three colimits of simplicial sets are determined by their
restrictions to the tensor products of the generators. -/
theorem tensorHom_ext₃_of_isColimit (h₁ : IsColimit c₁) (h₂ : IsColimit c₂)
    (h₃ : IsColimit c₃) {Z : SSet.{u}} {φ ψ : c₁.pt ⊗ (c₂.pt ⊗ c₃.pt) ⟶ Z}
    (h : ∀ j₁ j₂ j₃, (c₁.ι.app j₁ ⊗ₘ (c₂.ι.app j₂ ⊗ₘ c₃.ι.app j₃)) ≫ φ =
      (c₁.ι.app j₁ ⊗ₘ (c₂.ι.app j₂ ⊗ₘ c₃.ι.app j₃)) ≫ ψ) :
    φ = ψ :=
  tensorHom_ext_of_isColimit h₁ (IsColimit.tensor₂ h₂ h₃) fun j₁ j ↦ by
    rw [tensor₂_ι_app]
    exact h j₁ j.1 j.2

end TensorColimit

/-! ### Composition on generators -/

namespace NecklaceShape

variable (T T' : NecklaceShape.{u})

/-- **Composition on generators** (Dugger–Spivak (4.2)). The coherent homs of `T` and `T'` from
the first to the last vertex include into the coherent homs of the wedge `T ∨ T'` from the first
vertex to the joint and from the joint to the last vertex, and composition in `C[T ∨ T']` lands
in the coherent hom of the wedge from the first to the last vertex. -/
@[expose] def wedgeHomComp :
    𝓒 (necklaceShape T).src (necklaceShape T).tgt ⊗
        𝓒 (necklaceShape T').src (necklaceShape T').tgt ⟶
      𝓒 (necklaceShape (T.append T')).src (necklaceShape (T.append T')).tgt :=
  (ρ (wedgeInl T T') (wedgeInl_app_src T T') rfl ⊗ₘ
      ρ (wedgeInr T T') (wedgeInl_app_tgt T T').symm (wedgeInr_app_tgt T T')) ≫
    eComp SSet.{u} (𝓥 (necklaceShape (T.append T')).src)
      (𝓥 ((wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).tgt))
      (𝓥 (necklaceShape (T.append T')).tgt)

theorem wedgeHomComp_app {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 (necklaceShape T).src (necklaceShape T).tgt).obj n)
    (q : (𝓒 (necklaceShape T').src (necklaceShape T').tgt).obj n) :
    (wedgeHomComp T T').app n (p, q) =
      (eComp SSet.{u} (𝓥 (necklaceShape (T.append T')).src)
        (𝓥 ((wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).tgt))
        (𝓥 (necklaceShape (T.append T')).tgt)).app n
        ((ρ (wedgeInl T T') (wedgeInl_app_src T T') rfl).app n p,
          (ρ (wedgeInr T T') (wedgeInl_app_tgt T T').symm (wedgeInr_app_tgt T T')).app n q) :=
  rfl

/-- **Restriction of a composite on generators.** A map out of the wedge `T ∨ T'` sends the
composite on generators to the composite of the restrictions to the two parts. -/
theorem realizedHomMap_app_wedgeHomComp_app {Y : SSet.{u}}
    (f : (necklaceShape (T.append T')).toSSet ⟶ Y) {s m t : Y _⦋0⦌}
    (hs : f.app (op ⦋0⦌) (necklaceShape (T.append T')).src = s)
    (hm : f.app (op ⦋0⦌) ((wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).tgt) = m)
    (ht : f.app (op ⦋0⦌) (necklaceShape (T.append T')).tgt = t) {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 (necklaceShape T).src (necklaceShape T).tgt).obj n)
    (q : (𝓒 (necklaceShape T').src (necklaceShape T').tgt).obj n) :
    (ρ f hs ht).app n ((wedgeHomComp T T').app n (p, q)) =
      (eComp SSet.{u} (𝓥 s) (𝓥 m) (𝓥 t)).app n
        ((ρ (wedgeInl T T' ≫ f) ((congrArg (f.app (op ⦋0⦌)) (wedgeInl_app_src T T')).trans hs)
          hm).app n p,
        (ρ (wedgeInr T T' ≫ f) ((congrArg (f.app (op ⦋0⦌)) (wedgeInl_app_tgt T T')).symm.trans hm)
          ((congrArg (f.app (op ⦋0⦌)) (wedgeInr_app_tgt T T')).trans ht)).app n q) := by
  rw [wedgeHomComp_app, realizedHomMap_app_eComp_app f hs hm ht,
    realizedHomMap_app_realizedHomMap_app rfl, realizedHomMap_app_realizedHomMap_app rfl]

variable {T T'}

/-- **Naturality of composition on generators.** Composition on generators commutes with maps of
necklaces `u : T₁ ⟶ T₂` and `v : T₁' ⟶ T₂'` and their wedge `u ∨ v`. -/
theorem wedgeHomComp_naturality {T₁ T₂ T₁' T₂' : NecklaceShape.{u}}
    (u : necklaceShape T₁ ⟶ necklaceShape T₂) (v : necklaceShape T₁' ⟶ necklaceShape T₂') :
    (ρ u.hom u.map_src u.map_tgt ⊗ₘ ρ v.hom v.map_src v.map_tgt) ≫ wedgeHomComp T₂ T₂' =
      wedgeHomComp T₁ T₁' ≫ ρ (wedgeMap u v).hom (wedgeMap u v).map_src (wedgeMap u v).map_tgt := by
  ext n ⟨p, q⟩
  change (wedgeHomComp T₂ T₂').app n ((ρ u.hom u.map_src u.map_tgt).app n p,
    (ρ v.hom v.map_src v.map_tgt).app n q) =
      (ρ (wedgeMap u v).hom (wedgeMap u v).map_src (wedgeMap u v).map_tgt).app n
        ((wedgeHomComp T₁ T₁').app n (p, q))
  have hm := (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (necklaceShape T₁).tgt)
    (wedgeInl_wedgeMap_hom u v)).trans (congrArg ((wedgeInl T₂ T₂').app (op ⦋0⦌)) u.map_tgt)
  rw [realizedHomMap_app_wedgeHomComp_app T₁ T₁' (wedgeMap u v).hom _ hm _, wedgeHomComp_app,
    realizedHomMap_app_realizedHomMap_app rfl, realizedHomMap_app_realizedHomMap_app rfl,
    realizedHomMap_congr (wedgeInl_wedgeMap_hom u v),
    realizedHomMap_congr (wedgeInr_wedgeMap_hom u v)]

variable (T₁ T₂ T₃ : NecklaceShape.{u})

/-- **Associativity on generators.** The associator `(T₁ ∨ T₂) ∨ T₃ ≅ T₁ ∨ (T₂ ∨ T₃)` identifies
the two iterated composites on generators. -/
theorem realizedHomMap_wedgeAssocIso_app_wedgeHomComp_app {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 (necklaceShape T₁).src (necklaceShape T₁).tgt).obj n)
    (q : (𝓒 (necklaceShape T₂).src (necklaceShape T₂).tgt).obj n)
    (r : (𝓒 (necklaceShape T₃).src (necklaceShape T₃).tgt).obj n) :
    (ρ (wedgeAssocIso T₁ T₂ T₃).hom.hom (wedgeAssocIso T₁ T₂ T₃).hom.map_src
        (wedgeAssocIso T₁ T₂ T₃).hom.map_tgt).app n
        ((wedgeHomComp (T₁.append T₂) T₃).app n ((wedgeHomComp T₁ T₂).app n (p, q), r)) =
      (wedgeHomComp T₁ (T₂.append T₃)).app n (p, (wedgeHomComp T₂ T₃).app n (q, r)) := by
  have h₁ := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (necklaceShape T₁).tgt)
    (wedgeInl_wedgeInl_wedgeAssocIso_hom T₁ T₂ T₃)
  have h₂ := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (necklaceShape T₂).tgt)
    (wedgeInr_wedgeInl_wedgeAssocIso_hom T₁ T₂ T₃)
  have h₂' : (wedgeAssocIso T₁ T₂ T₃).hom.hom.app (op ⦋0⦌)
      ((wedgeInl (T₁.append T₂) T₃).app (op ⦋0⦌) (necklaceShape (T₁.append T₂)).tgt) =
      (wedgeInr T₁ (T₂.append T₃)).app (op ⦋0⦌)
        ((wedgeInl T₂ T₃).app (op ⦋0⦌) (necklaceShape T₂).tgt) := by
    rw [← wedgeInr_app_tgt T₁ T₂]
    exact h₂
  rw [realizedHomMap_app_wedgeHomComp_app (T₁.append T₂) T₃ _ _ h₂' _,
    realizedHomMap_app_wedgeHomComp_app T₁ T₂ _ _ h₁ _, eComp_app_eComp_app,
    wedgeHomComp_app T₁ (T₂.append T₃),
    realizedHomMap_app_wedgeHomComp_app T₂ T₃ _ (wedgeInl_app_tgt T₁ (T₂.append T₃)).symm rfl
      (wedgeInr_app_tgt T₁ (T₂.append T₃)),
    realizedHomMap_congr (wedgeInl_wedgeInl_wedgeAssocIso_hom T₁ T₂ T₃),
    realizedHomMap_congr (wedgeInr_wedgeInl_wedgeAssocIso_hom T₁ T₂ T₃),
    realizedHomMap_congr (wedgeInr_wedgeAssocIso_hom T₁ T₂ T₃)]

/-- The identity of the coherent realization of the empty necklace `Δ[0]`, as a simplex of its
coherent hom from the first to the last vertex (which agree). -/
@[expose] def nilHomId :
    𝟙_ SSet.{u} ⟶ 𝓒 (necklaceShape nil.{u}).src (necklaceShape nil.{u}).tgt :=
  eId SSet.{u} (𝓥 (necklaceShape nil.{u}).src)

/-- A map out of the empty necklace sends its identity to an identity. -/
theorem realizedHomMap_app_nilHomId_app {Y : SSet.{u}} (f : (necklaceShape nil.{u}).toSSet ⟶ Y)
    {s : Y _⦋0⦌} (hs : f.app (op ⦋0⦌) (necklaceShape nil).src = s)
    (ht : f.app (op ⦋0⦌) (necklaceShape nil).tgt = s) {n : SimplexCategoryᵒᵖ} :
    (ρ f hs ht).app n (nilHomId.app n PUnit.unit) = (eId SSet.{u} (𝓥 s)).app n PUnit.unit :=
  realizedHomMap_app_eId_app f hs

variable (T : NecklaceShape.{u})

/-- **Left unit on generators.** Composing with the identity of the empty necklace on the left
and applying the left unitor `nil ∨ T ≅ T` is the identity. -/
theorem realizedHomMap_nilWedgeIso_app_wedgeHomComp_app {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 (necklaceShape T).src (necklaceShape T).tgt).obj n) :
    (ρ (nilWedgeIso T).hom.hom (nilWedgeIso T).hom.map_src (nilWedgeIso T).hom.map_tgt).app n
        ((wedgeHomComp nil T).app n (nilHomId.app n PUnit.unit, p)) = p := by
  have hm : (nilWedgeIso T).hom.hom.app (op ⦋0⦌)
      ((wedgeInl nil T).app (op ⦋0⦌) (necklaceShape nil).tgt) = (necklaceShape T).src := by
    rw [wedgeInl_app_tgt]
    exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) (necklaceShape T).src) (wedgeInr_nilWedgeIso_hom T)
  rw [realizedHomMap_app_wedgeHomComp_app nil T _ _ hm _,
    realizedHomMap_id coherentRealization coherentRealizationVerticesIso
      (wedgeInr_nilWedgeIso_hom T),
    realizedHomMap_app_nilHomId_app]
  exact eComp_app_eId_app p

/-- **Right unit on generators.** Composing with the identity of the empty necklace on the right
and applying the right unitor `T ∨ nil ≅ T` is the identity. -/
theorem realizedHomMap_wedgeNilIso_app_wedgeHomComp_app {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 (necklaceShape T).src (necklaceShape T).tgt).obj n) :
    (ρ (wedgeNilIso T).hom.hom (wedgeNilIso T).hom.map_src (wedgeNilIso T).hom.map_tgt).app n
        ((wedgeHomComp T nil).app n (p, nilHomId.app n PUnit.unit)) = p := by
  have hm : (wedgeNilIso T).hom.hom.app (op ⦋0⦌)
      ((wedgeInl T nil).app (op ⦋0⦌) (necklaceShape T).tgt) = (necklaceShape T).tgt :=
    congrArg (fun φ ↦ φ.app (op ⦋0⦌) (necklaceShape T).tgt) (wedgeInl_wedgeNilIso_hom T)
  rw [realizedHomMap_app_wedgeHomComp_app T nil _ _ hm _,
    realizedHomMap_id coherentRealization coherentRealizationVerticesIso
      (wedgeInl_wedgeNilIso_hom T),
    realizedHomMap_app_nilHomId_app]
  exact eComp_app_app_eId p

end NecklaceShape

/-! ### The necklace homs -/

section NecklaceHom

open NecklaceShape

variable (K : SSet.{u})

/-- **The coherent homs of necklaces in `K`.** On the category `Nec(K, a, b)` of necklaces
`T ⟶ (K, a, b)`, the functor sending a necklace to the coherent hom `C[T](α, ω)` from its first
vertex `α` to its last vertex `ω`. A map of necklaces over `K` acts by the functoriality of
`C[-]`. -/
@[expose] def necklaceHomDiagram (a b : K _⦋0⦌) : ShapedOver necklaceShape ⟨K, a, b⟩ ⥤ SSet.{u}
    where
  obj x := 𝓒 (necklaceShape x.shape).src (necklaceShape x.shape).tgt
  map f := ρ f.hom.left.hom f.hom.left.map_src f.hom.left.map_tgt
  map_id _ := realizedHomMap_id coherentRealization coherentRealizationVerticesIso rfl _ _
  map_comp _ _ :=
    (realizedHomMap_comp coherentRealization coherentRealizationVerticesIso rfl _ _ _ _ _ _).symm

/-- **The necklace hom** `E_K(a, b)` (Dugger–Spivak (4.1)): the colimit over the necklaces
`T ⟶ (K, a, b)` of the coherent homs `C[T](α, ω)`. The colimit exists because the category of
necklaces in `K` is small. -/
abbrev necklaceHom (a b : K _⦋0⦌) : SSet.{u} :=
  colimit (necklaceHomDiagram K a b)

variable {K}

theorem necklaceHomDiagram_obj {a b : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    (necklaceHomDiagram K a b).obj x = 𝓒 (necklaceShape x.shape).src (necklaceShape x.shape).tgt :=
  rfl

theorem necklaceHomDiagram_map {a b : K _⦋0⦌} {x y : ShapedOver necklaceShape ⟨K, a, b⟩}
    (f : x ⟶ y) :
    (necklaceHomDiagram K a b).map f = ρ f.hom.left.hom f.hom.left.map_src f.hom.left.map_tgt :=
  rfl

/-- A map of necklaces `x ⟶ y` over `K` identifies the generator at `x` with the generator at
`y` of its image. -/
theorem ι_app_necklaceHomDiagram_map_app {a b : K _⦋0⦌} {x y : ShapedOver necklaceShape ⟨K, a, b⟩}
    (f : x ⟶ y) {n : SimplexCategoryᵒᵖ} (p : ((necklaceHomDiagram K a b).obj x).obj n) :
    (colimit.ι (necklaceHomDiagram K a b) x).app n p =
      (colimit.ι (necklaceHomDiagram K a b) y).app n
        (((necklaceHomDiagram K a b).map f).app n p) :=
  congr($((colimit.w (necklaceHomDiagram K a b) f).symm).app n p)

/-- Composition on generators, typed by the necklace hom diagrams: for necklaces `x` from `a` to
`b` and `y` from `b` to `c` in `K`, the map `wedgeHomComp` into the coherent hom of the wedge
`x ∨ y`. -/
@[expose] def necklaceWedgeHomComp {a b c : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    (y : ShapedOver necklaceShape ⟨K, b, c⟩) :
    (necklaceHomDiagram K a b).obj x ⊗ (necklaceHomDiagram K b c).obj y ⟶
      (necklaceHomDiagram K a c).obj ((necklaceWedgeFunctor K a b c).obj (x, y)) :=
  wedgeHomComp x.shape y.shape

/-- Composition on generators is natural in both necklaces. -/
theorem necklaceWedgeHomComp_naturality {a b c : K _⦋0⦌}
    {x x' : ShapedOver necklaceShape ⟨K, a, b⟩} {y y' : ShapedOver necklaceShape ⟨K, b, c⟩}
    (f : x ⟶ x') (g : y ⟶ y') :
    ((necklaceHomDiagram K a b).map f ⊗ₘ (necklaceHomDiagram K b c).map g) ≫
        necklaceWedgeHomComp x' y' =
      necklaceWedgeHomComp x y ≫
        (necklaceHomDiagram K a c).map ((necklaceWedgeFunctor K a b c).map (f, g)) :=
  wedgeHomComp_naturality f.hom.left g.hom.left

variable (K)

/-- The cocone of the composites on pairs of generators. -/
@[expose] def necklaceHomCompCocone (a b c : K _⦋0⦌) :
    Cocone (externalProduct (necklaceHomDiagram K a b) (necklaceHomDiagram K b c)) where
  pt := necklaceHom K a c
  ι :=
    { app j := necklaceWedgeHomComp j.1 j.2 ≫
        colimit.ι (necklaceHomDiagram K a c) ((necklaceWedgeFunctor K a b c).obj j)
      naturality {j k} f := by
        have e : (externalProduct (necklaceHomDiagram K a b) (necklaceHomDiagram K b c)).map f =
            (necklaceHomDiagram K a b).map f.1 ⊗ₘ (necklaceHomDiagram K b c).map f.2 := by
          rw [tensorHom_def]
          rfl
        rw [e, ← Category.assoc, necklaceWedgeHomComp_naturality, Category.assoc,
          colimit.w (necklaceHomDiagram K a c) ((necklaceWedgeFunctor K a b c).map (f.1, f.2))]
        exact (Category.comp_id _).symm }

/-- **Composition of necklace homs** (Dugger–Spivak (4.2)). The tensor product
`E_K(a, b) ⊗ E_K(b, c)` is the colimit over pairs of necklaces of the tensor products of their
coherent homs, since `⊗` preserves colimits in each variable. On a pair of generators
`T ⟶ (K, a, b)` and `T' ⟶ (K, b, c)`, composition is `wedgeHomComp T T'` followed by the
generator of the wedge `T ∨ T' ⟶ (K, a, c)`. -/
@[expose] def necklaceHomComp (a b c : K _⦋0⦌) :
    necklaceHom K a b ⊗ necklaceHom K b c ⟶ necklaceHom K a c :=
  (IsColimit.tensor₂ (colimit.isColimit (necklaceHomDiagram K a b))
    (colimit.isColimit (necklaceHomDiagram K b c))).desc (necklaceHomCompCocone K a b c)

variable {K}

/-- Composition of necklace homs on a pair of generators. -/
@[reassoc]
theorem ι_tensorHom_ι_necklaceHomComp {a b c : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    (y : ShapedOver necklaceShape ⟨K, b, c⟩) :
    (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ colimit.ι (necklaceHomDiagram K b c) y) ≫
        necklaceHomComp K a b c =
      necklaceWedgeHomComp x y ≫
        colimit.ι (necklaceHomDiagram K a c) ((necklaceWedgeFunctor K a b c).obj (x, y)) := by
  have h := (IsColimit.tensor₂ (colimit.isColimit (necklaceHomDiagram K a b))
    (colimit.isColimit (necklaceHomDiagram K b c))).fac (necklaceHomCompCocone K a b c) (x, y)
  rw [tensor₂_ι_app] at h
  exact h

theorem necklaceHomComp_app_ι_app {a b c : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    (y : ShapedOver necklaceShape ⟨K, b, c⟩) {n : SimplexCategoryᵒᵖ}
    (p : ((necklaceHomDiagram K a b).obj x).obj n) (q : ((necklaceHomDiagram K b c).obj y).obj n) :
    (necklaceHomComp K a b c).app n
        ((colimit.ι (necklaceHomDiagram K a b) x).app n p,
          (colimit.ι (necklaceHomDiagram K b c) y).app n q) =
      (colimit.ι (necklaceHomDiagram K a c) ((necklaceWedgeFunctor K a b c).obj (x, y))).app n
        ((necklaceWedgeHomComp x y).app n (p, q)) :=
  congr($(ι_tensorHom_ι_necklaceHomComp x y).app n (p, q))

/-- Maps out of `E_K(a, b) ⊗ E_K(b, c)` are determined by their restrictions to pairs of
generators. -/
theorem necklaceHom_tensor_hom_ext {a b c : K _⦋0⦌} {Z : SSet.{u}}
    {φ ψ : necklaceHom K a b ⊗ necklaceHom K b c ⟶ Z}
    (h : ∀ x y, (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ
        colimit.ι (necklaceHomDiagram K b c) y) ≫ φ =
      (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ colimit.ι (necklaceHomDiagram K b c) y) ≫ ψ) :
    φ = ψ :=
  tensorHom_ext_of_isColimit (colimit.isColimit _) (colimit.isColimit _) h

/-- Maps out of `E_K(a, b) ⊗ (E_K(b, c) ⊗ E_K(c, d))` are determined by their restrictions to
triples of generators. -/
theorem necklaceHom_tensor_tensor_hom_ext {a b c d : K _⦋0⦌} {Z : SSet.{u}}
    {φ ψ : necklaceHom K a b ⊗ (necklaceHom K b c ⊗ necklaceHom K c d) ⟶ Z}
    (h : ∀ x y z, (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ
        (colimit.ι (necklaceHomDiagram K b c) y ⊗ₘ colimit.ι (necklaceHomDiagram K c d) z)) ≫ φ =
      (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ
        (colimit.ι (necklaceHomDiagram K b c) y ⊗ₘ colimit.ι (necklaceHomDiagram K c d) z)) ≫ ψ) :
    φ = ψ :=
  tensorHom_ext₃_of_isColimit (colimit.isColimit _) (colimit.isColimit _) (colimit.isColimit _) h

variable (K)

/-- **The identity of a necklace hom**: the identity of the coherent realization of the empty
necklace at `a`, as a generator of `E_K(a, a)`. -/
@[expose] def necklaceHomId (a : K _⦋0⦌) : 𝟙_ SSet.{u} ⟶ necklaceHom K a a :=
  nilHomId ≫ colimit.ι (necklaceHomDiagram K a a) (necklaceWedgeUnit K a)

variable {K}

/-- **The left unit law.** -/
theorem necklaceHom_id_comp (a b : K _⦋0⦌) :
    (λ_ (necklaceHom K a b)).inv ≫ necklaceHomId K a ▷ necklaceHom K a b ≫
      necklaceHomComp K a a b = 𝟙 _ := by
  refine colimit.hom_ext fun y ↦ ?_
  ext n p
  have h := necklaceHomComp_app_ι_app (necklaceWedgeUnit K a) y (nilHomId.app n PUnit.unit) p
  have h' := ι_app_necklaceHomDiagram_map_app ((necklaceWedgeLeftUnitor K a b).hom.app y)
    ((necklaceWedgeHomComp (necklaceWedgeUnit K a) y).app n (nilHomId.app n PUnit.unit, p))
  have e := congrArg DoublyPointedSSet.Hom.hom (necklaceWedgeLeftUnitor_hom_app_hom_left y)
  refine h.trans (h'.trans (congrArg _ ?_))
  rw [necklaceHomDiagram_map, realizedHomMap_congr e]
  exact realizedHomMap_nilWedgeIso_app_wedgeHomComp_app y.shape p

/-- **The right unit law.** -/
theorem necklaceHom_comp_id (a b : K _⦋0⦌) :
    (ρ_ (necklaceHom K a b)).inv ≫ necklaceHom K a b ◁ necklaceHomId K b ≫
      necklaceHomComp K a b b = 𝟙 _ := by
  refine colimit.hom_ext fun x ↦ ?_
  ext n p
  have h := necklaceHomComp_app_ι_app x (necklaceWedgeUnit K b) p (nilHomId.app n PUnit.unit)
  have h' := ι_app_necklaceHomDiagram_map_app ((necklaceWedgeRightUnitor K a b).hom.app x)
    ((necklaceWedgeHomComp x (necklaceWedgeUnit K b)).app n (p, nilHomId.app n PUnit.unit))
  have e := congrArg DoublyPointedSSet.Hom.hom (necklaceWedgeRightUnitor_hom_app_hom_left x)
  refine h.trans (h'.trans (congrArg _ ?_))
  rw [necklaceHomDiagram_map, realizedHomMap_congr e]
  exact realizedHomMap_wedgeNilIso_app_wedgeHomComp_app x.shape p

/-- **Associativity.** -/
theorem necklaceHom_assoc (a b c d : K _⦋0⦌) :
    (α_ (necklaceHom K a b) (necklaceHom K b c) (necklaceHom K c d)).inv ≫
        necklaceHomComp K a b c ▷ necklaceHom K c d ≫ necklaceHomComp K a c d =
      necklaceHom K a b ◁ necklaceHomComp K b c d ≫ necklaceHomComp K a b d := by
  refine necklaceHom_tensor_tensor_hom_ext fun x y z ↦ ?_
  ext n ⟨p, q, r⟩
  have h₁ := necklaceHomComp_app_ι_app x y p q
  have h₂ := necklaceHomComp_app_ι_app ((necklaceWedgeFunctor K a b c).obj (x, y)) z
    ((necklaceWedgeHomComp x y).app n (p, q)) r
  have h₃ := necklaceHomComp_app_ι_app y z q r
  have h₄ := necklaceHomComp_app_ι_app x ((necklaceWedgeFunctor K b c d).obj (y, z)) p
    ((necklaceWedgeHomComp y z).app n (q, r))
  have h₅ := ι_app_necklaceHomDiagram_map_app
    ((necklaceWedgeAssociator K a b c d).hom.app ((x, y), z))
    ((necklaceWedgeHomComp ((necklaceWedgeFunctor K a b c).obj (x, y)) z).app n
      ((necklaceWedgeHomComp x y).app n (p, q), r))
  have h₆ := realizedHomMap_wedgeAssocIso_app_wedgeHomComp_app x.shape y.shape z.shape p q r
  change (necklaceHomComp K a c d).app n ((necklaceHomComp K a b c).app n
      ((colimit.ι (necklaceHomDiagram K a b) x).app n p,
        (colimit.ι (necklaceHomDiagram K b c) y).app n q),
      (colimit.ι (necklaceHomDiagram K c d) z).app n r) =
    (necklaceHomComp K a b d).app n ((colimit.ι (necklaceHomDiagram K a b) x).app n p,
      (necklaceHomComp K b c d).app n ((colimit.ι (necklaceHomDiagram K b c) y).app n q,
        (colimit.ι (necklaceHomDiagram K c d) z).app n r))
  have e := congrArg DoublyPointedSSet.Hom.hom
    (necklaceWedgeAssociator_hom_app_hom_left ((x, y), z))
  rw [h₁, h₂, h₃, h₄]
  refine h₅.trans (congrArg _ ?_)
  rw [necklaceHomDiagram_map, realizedHomMap_congr e]
  exact h₆

variable (K)

/-- **The necklace enrichment** of the vertices of `K` (Dugger–Spivak §4): the homs are the
necklace homs `E_K(a, b)`, composition is `necklaceHomComp` and the identities are
`necklaceHomId`. -/
@[expose, instance_reducible]
def necklaceHomEnrichment : EnrichedCategory SSet.{u} (K _⦋0⦌) where
  Hom a b := necklaceHom K a b
  id a := necklaceHomId K a
  comp a b c := necklaceHomComp K a b c
  id_comp a b := necklaceHom_id_comp a b
  comp_id a b := necklaceHom_comp_id a b
  assoc a b c d := necklaceHom_assoc a b c d

/-- **The necklace simplicial category** `𝓗_K` (Dugger–Spivak §4, the simplicial category `E_K`
before Proposition 4.3): the small simplicial category on the vertices of `K` with the necklace
homs. Like the coherent realization `coherentRealization.obj K`, it is an object of
`SmallSimplicialCategory` under the Book's `Category` instance. -/
@[expose]
def necklaceHomCategory : SmallSimplicialCategory.{u} :=
  letI := necklaceHomEnrichment K
  EnrichedCat.of SSet.{u} (K _⦋0⦌)

/-- The objects of `𝓗_K` are the vertices of `K`. -/
theorem coe_necklaceHomCategory : (necklaceHomCategory K : Type u) = K _⦋0⦌ :=
  rfl

theorem necklaceHomCategory_hom (a b : necklaceHomCategory K) :
    (a ⟶[SSet.{u}] b) = necklaceHom K a b :=
  rfl

theorem necklaceHomCategory_eId (a : necklaceHomCategory K) :
    eId SSet.{u} a = necklaceHomId K a :=
  rfl

theorem necklaceHomCategory_eComp (a b c : necklaceHomCategory K) :
    eComp SSet.{u} a b c = necklaceHomComp K a b c :=
  rfl

end NecklaceHom

/-! ### Functoriality in the simplicial set -/

section Functoriality

open NecklaceShape

variable {K K' K'' : SSet.{u}}

/-- Postcomposition with `φ : K ⟶ K'` on the categories of necklaces:
`Nec(K, a, b) ⥤ Nec(K', φ a, φ b)`. It is `ShapedOver.map` for the doubly pointed map induced
by `φ`. -/
abbrev necklacePushforward (φ : K ⟶ K') (a b : K _⦋0⦌) :
    ShapedOver necklaceShape ⟨K, a, b⟩ ⥤
      ShapedOver necklaceShape ⟨K', φ.app (op ⦋0⦌) a, φ.app (op ⦋0⦌) b⟩ :=
  ShapedOver.map necklaceShape
    (DoublyPointedSSet.homMk (Y := ⟨K', φ.app (op ⦋0⦌) a, φ.app (op ⦋0⦌) b⟩) φ rfl rfl)

variable (φ : K ⟶ K')

/-- **The map of necklace homs induced by `φ : K ⟶ K'`**: a necklace `T ⟶ (K, a, b)` goes to its
composite with `φ`, and the coherent homs of `T` are unchanged. -/
@[expose] def necklaceHomMap (a b : K _⦋0⦌) :
    necklaceHom K a b ⟶ necklaceHom K' (φ.app (op ⦋0⦌) a) (φ.app (op ⦋0⦌) b) :=
  colimit.desc (necklaceHomDiagram K a b)
    { pt := necklaceHom K' (φ.app (op ⦋0⦌) a) (φ.app (op ⦋0⦌) b)
      ι :=
        { app x := colimit.ι (necklaceHomDiagram K' _ _) ((necklacePushforward φ a b).obj x)
          naturality _ _ f :=
            (colimit.w (necklaceHomDiagram K' _ _) ((necklacePushforward φ a b).map f)).trans
              (Category.comp_id _).symm } }

@[reassoc]
theorem ι_necklaceHomMap {a b : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    colimit.ι (necklaceHomDiagram K a b) x ≫ necklaceHomMap φ a b =
      colimit.ι (necklaceHomDiagram K' _ _) ((necklacePushforward φ a b).obj x) :=
  colimit.ι_desc _ _

theorem necklaceHomMap_app_ι_app {a b : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    {n : SimplexCategoryᵒᵖ} (p : ((necklaceHomDiagram K a b).obj x).obj n) :
    (necklaceHomMap φ a b).app n ((colimit.ι (necklaceHomDiagram K a b) x).app n p) =
      (colimit.ι (necklaceHomDiagram K' _ _) ((necklacePushforward φ a b).obj x)).app n p :=
  congr($(ι_necklaceHomMap φ x).app n p)

/-- Two necklaces over `K` with the same shape and equal maps give the same generators. -/
private theorem ι_mk_app_eq {a b : K _⦋0⦌} {T : NecklaceShape.{u}}
    {f g : necklaceShape T ⟶ ⟨K, a, b⟩} (h : f = g) {n : SimplexCategoryᵒᵖ}
    (p : (𝓒 (necklaceShape T).src (necklaceShape T).tgt).obj n) :
    (colimit.ι (necklaceHomDiagram K a b) (ShapedOver.mk T f)).app n p =
      (colimit.ι (necklaceHomDiagram K a b) (ShapedOver.mk T g)).app n p := by
  subst h
  rfl

/-- `φ` preserves the identities. -/
theorem necklaceHomId_necklaceHomMap (a : K _⦋0⦌) :
    necklaceHomId K a ≫ necklaceHomMap φ a a = necklaceHomId K' (φ.app (op ⦋0⦌) a) := by
  ext n ⟨⟩
  refine (necklaceHomMap_app_ι_app φ (necklaceWedgeUnit K a) _).trans (ι_mk_app_eq ?_ _)
  refine DoublyPointedSSet.hom_ext ?_
  change SSet.const a ≫ φ = SSet.const (φ.app (op ⦋0⦌) a)
  rw [SSet.const_comp]

/-- `φ` is compatible with composition. -/
theorem necklaceHomComp_necklaceHomMap (a b c : K _⦋0⦌) :
    necklaceHomComp K a b c ≫ necklaceHomMap φ a c =
      (necklaceHomMap φ a b ⊗ₘ necklaceHomMap φ b c) ≫
        necklaceHomComp K' (φ.app (op ⦋0⦌) a) (φ.app (op ⦋0⦌) b) (φ.app (op ⦋0⦌) c) := by
  refine necklaceHom_tensor_hom_ext fun x y ↦ ?_
  ext n ⟨p, q⟩
  change (necklaceHomMap φ a c).app n ((necklaceHomComp K a b c).app n
      ((colimit.ι (necklaceHomDiagram K a b) x).app n p,
        (colimit.ι (necklaceHomDiagram K b c) y).app n q)) =
    (necklaceHomComp K' _ _ _).app n
      ((necklaceHomMap φ a b).app n ((colimit.ι (necklaceHomDiagram K a b) x).app n p),
        (necklaceHomMap φ b c).app n ((colimit.ι (necklaceHomDiagram K b c) y).app n q))
  rw [necklaceHomComp_app_ι_app, necklaceHomMap_app_ι_app, necklaceHomMap_app_ι_app,
    necklaceHomMap_app_ι_app]
  exact (ι_mk_app_eq (wedgeDesc_comp_homMk φ x.arrow y.arrow) _).trans
    (necklaceHomComp_app_ι_app ((necklacePushforward φ a b).obj x)
      ((necklacePushforward φ b c).obj y) p q).symm

/-- **The simplicial functor `𝓗_K ⥤ 𝓗_K'` induced by `φ : K ⟶ K'`** (Dugger–Spivak §4: the
construction `E_K` is functorial in `K`). It is `φ` on vertices and `necklaceHomMap φ` on
homs. -/
@[expose] def necklaceHomCategoryMap : necklaceHomCategory K ⟶ necklaceHomCategory K' where
  obj := φ.app (op ⦋0⦌)
  map a b := necklaceHomMap φ a b
  map_id a := necklaceHomId_necklaceHomMap φ a
  map_comp a b c := necklaceHomComp_necklaceHomMap φ a b c

theorem necklaceHomMap_id (a b : K _⦋0⦌) : necklaceHomMap (𝟙 K) a b = 𝟙 _ := by
  refine colimit.hom_ext fun x ↦ ?_
  ext n p
  exact (necklaceHomMap_app_ι_app (𝟙 K) x p).trans
    (ι_mk_app_eq (Category.comp_id x.arrow) p)

theorem necklaceHomMap_comp (ψ : K' ⟶ K'') (a b : K _⦋0⦌) :
    necklaceHomMap (φ ≫ ψ) a b = necklaceHomMap φ a b ≫ necklaceHomMap ψ _ _ := by
  refine colimit.hom_ext fun x ↦ ?_
  ext n p
  refine (necklaceHomMap_app_ι_app (φ ≫ ψ) x p).trans ((ι_mk_app_eq
    (g := ((necklacePushforward ψ _ _).obj ((necklacePushforward φ a b).obj x)).arrow)
    (DoublyPointedSSet.hom_ext (Category.assoc x.arrow.hom φ ψ).symm) p).trans ?_)
  exact ((necklaceHomMap_app_ι_app ψ ((necklacePushforward φ a b).obj x) p).symm.trans
    (congrArg ((necklaceHomMap ψ _ _).app n) (necklaceHomMap_app_ι_app φ x p).symm))

private theorem comp_eqToHom_self {X Y : SSet.{u}} (f : X ⟶ Y) (h : Y = Y) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

variable (K) in
theorem necklaceHomCategoryMap_id : necklaceHomCategoryMap (𝟙 K) = 𝟙 (necklaceHomCategory K) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun a b ↦
    (comp_eqToHom_self _ _).trans (necklaceHomMap_id a b)

theorem necklaceHomCategoryMap_comp (ψ : K' ⟶ K'') :
    necklaceHomCategoryMap (φ ≫ ψ) = necklaceHomCategoryMap φ ≫ necklaceHomCategoryMap ψ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun a b ↦
    (comp_eqToHom_self _ _).trans (necklaceHomMap_comp φ ψ a b)

variable (K K')

/-- **The necklace simplicial category as a functor** `sSet ⥤ sCat`: `K ↦ 𝓗_K`. Like the coherent
realization `coherentRealization`, it takes values in `SmallSimplicialCategory` under the Book's
`Category` instance. -/
@[expose] def necklaceHomCategoryFunctor : SSet.{u} ⥤ SmallSimplicialCategory.{u} where
  obj K := necklaceHomCategory K
  map φ := necklaceHomCategoryMap φ
  map_id K := necklaceHomCategoryMap_id K
  map_comp φ ψ := necklaceHomCategoryMap_comp φ ψ

end Functoriality

end

end HigherToposTheory
