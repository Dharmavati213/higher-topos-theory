import HigherToposTheory

/-!
Root-import regressions for the necklace simplicial category `𝓗_K` (hub issue #1915, unit D1 of
tracker #1871). Run with `lake env lean -DwarningAsError=true tests/NecklaceHomCategory.lean`
after building the Book.

* Over `Δ[0]`, the identity of the unique vertex is the generator of the point necklace, and it
  is a unit for composition.
* Between the endpoints of `Δ[1]`, the edge gives a generator of the necklace hom, and maps of
  necklaces identify generators.
* In `Δ[2]`, composing the generators of the edges `0 → 1` and `1 → 2` gives the generator of
  the necklace `Δ[1] ∨ Δ[1] ⟶ Δ[2]`.
* `𝓗_K` is a small simplicial category, functorial in `K`.
-/

open CategoryTheory Limits SSet Opposite MonoidalCategory EnrichedCategory
open HigherToposTheory HigherToposTheory.NecklaceShape
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom)
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceHomCategoryTests
noncomputable section

/-- The edge `Δ[1]` as a one-bead shape. -/
abbrev I₁ : NecklaceShape.{u} :=
  .bead 1 one_pos

/-! ### The hom over `Δ[0]` -/

/-- The unique vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

-- The hom over `Δ[0]` is the colimit over the necklaces in `Δ[0]` of their coherent homs.
example :
    necklaceHom (Δ[0] : SSet.{u}) pt pt = colimit (necklaceHomDiagram (Δ[0] : SSet.{u}) pt pt) :=
  rfl

-- Its identity is the identity of `C[Δ[0]]`, as the generator of the point necklace.
example : necklaceHomId (Δ[0] : SSet.{u}) pt =
    nilHomId ≫ colimit.ι (necklaceHomDiagram (Δ[0] : SSet.{u}) pt pt) (necklaceWedgeUnit _ pt) :=
  rfl

-- Composing the identity with itself gives the identity.
example : (λ_ (necklaceHom (Δ[0] : SSet.{u}) pt pt)).inv ≫ necklaceHomId _ pt ▷ _ ≫
    necklaceHomComp _ pt pt pt = 𝟙 _ :=
  necklaceHom_id_comp pt pt

/-! ### The hom between the endpoints of `Δ[1]` -/

/-- The vertex `i` of `Δ[1]`. -/
abbrev w (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

/-- The edge `Δ[1]` as a necklace from `0` to `1` in `Δ[1]`. -/
abbrev edgeNec₁ : ShapedOver necklaceShape ⟨(Δ[1] : SSet.{u}), w 0, w 1⟩ :=
  ShapedOver.mk I₁ (necklaceInclusion I₁)

-- Its generator maps the coherent hom of the edge to the necklace hom from `0` to `1`.
example : realizedHom coherentRealization coherentRealizationVerticesIso
    (necklaceShape I₁.{u}).src (necklaceShape I₁).tgt ⟶ necklaceHom (Δ[1] : SSet.{u}) (w 0) (w 1) :=
  colimit.ι (necklaceHomDiagram (Δ[1] : SSet.{u}) (w 0) (w 1)) edgeNec₁

-- A map of necklaces over `Δ[1]` identifies the generators.
example (x : ShapedOver necklaceShape ⟨(Δ[1] : SSet.{u}), w 0, w 1⟩) (f : x ⟶ edgeNec₁)
    (n : SimplexCategoryᵒᵖ) (p : ((necklaceHomDiagram (Δ[1] : SSet.{u}) (w 0) (w 1)).obj x).obj n) :
    (colimit.ι (necklaceHomDiagram (Δ[1] : SSet.{u}) (w 0) (w 1)) x).app n p =
      (colimit.ι (necklaceHomDiagram (Δ[1] : SSet.{u}) (w 0) (w 1)) edgeNec₁).app n
        (((necklaceHomDiagram (Δ[1] : SSet.{u}) (w 0) (w 1)).map f).app n p) :=
  ι_app_necklaceHomDiagram_map_app f p

-- The identity of the source vertex is a left unit for the homs from `0` to `1`.
example : (λ_ (necklaceHom (Δ[1] : SSet.{u}) (w 0) (w 1))).inv ≫ necklaceHomId _ (w 0) ▷ _ ≫
    necklaceHomComp _ (w 0) (w 0) (w 1) = 𝟙 _ :=
  necklaceHom_id_comp _ _

/-! ### Composition in `Δ[2]` -/

/-- The vertex `i` of `Δ[2]`. -/
abbrev v (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

/-- The edge `[k, k + 1]` of `Δ[2]`, as a necklace in `Δ[2]`. -/
def edge (k : Fin 2) : necklaceShape I₁.{u} ⟶ ⟨Δ[2], v k.castSucc, v k.succ⟩ :=
  necklaceInclusion I₁ ≫ DoublyPointedSSet.homMk (stdSimplex.map (subinterval k 1 (by omega)))
    (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)

/-- The necklace hom diagram of `Δ[2]` from `i` to `j`. -/
abbrev D₂ (i j : Fin 3) :
    ShapedOver necklaceShape ⟨(Δ[2] : SSet.{u}), v i, v j⟩ ⥤ SSet.{u} :=
  necklaceHomDiagram (Δ[2] : SSet.{u}) (v i) (v j)

/-- The edge `[k, k + 1]` of `Δ[2]`, as an object of `Nec(Δ[2], k, k + 1)`. -/
abbrev edgeNec (k : Fin 2) : ShapedOver necklaceShape ⟨(Δ[2] : SSet.{u}), v k.castSucc, v k.succ⟩ :=
  ShapedOver.mk I₁ (edge k)

/-- The wedge `Δ[1] ∨ Δ[1] ⟶ Δ[2]` of the two edges, as an object of `Nec(Δ[2], 0, 2)`. -/
abbrev wedgeNec : ShapedOver necklaceShape ⟨(Δ[2] : SSet.{u}), v 0, v 2⟩ :=
  ShapedOver.mk (I₁.append I₁) (wedgeDesc (edge 0) (edge 1))

-- The composite of the generators of the edges `0 → 1` and `1 → 2` is the generator of their
-- wedge `Δ[1] ∨ Δ[1] ⟶ Δ[2]`, after composition on generators.
example : (colimit.ι (D₂.{u} 0 1) (edgeNec 0) ⊗ₘ colimit.ι (D₂.{u} 1 2) (edgeNec 1)) ≫
      necklaceHomComp _ (v 0) (v 1) (v 2) =
    wedgeHomComp I₁ I₁ ≫ colimit.ι (D₂.{u} 0 2) wedgeNec :=
  ι_tensorHom_ι_necklaceHomComp (edgeNec 0) (edgeNec 1)

-- The same on simplices.
example (n : SimplexCategoryᵒᵖ)
    (p : (realizedHom coherentRealization coherentRealizationVerticesIso
      (necklaceShape I₁.{u}).src (necklaceShape I₁).tgt).obj n)
    (q : (realizedHom coherentRealization coherentRealizationVerticesIso
      (necklaceShape I₁.{u}).src (necklaceShape I₁).tgt).obj n) :
    (necklaceHomComp _ (v 0) (v 1) (v 2)).app n
        ((colimit.ι (D₂.{u} 0 1) (edgeNec 0)).app n p,
          (colimit.ι (D₂.{u} 1 2) (edgeNec 1)).app n q) =
      (colimit.ι (D₂.{u} 0 2) wedgeNec).app n ((wedgeHomComp I₁ I₁).app n (p, q)) :=
  necklaceHomComp_app_ι_app (edgeNec 0) (edgeNec 1) p q

-- The composition of `𝓗_{Δ[2]}` is this composition.
example : eComp SSet.{u} (show necklaceHomCategory (Δ[2] : SSet.{u}) from v 0) (v 1) (v 2) =
    necklaceHomComp _ (v 0) (v 1) (v 2) :=
  rfl

/-! ### The simplicial category and its functoriality -/

-- `𝓗_K` is a small simplicial category on the vertices of `K`.
example (K : SSet.{u}) : SmallSimplicialCategory.{u} :=
  necklaceHomCategory K

example (K : SSet.{u}) : (necklaceHomCategory K : Type u) = K _⦋0⦌ :=
  rfl

example (K : SSet.{u}) (a b : necklaceHomCategory K) : (a ⟶[SSet.{u}] b) = necklaceHom K a b :=
  rfl

-- Its composition is associative.
example (K : SSet.{u}) (a b c d : necklaceHomCategory K) :
    (α_ _ _ _).inv ≫ eComp SSet.{u} a b c ▷ _ ≫ eComp SSet.{u} a c d =
      _ ◁ eComp SSet.{u} b c d ≫ eComp SSet.{u} a b d :=
  e_assoc SSet.{u} a b c d

-- A map `K ⟶ K'` induces a simplicial functor, which is the map on vertices.
example {K K' : SSet.{u}} (φ : K ⟶ K') (a : K _⦋0⦌) :
    (necklaceHomCategoryFunctor.map φ).obj a = φ.app (op ⦋0⦌) a :=
  rfl

example {K K' : SSet.{u}} (φ : K ⟶ K') (a b : K _⦋0⦌) :
    (necklaceHomCategoryFunctor.map φ).map a b = necklaceHomMap φ a b :=
  rfl

-- The edge `0 → 1` of `Δ[2]` sends the generator of the edge of `Δ[1]` to the generator of the
-- edge `0 → 1` of `Δ[2]`.
example : colimit.ι (necklaceHomDiagram (Δ[1] : SSet.{u}) (w 0) (w 1)) edgeNec₁.{u} ≫
    necklaceHomMap (stdSimplex.map (subinterval 0 1 (by omega))) (w 0) (w 1) =
      colimit.ι (necklaceHomDiagram (Δ[2] : SSet.{u}) _ _)
        ((necklacePushforward (stdSimplex.map (subinterval 0 1 (by omega))) (w 0) (w 1)).obj
          edgeNec₁) :=
  ι_necklaceHomMap _ _

-- Functoriality preserves identities and composition.
example {K K' : SSet.{u}} (φ : K ⟶ K') (a : K _⦋0⦌) :
    necklaceHomId K a ≫ necklaceHomMap φ a a = necklaceHomId K' (φ.app (op ⦋0⦌) a) :=
  necklaceHomId_necklaceHomMap φ a

example {K K' : SSet.{u}} (φ : K ⟶ K') (a b c : K _⦋0⦌) :
    necklaceHomComp K a b c ≫ necklaceHomMap φ a c =
      (necklaceHomMap φ a b ⊗ₘ necklaceHomMap φ b c) ≫ necklaceHomComp K' _ _ _ :=
  necklaceHomComp_necklaceHomMap φ a b c

example (K : SSet.{u}) : necklaceHomCategoryFunctor.map (𝟙 K) = 𝟙 (necklaceHomCategory K) :=
  necklaceHomCategoryFunctor.map_id K

end

end NecklaceHomCategoryTests
