module
import HigherToposTheory.Chapter4.NecklaceHomCategory

/-!
Narrow-import witnesses for the necklace simplicial category. Run with
`lake env lean -DwarningAsError=true tests/NecklaceHomCategoryImports.lean` after building the
Book.

The module alone supplies the necklace homs, their composition and identities, the laws of a
simplicial category, the small simplicial category `𝓗_K` and its functoriality in `K`. This file
is itself a module, so it sees only what the module exports. The examples are the uses planned
downstream: the comparison of `𝓗_K` with the coherent realization `C[K]` (Dugger–Spivak
Proposition 4.3, unit D2 of tracker #1871).
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory EnrichedCategory
open HigherToposTheory HigherToposTheory.NecklaceShape
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap vertex)
open scoped Simplicial

universe u

namespace NecklaceHomCategoryImportTests
noncomputable section

variable (K : SSet.{u})

/-! ### The homs -/

-- The typed object comparison unfolds to the Book's.
example : (coherentRealizationVerticesIso.{u} : _ ≅ _) = coherentRealizationObjectsIso :=
  rfl

-- The exposed definitions unfold outside the module.
example (a b : K _⦋0⦌) (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    (necklaceHomDiagram K a b).obj x = realizedHom coherentRealization
      coherentRealizationVerticesIso (necklaceShape x.shape).src (necklaceShape x.shape).tgt :=
  rfl

example (a b : K _⦋0⦌) {x y : ShapedOver necklaceShape ⟨K, a, b⟩} (f : x ⟶ y) :
    (necklaceHomDiagram K a b).map f = realizedHomMap coherentRealization
      coherentRealizationVerticesIso f.hom.left.hom f.hom.left.map_src f.hom.left.map_tgt :=
  rfl

example (a b : K _⦋0⦌) : necklaceHom K a b = colimit (necklaceHomDiagram K a b) :=
  rfl

example (a : K _⦋0⦌) :
    necklaceHomId K a = nilHomId ≫ colimit.ι (necklaceHomDiagram K a a) (necklaceWedgeUnit K a) :=
  rfl

/-! ### Composition on generators -/

example (T T' : NecklaceShape.{u}) {n : SimplexCategoryᵒᵖ}
    (p : (realizedHom coherentRealization coherentRealizationVerticesIso
      (necklaceShape T).src (necklaceShape T).tgt).obj n)
    (q : (realizedHom coherentRealization coherentRealizationVerticesIso
      (necklaceShape T').src (necklaceShape T').tgt).obj n) :
    (wedgeHomComp T T').app n (p, q) =
      (eComp SSet.{u}
        (vertex coherentRealization coherentRealizationVerticesIso
          (necklaceShape (T.append T')).src)
        (vertex coherentRealization coherentRealizationVerticesIso
          ((wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).tgt))
        (vertex coherentRealization coherentRealizationVerticesIso
          (necklaceShape (T.append T')).tgt)).app n
        ((realizedHomMap coherentRealization coherentRealizationVerticesIso (wedgeInl T T')
            (wedgeInl_app_src T T') rfl).app n p,
          (realizedHomMap coherentRealization coherentRealizationVerticesIso (wedgeInr T T')
            (wedgeInl_app_tgt T T').symm (wedgeInr_app_tgt T T')).app n q) :=
  rfl

example {T₁ T₂ T₁' T₂' : NecklaceShape.{u}} (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (v : necklaceShape T₁' ⟶ necklaceShape T₂') :
    (realizedHomMap coherentRealization coherentRealizationVerticesIso u.hom u.map_src u.map_tgt ⊗ₘ
        realizedHomMap coherentRealization coherentRealizationVerticesIso v.hom v.map_src
          v.map_tgt) ≫ wedgeHomComp T₂ T₂' =
      wedgeHomComp T₁ T₁' ≫ realizedHomMap coherentRealization coherentRealizationVerticesIso
        (wedgeMap u v).hom (wedgeMap u v).map_src (wedgeMap u v).map_tgt :=
  wedgeHomComp_naturality u v

/-! ### Composition of necklace homs and the laws -/

example {a b c : K _⦋0⦌} (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    (y : ShapedOver necklaceShape ⟨K, b, c⟩) :
    (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ colimit.ι (necklaceHomDiagram K b c) y) ≫
        necklaceHomComp K a b c =
      necklaceWedgeHomComp x y ≫
        colimit.ι (necklaceHomDiagram K a c) ((necklaceWedgeFunctor K a b c).obj (x, y)) :=
  ι_tensorHom_ι_necklaceHomComp x y

example {a b c : K _⦋0⦌} {Z : SSet.{u}} {φ ψ : necklaceHom K a b ⊗ necklaceHom K b c ⟶ Z}
    (h : ∀ x y, (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ
        colimit.ι (necklaceHomDiagram K b c) y) ≫ φ =
      (colimit.ι (necklaceHomDiagram K a b) x ⊗ₘ colimit.ι (necklaceHomDiagram K b c) y) ≫ ψ) :
    φ = ψ :=
  necklaceHom_tensor_hom_ext h

example (a b : K _⦋0⦌) :
    (λ_ (necklaceHom K a b)).inv ≫ necklaceHomId K a ▷ necklaceHom K a b ≫
      necklaceHomComp K a a b = 𝟙 _ :=
  necklaceHom_id_comp a b

example (a b : K _⦋0⦌) :
    (ρ_ (necklaceHom K a b)).inv ≫ necklaceHom K a b ◁ necklaceHomId K b ≫
      necklaceHomComp K a b b = 𝟙 _ :=
  necklaceHom_comp_id a b

example (a b c d : K _⦋0⦌) :
    (α_ (necklaceHom K a b) (necklaceHom K b c) (necklaceHom K c d)).inv ≫
        necklaceHomComp K a b c ▷ necklaceHom K c d ≫ necklaceHomComp K a c d =
      necklaceHom K a b ◁ necklaceHomComp K b c d ≫ necklaceHomComp K a b d :=
  necklaceHom_assoc a b c d

/-! ### The simplicial category -/

example : SmallSimplicialCategory.{u} :=
  necklaceHomCategory K

example : (necklaceHomCategory K : Type u) = K _⦋0⦌ :=
  rfl

example (a b : necklaceHomCategory K) : (a ⟶[SSet.{u}] b) = necklaceHom K a b :=
  rfl

example (a : necklaceHomCategory K) : eId SSet.{u} a = necklaceHomId K a :=
  rfl

example (a b c : necklaceHomCategory K) : eComp SSet.{u} a b c = necklaceHomComp K a b c :=
  rfl

/-! ### Functoriality -/

example {K' : SSet.{u}} (φ : K ⟶ K') (a b : K _⦋0⦌) (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    colimit.ι (necklaceHomDiagram K a b) x ≫ necklaceHomMap φ a b =
      colimit.ι (necklaceHomDiagram K' _ _) ((necklacePushforward φ a b).obj x) :=
  ι_necklaceHomMap φ x

example {K' : SSet.{u}} (φ : K ⟶ K') :
    (necklaceHomCategoryMap φ).obj = φ.app (op ⦋0⦌) :=
  rfl

example : necklaceHomCategoryFunctor.obj K = necklaceHomCategory K :=
  rfl

example {K' K'' : SSet.{u}} (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    necklaceHomCategoryFunctor.map (φ ≫ ψ) =
      necklaceHomCategoryFunctor.map φ ≫ necklaceHomCategoryFunctor.map ψ :=
  necklaceHomCategoryFunctor.map_comp φ ψ

end

end NecklaceHomCategoryImportTests
