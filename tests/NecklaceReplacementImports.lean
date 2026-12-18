module
import HigherToposTheory.Chapter4.NecklaceReplacement

/-!
Narrow-import witnesses for HHR Proposition 6.9 by functorial inner replacement. Run with
`lake env lean -DwarningAsError=true tests/NecklaceReplacementImports.lean` after building the
Book.

The module alone supplies the generic replacement lemma, inner replacement over `(S, s, t)`,
the identifications of shaped objects and of simplices of `Hom^R_S(s, t)` with costructured
arrows, the code category, the replacement functors `Φ_Nec` and `Φ_Δ`, the square
transformation and Proposition 6.9. This file is itself a module, so the checks by `rfl` use
only what the module exports.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom)
open scoped Simplicial

universe u

namespace NecklaceReplacementImportTests
noncomputable section

/-! ### Universes -/

section Universes

variable {𝒟 : Type*} [Category.{u} 𝒟] {B : 𝒟} (R : Over B ⥤ Over B) {Code : Type u}
  (base : Code → Over B) {C : Type u} [Category.{u} C] (I : C ⥤ 𝒟)

example : Type u := ReplacementCodes R base

example (g h : ReplacementCodes R base) : Type u := g ⟶ h

example : Type u := ReplacementTotal R base I

example (X Y : ReplacementTotal R base I) : Type u := X ⟶ Y

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (S : SSet.{u}) (s t : S _⦋0⦌)

example : Type u := NecklaceReplacementCodes real S s t

example : Type u := NecklaceCode real S s t

example : Type u := StdSimplexIndex.{u}

end Universes

/-! ### Exported descriptions of the constructions -/

section Generic

variable {𝒟 : Type*} [Category.{u} 𝒟] {B : 𝒟} (R : Over B ⥤ Over B) (η : 𝟭 (Over B) ⟶ R)
  {Code : Type u} (base : Code → Over B) {C : Type u} [Category.{u} C] (I : C ⥤ 𝒟)
  (code : CostructuredArrow I B → Code) (e : ∀ z, base (code z) ≅ Over.mk z.hom)

-- Codes are iterates of `R`, and `R` acts on them by raising the index.
example (c : Code) :
    ReplacementCodes.obj (R := R) (base := base) (0, c) = R.obj (base c) :=
  rfl

example (c : Code) (k : ℕ) :
    ReplacementCodes.obj (R := R) (base := base) (k + 1, c) =
      R.obj (ReplacementCodes.obj (R := R) (base := base) (k, c)) :=
  rfl

example (g : ReplacementCodes R base) : (ReplacementCodes.succ R base).obj g = (g.1 + 1, g.2) :=
  rfl

example {g h : ReplacementCodes R base} (f : g ⟶ h) :
    ((ReplacementCodes.succ R base).map f).hom = R.map f.hom :=
  rfl

-- The replacement functor.
example (z : CostructuredArrow I B) : (replacementFunctor R base I code e).obj z = (0, code z) :=
  rfl

example {z z' : CostructuredArrow I B} (ψ : z ⟶ z') :
    ((replacementFunctor R base I code e).map ψ).hom =
      R.map ((e z).hom ≫ Over.homMk (U := Over.mk z.hom) (V := Over.mk z'.hom) (I.map ψ.left)
        (CostructuredArrow.w ψ) ≫ (e z').inv) :=
  rfl

-- The section and the projection `π₂`.
example (z : CostructuredArrow I B) :
    ((replacementSection R η base I code e).obj z).hom =
      (e z).inv.left ≫ (η.app (base (code z))).left :=
  rfl

example (X : ReplacementTotal R base I) :
    ((replacementTotalProj R base I).obj X).hom = X.hom ≫ X.right.obj.hom :=
  rfl

example : replacementSection R η base I code e ⋙ Comma.snd _ _ =
    replacementFunctor R base I code e :=
  rfl

-- The shift.
example (X : ReplacementTotal R base I) :
    ((replacementShift R η base I).obj X).hom = X.hom ≫ (η.app X.right.obj).left :=
  rfl

example (X : ReplacementTotal R base I) :
    ((replacementShiftUnit R η base I).app X).right.hom = η.app X.right.obj :=
  rfl

end Generic

section Necklace

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (S : SSet.{u}) (s t : S _⦋0⦌)

-- Inner replacement and its unit.
example (X : PtdOver S s t) :
    ((innerReplacement S s t).obj X).left.toSSet =
      innerReplacementData.Z.obj (Arrow.mk X.hom.hom) :=
  rfl

example (X : PtdOver S s t) :
    ((innerReplacementUnit S s t).app X).left.hom =
      innerReplacementData.i.app (Arrow.mk X.hom.hom) :=
  rfl

example (X : PtdOver S s t) :
    ((innerReplacement S s t).obj X).hom.hom = innerReplacementData.p.app (Arrow.mk X.hom.hom) :=
  rfl

example [S.Quasicategory] (X : PtdOver S s t) :
    ((innerReplacement S s t).obj X).left.toSSet.Quasicategory :=
  inferInstance

-- The cosimplicial interval and the comparisons.
example (n : StdSimplexIndex.{u}) :
    rightMappingIntervalFunctor.obj n = rightMappingInterval n.down :=
  rfl

example {m n : StdSimplexIndex.{u}} (f : m ⟶ n) :
    rightMappingIntervalFunctor.map f = rightMappingIntervalMap f.hom :=
  rfl

example (X : DoublyPointedSSet.{u}) (x : ShapedOver real X) :
    ((shapedOverToCostructuredArrow real X).obj x).hom = x.arrow :=
  rfl

example (X : DoublyPointedSSet.{u}) : (shapedOverToCostructuredArrow real X).IsEquivalence :=
  inferInstance

example (x : CategoryOfSimplices (rightMappingSpace s t)) :
    ((rightMappingSimplexFunctor S s t).obj x).hom = rightMappingSimplexHom x.simplex :=
  rfl

example : (rightMappingSimplexFunctor S s t).IsEquivalence := inferInstance

-- The codes and the replacement functors.
example (c : NecklaceCode real S s t) :
    necklaceCodeBase real S s t c = Sum.elim (fun x ↦ Over.mk x.2) (fun x ↦ Over.mk x.2) c :=
  rfl

example (x : ShapedOver real (DoublyPointedSSet.mk S s t)) :
    (necklaceReplacement real S s t).obj x = (0, Sum.inl x) :=
  rfl

example (x : CategoryOfSimplices (rightMappingSpace s t)) :
    (intervalReplacement real S s t).obj x =
      (0, Sum.inr ⟨x.dim, rightMappingSimplexHom x.simplex⟩) :=
  rfl

example (X : NecklaceRightMapping real S s t) :
    ((necklaceReplacementSquare real S s t).app X).hom =
      (innerReplacement S s t).map (Over.homMk
        (U := Over.mk ((NecklaceRightMapping.fiberObj real S s t X).arrow ≫
          rightMappingSimplexHom X.base.simplex))
        (V := Over.mk (rightMappingSimplexHom X.base.simplex))
        (NecklaceRightMapping.fiberObj real S s t X).arrow rfl) :=
  rfl

end Necklace

end

end NecklaceReplacementImportTests

example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_replacementTotalProj,
  ``HigherToposTheory.necklaceReplacement_map_hom,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom]
