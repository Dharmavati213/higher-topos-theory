import HigherToposTheory

/-!
Root-import regressions for HHR Proposition 6.9 by functorial inner replacement. Run with
`lake env lean -DwarningAsError=true tests/NecklaceReplacement.lean` after building the Book.

The generic replacement lemma is checked without hypotheses left over: for the identity functor
`I = 𝟭 𝒟`, every costructured arrow category `CostructuredArrow (𝟭 𝒟) X` has a terminal object,
so the replacement functor `Over B ⥤ 𝒢` is a weak homotopy equivalence for every endofunctor `R`
of `Over B` with a transformation `𝟭 ⟶ R`.

Three shape families are used: the single edge `Δ[1]` and the intervals `Iⁿ` (the library
family `intervalShape`), as in `tests/NecklaceRightMapping.lean`, and the necklaces (the library
family `necklaceShape`), only for the specialization of Proposition 6.9 below. The edge and the
intervals are categorical intervals (U5b; `isCategoricalInterval_intervalShape` for the
intervals), so the interval replacement `Φ_Δ : Δ/Hom^R_S(s, t) ⥤ 𝒢` is a weak homotopy
equivalence for every quasicategory `S`, with all hypotheses discharged; this is checked for
`S = Δ[1]`.

For the intervals, the hypothesis of Lemma 6.12(b) holds because the identity of `Iⁿ` is
terminal (`isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval`). For this
family `hNec` is a true statement about intervals, not a necklace statement and not the U4
input: `ShapedOver intervalShape X` is `Δ/Hom^R_X(0, 1)`, since the doubly pointed maps
`Iᵐ ⟶ Iⁿ` are the monotone maps `[m] ⟶ [n]` (`HigherToposTheory.Chapter4.IntervalMappingSpaces`).
That category is weakly contractible for every quasicategory `X` that is a categorical interval
(`IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape`). So Proposition 6.9
for the interval family holds unconditionally
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape`). Its
conclusion is elementary and holds for every simplicial set `S`
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape'`), so the
interval case only shows that the three hypotheses can all be met.

For the necklace family `necklaceShape`, `hreal` holds by `isCategoricalInterval_necklaceShape`
of `HigherToposTheory.Chapter4.Necklaces`. The specialization
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape` keeps `hNec` and
`hfib`, which need the open unit U4; it is only checked to elaborate.

The example of the form with U4's corollary only checks that the corollary elaborates. Its
hypothesis `hU4` is false for the edge family, and also for the interval family: `Λ²₁` at
`(0, 2)` has a point as coherent hom, but no edge from `0` to `2`, so it receives no doubly
pointed map from `Δ[1]` or from any `Iⁿ`.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite LeanFormalizations
open HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom)
open scoped Simplicial

universe u

namespace NecklaceReplacementTests
noncomputable section

/-! ### The generic replacement lemma -/

section Generic

variable {𝒟 : Type u} [Category.{u} 𝒟] (B : 𝒟) (R : Over B ⥤ Over B) (η : 𝟭 (Over B) ⟶ R)

/-- The replacement functor of the identity functor, with the objects of `Over B` as codes. -/
abbrev idReplacement :
    CostructuredArrow (𝟭 𝒟) B ⥤ ReplacementCodes R (fun X : Over B ↦ X) :=
  replacementFunctor R (fun X : Over B ↦ X) (𝟭 𝒟) (fun z ↦ Over.mk z.hom) (fun _ ↦ Iso.refl _)

-- The code category and the total category are small.
example : Type u := ReplacementCodes R (fun X : Over B ↦ X)

example (g h : ReplacementCodes R (fun X : Over B ↦ X)) : Type u := g ⟶ h

example : Type u := ReplacementTotal R (fun X : Over B ↦ X) (𝟭 𝒟)

-- Codes are iterates, and `R` acts on them by raising the index.
example (X : Over B) :
    ReplacementCodes.obj (R := R) (base := fun X : Over B ↦ X) (0, X) = R.obj X :=
  rfl

example (X : Over B) (k : ℕ) :
    ReplacementCodes.obj (R := R) (base := fun X : Over B ↦ X) (k + 1, X) =
      R.obj (ReplacementCodes.obj (R := R) (base := fun X : Over B ↦ X) (k, X)) :=
  rfl

example (g : ReplacementCodes R (fun X : Over B ↦ X)) :
    ((ReplacementCodes.succ R _).obj g).obj = R.obj g.obj :=
  ReplacementCodes.obj_succ_obj R _ g

-- The replacement functor sends `z` to the code `(0, z)`.
example (z : CostructuredArrow (𝟭 𝒟) B) : (idReplacement B R).obj z = (0, Over.mk z.hom) := rfl

-- The section followed by the projection to the codes is the replacement functor.
example : replacementSection R η (fun X : Over B ↦ X) (𝟭 𝒟) (fun z ↦ Over.mk z.hom)
      (fun _ ↦ Iso.refl _) ⋙ Comma.snd _ _ = idReplacement B R :=
  replacementSection_comp_snd _ _ _ _ _ _

-- The fibres `CostructuredArrow (𝟭 𝒟) X` have terminal objects.
theorem isWeaklyContractible_fibre (g : ReplacementCodes R (fun X : Over B ↦ X)) :
    IsWeaklyContractible (nerve (CostructuredArrow (𝟭 𝒟) g.obj.left)) :=
  isWeaklyContractible_nerve_of_isTerminal CostructuredArrow.mkIdTerminal

-- The generic lemma with every hypothesis discharged.
example : simplicialGeometricWeakEquivalences (nerveMap (idReplacement B R)) :=
  simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor R η _ _ _ _
    (isWeaklyContractible_fibre B R)

-- The projection to the codes, under the same hypothesis.
example : simplicialGeometricWeakEquivalences
    (nerveMap (Comma.snd (𝟭 𝒟) (ReplacementCodes.toBase R (fun X : Over B ↦ X)))) :=
  simplicialGeometricWeakEquivalences_nerveMap_replacementTotalSnd R _ _
    (isWeaklyContractible_fibre B R)

-- The section and the projection `π₂` are weak homotopy equivalences with no hypothesis.
example : simplicialGeometricWeakEquivalences (nerveMap (replacementSection R η
    (fun X : Over B ↦ X) (𝟭 𝒟) (fun z ↦ Over.mk z.hom) (fun _ ↦ Iso.refl _))) :=
  simplicialGeometricWeakEquivalences_nerveMap_replacementSection _ _ _ _ _ _

example : simplicialGeometricWeakEquivalences
    (nerveMap (replacementTotalProj R (fun X : Over B ↦ X) (𝟭 𝒟))) :=
  simplicialGeometricWeakEquivalences_nerveMap_replacementTotalProj R η _ _
    (fun z ↦ Over.mk z.hom) (fun _ ↦ Iso.refl _)

-- With `R` the identity and `η` the identity transformation.
example : simplicialGeometricWeakEquivalences (nerveMap (idReplacement B (𝟭 (Over B)))) :=
  simplicialGeometricWeakEquivalences_nerveMap_replacementFunctor _ (𝟙 _) _ _ _ _
    (isWeaklyContractible_fibre B _)

end Generic

/-! ### Inner replacement -/

section Inner

variable (S : SSet.{u}) (s t : S _⦋0⦌) (X : PtdOver S s t)

-- The unit is inner anodyne and the structure map of the replacement is an inner fibration.
example : innerAnodyneExtensions ((innerReplacementUnit S s t).app X).left.hom :=
  innerAnodyneExtensions_innerReplacementUnit S s t X

example : innerFibrations ((innerReplacement S s t).obj X).hom.hom :=
  innerFibrations_innerReplacement_hom S s t X

-- The replacement is pointed by the images of the points.
example : ((innerReplacementUnit S s t).app X).left.hom.app (op ⦋0⦌) X.left.src =
    ((innerReplacement S s t).obj X).left.src :=
  rfl

example : ((innerReplacementUnit S s t).app X).left.hom.app (op ⦋0⦌) X.left.tgt =
    ((innerReplacement S s t).obj X).left.tgt :=
  rfl

-- Over a quasicategory, every replacement and every iterate is a quasicategory.
example [S.Quasicategory] : ((innerReplacement S s t).obj X).left.toSSet.Quasicategory :=
  inferInstance

example [S.Quasicategory] (k : ℕ) :
    (replacementIter (innerReplacement S s t) X k).left.toSSet.Quasicategory :=
  inferInstance

-- Categorical intervals are preserved.
example (h : IsCategoricalInterval X.left.toSSet X.left.src X.left.tgt) (k : ℕ) :
    IsCategoricalInterval (replacementIter (innerReplacement S s t) X k).left.toSSet
      (replacementIter (innerReplacement S s t) X k).left.src
      (replacementIter (innerReplacement S s t) X k).left.tgt :=
  isCategoricalInterval_replacementIter_innerReplacement S s t h k

end Inner

/-! ### Shape families -/

/-- The single shape `Δ[1]`, pointed by its endpoints. -/
abbrev edgeShape : PUnit.{u + 1} → DoublyPointedSSet.{u} :=
  fun _ ↦ ⟨Δ[1], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1⟩

/-- The edge is a categorical interval. -/
theorem isCategoricalInterval_edgeShape (a : PUnit.{u + 1}) :
    IsCategoricalInterval (edgeShape a).toSSet (edgeShape a).src (edgeShape a).tgt :=
  isCategoricalInterval_stdSimplex_endpoints 1

/-! ### Comparisons and fibres -/

section Comparisons

variable (S : SSet.{u}) (s t : S _⦋0⦌)

example (X : DoublyPointedSSet.{u}) : (shapedOverToCostructuredArrow edgeShape X).IsEquivalence :=
  inferInstance

example : (rightMappingSimplexFunctor S s t).IsEquivalence := inferInstance

-- A simplex goes to its doubly pointed map.
example (x : CategoryOfSimplices (rightMappingSpace s t)) :
    ((rightMappingSimplexFunctor S s t).obj x).hom = rightMappingSimplexHom x.simplex :=
  rfl

/-- The vertex `0` of `Δ[1]`. -/
abbrev v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The vertex `1` of `Δ[1]`. -/
abbrev v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

-- `I•/Δ[1]_{0,1}` is weakly contractible: `Δ[1]` is a quasicategory and a categorical interval.
example : IsWeaklyContractible (nerve (CostructuredArrow rightMappingIntervalFunctor
    (⟨Δ[1], v₀, v₁⟩ : DoublyPointedSSet.{u}))) :=
  isWeaklyContractible_nerve_costructuredArrow_rightMappingIntervalFunctor _
    (isCategoricalInterval_stdSimplex_endpoints 1)

end Comparisons

/-! ### The code category -/

section Codes

variable (S : SSet.{u}) (s t : S _⦋0⦌)

example : Type u := NecklaceReplacementCodes edgeShape S s t

-- Every code is a categorical interval, and a quasicategory over a quasicategory.
example (g : NecklaceReplacementCodes intervalShape S s t) :
    IsCategoricalInterval g.obj.left.toSSet g.obj.left.src g.obj.left.tgt :=
  isCategoricalInterval_necklaceReplacementCodes _ S s t isCategoricalInterval_intervalShape g

example [S.Quasicategory] (g : NecklaceReplacementCodes edgeShape S s t) :
    g.obj.left.toSSet.Quasicategory :=
  inferInstance

-- `Φ_Nec` and `Φ_Δ` on objects.
example (x : ShapedOver edgeShape (DoublyPointedSSet.mk S s t)) :
    (necklaceReplacement edgeShape S s t).obj x = (0, Sum.inl x) :=
  rfl

example (x : CategoryOfSimplices (rightMappingSpace s t)) :
    (intervalReplacement edgeShape S s t).obj x =
      (0, Sum.inr ⟨x.dim, rightMappingSimplexHom x.simplex⟩) :=
  rfl

-- `Φ_Nec` on maps is inner replacement.
example {x y : ShapedOver edgeShape (DoublyPointedSSet.mk S s t)} (f : x ⟶ y) :
    ((necklaceReplacement edgeShape S s t).map f).hom = (innerReplacement S s t).map f.hom :=
  necklaceReplacement_map_hom _ S s t f

-- The square transformation is inner replacement of the maps `NL ⟶ Iⁿ`.
example (X : NecklaceRightMapping intervalShape S s t) :
    ((necklaceReplacementSquare intervalShape S s t).app X).hom =
      (innerReplacement S s t).map (Over.homMk
        (U := Over.mk ((NecklaceRightMapping.fiberObj intervalShape S s t X).arrow ≫
          rightMappingSimplexHom X.base.simplex))
        (V := Over.mk (rightMappingSimplexHom X.base.simplex))
        (NecklaceRightMapping.fiberObj intervalShape S s t X).arrow rfl) :=
  rfl

end Codes

/-! ### The replacement functors are weak homotopy equivalences -/

-- `Φ_Δ` for the edge and the interval families over `Δ[1]`, with all hypotheses discharged.
example : simplicialGeometricWeakEquivalences
    (nerveMap (intervalReplacement edgeShape.{u} Δ[1] v₀ v₁)) :=
  simplicialGeometricWeakEquivalences_nerveMap_intervalReplacement _ _ _ _
    isCategoricalInterval_edgeShape

example : simplicialGeometricWeakEquivalences
    (nerveMap (intervalReplacement intervalShape.{u} Δ[1] v₀ v₁)) :=
  simplicialGeometricWeakEquivalences_nerveMap_intervalReplacement _ _ _ _
    isCategoricalInterval_intervalShape

-- For every quasicategory.
example (S : SSet.{u}) [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (nerveMap (intervalReplacement intervalShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_intervalReplacement _ _ _ _
    isCategoricalInterval_intervalShape

/-! ### HHR Proposition 6.9 -/

section Proposition

variable (S : SSet.{u}) [S.Quasicategory] (s t : S _⦋0⦌)

-- For the interval family the proposition holds unconditionally.
example :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget intervalShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape S s t

-- For the interval family the conclusion holds for every simplicial set, here the horn `Λ[2, 1]`,
-- which is not a quasicategory.
example (a b : (Λ[2, 1] : SSet.{u}) _⦋0⦌) : simplicialGeometricWeakEquivalences
    (nerveMap (necklaceRightForget intervalShape (Λ[2, 1] : SSet.{u}) a b)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape' _ a b

-- The generic form, with the three hypotheses discharged by the library for the intervals.
-- Here `hNec` is a true statement about intervals, since `ShapedOver intervalShape X` is
-- `Δ/Hom^R_X(0, 1)`, and not a necklace statement.
example :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget intervalShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget _ S s t
    isCategoricalInterval_intervalShape
    (fun _ _ h ↦ h.isWeaklyContractible_nerve_shapedOver_intervalShape)
    isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval

-- `Φ_Nec` is a weak homotopy equivalence for the interval family as well.
example :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceReplacement intervalShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceReplacement _ S s t
    isCategoricalInterval_intervalShape
    (fun _ _ h ↦ h.isWeaklyContractible_nerve_shapedOver_intervalShape)

-- For necklaces `hreal` is discharged, and `hNec` and `hfib` remain. This only checks that the
-- specialization elaborates: both hypotheses need the open unit U4.
example (hNec : ∀ X : DoublyPointedSSet.{u}, X.toSSet.Quasicategory →
      IsCategoricalInterval X.toSSet X.src X.tgt →
        IsWeaklyContractible (nerve (ShapedOver necklaceShape X)))
    (hfib : ∀ n : ℕ,
      IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget necklaceShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape S s t hNec hfib

-- The form with U4's corollary as the hypothesis. This only checks that the corollary
-- elaborates: `hU4` is false for the edge, since `Λ²₁` at `(0, 2)` has a point as coherent hom
-- but no edge from `0` to `2`.
example (hU4 : ∀ X : DoublyPointedSSet.{u}, IsWeaklyContractible
      (realizedHom coherentRealization coherentRealizationObjectsIso X.src X.tgt) →
        IsWeaklyContractible (nerve (ShapedOver edgeShape X))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget edgeShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_of_realizedHom _ S s t
    isCategoricalInterval_edgeShape hU4

end Proposition

end

end NecklaceReplacementTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape',
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape]
