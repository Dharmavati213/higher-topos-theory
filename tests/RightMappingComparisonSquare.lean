import HigherToposTheory

/-!
Root-import regressions for the HHR §6.2 square of the printed comparison
`rightMappingComparison s t`, conditional on the canonical strict-fibre premise
`NecklaceStrictFibersContractible`, with a check that the premise's conclusion holds whenever
`P` is a necklace. Run with
`lake env lean -DwarningAsError=true tests/RightMappingComparisonSquare.lean` after building the
Book.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory IsFinal)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial

universe u

namespace RightMappingComparisonSquareTests
noncomputable section

/-! ### Change of index category -/

section Reindex

variable {𝒜 ℬ : Type u} [Category.{u} 𝒜] [Category.{u} ℬ] (G : 𝒜 ⥤ ℬ) (D : ℬ ⥤ SSet.{u})
  {Z : SSet.{u}} (ι : D ⟶ (Functor.const ℬ).obj Z)

-- The change of index category keeps the simplex and applies `G` to the index.
example (X : DiagramSimplices (G ⋙ D)) :
    (diagramSimplicesReindex G D).obj X = DiagramSimplices.mk (G.obj X.base) X.simplex :=
  rfl

-- Both squares of the handoff hold by `rfl`.
example :
    diagramSimplicesReindex G D ⋙ Grothendieck.forget (D ⋙ categoryOfSimplicesFunctor) =
      Grothendieck.forget ((G ⋙ D) ⋙ categoryOfSimplicesFunctor) ⋙ G :=
  rfl

example :
    diagramSimplicesReindex G D ⋙ diagramSimplicesComparison ι =
      diagramSimplicesComparison (Functor.whiskerLeft G ι) :=
  rfl

example :
    nerveMap (diagramSimplicesReindex G D) ≫ diagramSimplicesLastVertex ι =
      diagramSimplicesLastVertex (Functor.whiskerLeft G ι) :=
  nerveMap_diagramSimplicesReindex_comp_diagramSimplicesLastVertex G ι

-- The two-out-of-three statement can be instantiated, here along the identity functor.
example (hD : ∀ b, IsWeaklyContractible (D.obj b))
    (hι : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber ι z))) :
    simplicialGeometricWeakEquivalences (𝟙 Z) :=
  simplicialGeometricWeakEquivalences_of_diagramSimplicesReindex (𝟭 ℬ) ι ι (𝟙 Z)
    (by ext; simp) (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence (𝟭 ℬ)) hD hι
    (simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex ι hι)

end Reindex

/-! ### The canonical cocone and the premise -/

section Premise

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (P : DoublyPointedSSet.{u})

-- The value at `p : real a ⟶ P` is the coherent Hom `C[real a](0, 1)`.
example (x : ShapedOver real P) :
    (shapedOverHom real P).obj x =
      realizedHom coherentRealization coherentRealizationObjectsIso (real x.shape).src
        (real x.shape).tgt :=
  rfl

-- The leg at `p` is the coherent realization of `p`, as in the cocone of unit D2.
example (x : ShapedOver real P) :
    (shapedOverCocone real P).app x =
      realizedHomMap coherentRealization coherentRealizationObjectsIso x.arrow.hom
        x.arrow.map_src x.arrow.map_tgt :=
  rfl

-- The vertex is `C[P](0, 1)`.
example :
    DoublyPointedSSet.realizedHomFunctor.obj P =
      realizedHom coherentRealization coherentRealizationObjectsIso P.src P.tgt :=
  rfl

-- An object of a strict fibre is a necklace `T ⟶ P` with a simplex of `C[T](α, ω)` over `z`.
example {r : ℕ} (z : (Δ[r] : SSet.{u}) ⟶ DoublyPointedSSet.realizedHomFunctor.obj P)
    (e : ComparisonFiber (shapedOverCocone necklaceShape P) z) :
    e.val.1 ≫ DoublyPointedSSet.realizedHomFunctor.map e.obj.arrow = z :=
  e.val.2

-- The premise unfolds to the strict-fibre statement for every `P`, `r` and `z`.
example :
    NecklaceStrictFibersContractible.{u} ↔
      ∀ (P : DoublyPointedSSet.{u}) (r : ℕ)
        (z : (Δ[r] : SSet.{u}) ⟶
          realizedHom coherentRealization coherentRealizationObjectsIso P.src P.tgt),
        IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone necklaceShape P) z)) :=
  Iff.rfl

-- The statement planned for unit F2, for every simplicial set `K` and vertices `a`, `b`, is the
-- premise: a doubly pointed simplicial set is a triple `(K, a, b)`.
example (hF2 : ∀ (K : SSet.{u}) (a b : K _⦋0⦌) (r : ℕ)
      (z : (Δ[r] : SSet.{u}) ⟶ realizedHom coherentRealization coherentRealizationObjectsIso a b),
      IsWeaklyContractible
        (nerve (ComparisonFiber (shapedOverCocone necklaceShape ⟨K, a, b⟩) z))) :
    NecklaceStrictFibersContractible.{u} :=
  fun P ↦ hF2 P.toSSet P.src P.tgt

-- Conversely, the premise gives that statement.
example (h : NecklaceStrictFibersContractible.{u}) (K : SSet.{u}) (a b : K _⦋0⦌) (r : ℕ)
    (z : (Δ[r] : SSet.{u}) ⟶ realizedHom coherentRealization coherentRealizationObjectsIso a b) :
    IsWeaklyContractible
      (nerve (ComparisonFiber (shapedOverCocone necklaceShape ⟨K, a, b⟩) z)) :=
  h ⟨K, a, b⟩ r z

end Premise

/-! ### The premise at necklaces

A sanity check on the premise: its conclusion is provable whenever `P` is itself a necklace `T`.
Over a simplex `z` of `C[T](α, ω)`, the identity of `T` together with `z` is an object of the
strict fibre, and every other object `(T', p, y)` maps to it uniquely, through `p` itself. A
category with a terminal object has a weakly contractible nerve. The two instances below are the
empty necklace `Δ[0]`, whose source and target coincide, and the one-bead necklace `Δ[1]`. -/

section PremiseAtNecklaces

open DoublyPointedSSet (realizedHomFunctor)

variable (T : NecklaceShape.{u}) {r : ℕ} (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj
  (necklaceShape T))

/-- The object of the strict fibre over `z` given by the identity of `T` and `z` itself. -/
def necklaceFiberSelf : ComparisonFiber (shapedOverCocone necklaceShape (necklaceShape T)) z :=
  (comparisonFiberFunctor (shapedOverCocone necklaceShape (necklaceShape T)) z).elementsMk
    (ShapedOver.mk T (𝟙 _)) ⟨z, by
      change z ≫ realizedHomFunctor.map (𝟙 _) = z
      rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩

/-- The object `necklaceFiberSelf T z` is terminal: the map from `(T', p, y)` is `p`. -/
def necklaceFiberSelfIsTerminal : IsTerminal (necklaceFiberSelf T z) :=
  IsTerminal.ofUniqueHom
    (fun e ↦ ⟨ShapedOver.homMk e.obj.arrow (Category.comp_id _), Subtype.ext e.val.2⟩)
    (fun e g ↦ by
      apply Functor.Elements.Hom.ext
      apply ShapedOver.hom_ext
      have hg := ShapedOver.w g.hom
      simp only [necklaceFiberSelf] at hg
      exact hg)

/-- The conclusion of `NecklaceStrictFibersContractible` at every necklace `P = T`. -/
theorem necklaceStrictFiber_isWeaklyContractible :
    IsWeaklyContractible
      (nerve (ComparisonFiber (shapedOverCocone necklaceShape (necklaceShape T)) z)) :=
  isWeaklyContractible_nerve_of_isTerminal (necklaceFiberSelfIsTerminal T z)

end PremiseAtNecklaces

/-- The conclusion of the premise at the empty necklace `Δ[0]`, where source and target agree. -/
theorem necklaceStrictFiber_isWeaklyContractible_nil {r : ℕ}
    (z : (Δ[r] : SSet.{u}) ⟶
      DoublyPointedSSet.realizedHomFunctor.obj (necklaceShape NecklaceShape.nil)) :
    IsWeaklyContractible (nerve (ComparisonFiber
      (shapedOverCocone necklaceShape (necklaceShape NecklaceShape.nil)) z)) :=
  necklaceStrictFiber_isWeaklyContractible _ z

/-- The conclusion of the premise at `Δ[1]`, the necklace with one bead of dimension `1`. -/
theorem necklaceStrictFiber_isWeaklyContractible_bead_one {r : ℕ}
    (z : (Δ[r] : SSet.{u}) ⟶
      DoublyPointedSSet.realizedHomFunctor.obj (necklaceShape (NecklaceShape.bead 1 Nat.one_pos))) :
    IsWeaklyContractible (nerve (ComparisonFiber
      (shapedOverCocone necklaceShape (necklaceShape (NecklaceShape.bead 1 Nat.one_pos))) z)) :=
  necklaceStrictFiber_isWeaklyContractible _ z

/-! ### The square -/

section Square

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) {S : SSet.{u}} (s t : S _⦋0⦌)

-- Unit H1's diagram is the restriction of the canonical diagram along `necklaceRightForget`.
example :
    necklaceRightForget real S s t ⋙ shapedOverHom real (DoublyPointedSSet.mk S s t) =
      shapedSimplicesHom real (rightMappingSpace s t) :=
  rfl

-- The lower square commutes strictly, with the printed comparison as its bottom edge.
example :
    shapedSimplicesLastVertex real (rightMappingSpace s t) ≫ rightMappingComparison s t =
      nerveMap (diagramSimplicesReindex (necklaceRightForget real S s t)
          (shapedOverHom real (DoublyPointedSSet.mk S s t))) ≫
        diagramSimplicesLastVertex (shapedOverCocone real (DoublyPointedSSet.mk S s t)) :=
  shapedSimplicesLastVertex_comp_rightMappingComparison real s t

-- The upper square commutes strictly.
example :
    nerveMap (diagramSimplicesReindex (necklaceRightForget real S s t)
          (shapedOverHom real (DoublyPointedSSet.mk S s t))) ≫
        nerveMap (diagramSimplicesForget (shapedOverHom real (DoublyPointedSSet.mk S s t))) =
      nerveMap (diagramSimplicesForget (shapedSimplicesHom real (rightMappingSpace s t))) ≫
        nerveMap (necklaceRightForget real S s t) :=
  rfl

end Square

/-! ### The main theorem, conditionally -/

section Main

variable (h : NecklaceStrictFibersContractible.{u})

example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  h.simplicialGeometricWeakEquivalences_rightMappingComparison s t

-- An instance: the nerve of a small category.
example {C : Type u} [Category.{u} C] (X Y : C) :
    simplicialGeometricWeakEquivalences
      (rightMappingComparison (X := nerve C) (nerveEquiv.symm X) (nerveEquiv.symm Y)) :=
  h.simplicialGeometricWeakEquivalences_rightMappingComparison _ _

-- The intermediate consequences of the premise.
example (P : DoublyPointedSSet.{u}) :
    IsWeaklyContractible (nerve (ShapedOver necklaceShape P)) ↔
      IsWeaklyContractible
        (realizedHom coherentRealization coherentRealizationObjectsIso P.src P.tgt) :=
  h.isWeaklyContractible_nerve_shapedOver_iff P

example (n : ℕ) :
    IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n))) :=
  h.isWeaklyContractible_nerve_shapedOver_rightMappingInterval n

example (S : SSet.{u}) [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget necklaceShape S s t)) :=
  h.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget S s t

example (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (shapedSimplicesLastVertex necklaceShape K) :=
  (h.simplicialGeometricWeakEquivalences_shapedSimplices_zigzag K).2

example (P : DoublyPointedSSet.{u}) :
    toKanHomotopyCategory.obj (nerve (ShapedOver necklaceShape P)) ≅
      toKanHomotopyCategory.obj
        (realizedHom coherentRealization coherentRealizationObjectsIso P.src P.tgt) :=
  h.shapedOverZigzagIso P

-- The hypothesis `H` of `HFinalContractibility`, in the exact form its consumers take.
example :
    ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b) :=
  h.forall_simplicialGeometricWeakEquivalences_rightMappingComparison

example {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y) : SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison hy
    h.forall_simplicialGeometricWeakEquivalences_rightMappingComparison

-- The first factor `f′`.
example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso
        (LeanFormalizations.Quasicategories.Straightening.sliceProjection t) s) :=
  h.simplicialGeometricWeakEquivalences_fiberToStraightening s t

-- The conditional consumers.
example {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  h.isHFinal_iff_isFinal y

example {C : Type u} [Category.{u} C] (X : C) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  h.isHFinal_nerve_iff_nonempty_isTerminal X

example {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  h.isCategoricalEquivalence_of_categoricalEquivalences f hf

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    SimplicialMap.IsCategoricalEquivalence p :=
  h.isCategoricalEquivalence_of_rlp_monomorphisms hp

end Main

end
end RightMappingComparisonSquareTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``RightMappingComparisonSquareTests.necklaceStrictFiber_isWeaklyContractible,
  ``RightMappingComparisonSquareTests.necklaceStrictFiber_isWeaklyContractible_nil,
  ``RightMappingComparisonSquareTests.necklaceStrictFiber_isWeaklyContractible_bead_one]
