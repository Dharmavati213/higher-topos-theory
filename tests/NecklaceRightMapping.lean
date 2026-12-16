import HigherToposTheory

/-!
Root-import regressions for the Grothendieck model of shaped objects over the right mapping
space and HHR Lemma 6.12(b). Run with
`lake env lean -DwarningAsError=true tests/NecklaceRightMapping.lean` after building the Book.

The examples use two shape families. The single shape `Δ[1]`, pointed by its endpoints, is the
simplest necklace. The intervals `Iⁿ` themselves form the second family. Over `Iⁿ` the
identity is then a terminal shaped object, so the hypothesis of Lemma 6.12(b) holds, and the
lemma gives a weak homotopy equivalence `I•/I•/S_{s,t} ⥤ I•/S_{s,t}` for every `S`. For
`S = Δ[1]` with `s = 0` and `t = 1`, the right mapping space is terminal, and the Grothendieck
model has a weakly contractible nerve.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite LeanFormalizations
open HigherToposTheory
open scoped Simplicial

universe u

namespace NecklaceRightMappingTests
noncomputable section

/-! ### Shape families -/

/-- The single shape `Δ[1]`, pointed by its endpoints. -/
abbrev edgeShape : PUnit.{u + 1} → DoublyPointedSSet.{u} :=
  fun _ ↦ ⟨Δ[1], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1⟩

/-- The intervals `Iⁿ` as a family of shapes. -/
abbrev intervalShape : ULift.{u} ℕ → DoublyPointedSSet.{u} :=
  fun n ↦ rightMappingInterval n.down

-- The shaped categories are small.
example (B : DoublyPointedSSet.{u}) : Type u := ShapedOver edgeShape B

example (B : DoublyPointedSSet.{u}) (x y : ShapedOver edgeShape B) : Type u := x ⟶ y

-- `PtdOver` is the large overcategory of `(S, s, t)`. The shaped objects over `(S, s, t)` form
-- a full subcategory of it.
example (S : SSet.{u}) (s t : S _⦋0⦌) : Type (u + 1) := PtdOver S s t

example (S : SSet.{u}) (s t : S _⦋0⦌) :
    ShapedOver edgeShape (DoublyPointedSSet.mk S s t) ⥤ PtdOver S s t :=
  inducedFunctor _

example (S : SSet.{u}) (s t : S _⦋0⦌) :
    (inducedFunctor (fun x : Σ a : PUnit.{u + 1}, edgeShape a ⟶ DoublyPointedSSet.mk S s t ↦
      Over.mk x.2) : ShapedOver edgeShape _ ⥤ PtdOver S s t).FullyFaithful :=
  fullyFaithfulInducedFunctor _

-- Over the edge `(Δ[1], 0, 1)`, the identity is a terminal shaped object.
example : IsWeaklyContractible (nerve (ShapedOver edgeShape.{u}
    ⟨Δ[1], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1⟩)) :=
  isWeaklyContractible_nerve_of_isTerminal
    (ShapedOver.isTerminalMk (real := edgeShape) (a := PUnit.unit) (𝟙 _))

-- Over `Iⁿ`, the identity is a terminal shaped object of the interval family.
theorem isWeaklyContractible_nerve_intervalShape (n : ℕ) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape.{u} (rightMappingInterval n))) :=
  isWeaklyContractible_nerve_of_isTerminal
    (ShapedOver.isTerminalMk (real := intervalShape) (a := ULift.up n) (𝟙 _))

/-! ### Functoriality in the base -/

section Map

variable {B B' B'' : DoublyPointedSSet.{u}} (g : B ⟶ B') (g' : B' ⟶ B'')

example (x : ShapedOver edgeShape B) :
    (ShapedOver.map edgeShape g).obj x = ShapedOver.mk x.shape (x.arrow ≫ g) :=
  ShapedOver.map_obj edgeShape g x

example {x y : ShapedOver edgeShape B} (f : x ⟶ y) :
    ((ShapedOver.map edgeShape g).map f).hom.left = f.hom.left := by
  simp

example : ShapedOver.map edgeShape (𝟙 B) = 𝟭 _ :=
  ShapedOver.map_id edgeShape

example : ShapedOver.map edgeShape (g ≫ g') = ShapedOver.map edgeShape g ⋙
    ShapedOver.map edgeShape g' :=
  ShapedOver.map_comp edgeShape g g'

-- Morphisms of shaped objects are maps of shapes over the base.
example {x y : ShapedOver edgeShape B} (f : x ⟶ y) : f.hom.left ≫ y.arrow = x.arrow := by
  simp

end Map

/-! ### Intervals and simplices of the right mapping space -/

-- The interval maps are functorial.
example (n : ℕ) : rightMappingIntervalMap (𝟙 (Δ[n] : SSet.{u})) = 𝟙 _ := by
  simp

example {m n p : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (g : (Δ[n] : SSet.{u}) ⟶ Δ[p]) :
    rightMappingIntervalMap (f ≫ g) = rightMappingIntervalMap f ≫ rightMappingIntervalMap g := by
  simp

-- On standard simplices they are the cosimplicial structure of the collapsed cones.
example {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (rightMappingIntervalMap (stdSimplex.{u}.map k)).hom =
      Quasicategories.rightMappingWeight.map k :=
  rightMappingIntervalMap_stdSimplex_map k

section Simplices

variable {S : SSet.{u}} {s t : S _⦋0⦌}

-- Simplices are doubly pointed maps from intervals, naturally.
example {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    rightMappingIntervalMap f ≫ rightMappingSimplexHom σ = rightMappingSimplexHom (f ≫ σ) := by
  simp

example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    (rightMappingSimplexEquiv n).symm (rightMappingSimplexHom σ) = σ :=
  (rightMappingSimplexEquiv n).symm_apply_apply σ

example {n : ℕ} (g : rightMappingInterval.{u} n ⟶ DoublyPointedSSet.mk S s t) :
    rightMappingSimplexHom ((rightMappingSimplexEquiv n).symm g) = g :=
  (rightMappingSimplexEquiv n).apply_symm_apply g

-- The doubly pointed map of a simplex is the Book's marked map.
example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace s t) :
    (rightMappingSimplexHom σ).hom = rightMappingMarkedMap s t σ := by
  simp

end Simplices

/-! ### The Grothendieck model over `Hom^R_{Δ[1]}(0, 1)` -/

section Edge

/-- The vertex `0` of `Δ[1]`. -/
abbrev v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The vertex `1` of `Δ[1]`. -/
abbrev v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The right mapping space from `0` to `1` in `Δ[1]` is terminal. -/
def isTerminalEdge : IsTerminal (rightMappingSpace v₀.{u} v₁) :=
  (Quasicategories.isTerminal_rightMappingSpace_stdSimplex (by decide : (0 : Fin 2) ≤ 1)).ofIso
    (rightMappingSpaceIso v₀ v₁).symm

/-- The vertex of `Hom^R_{Δ[1]}(0, 1)`. -/
abbrev edgeVertex : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace v₀.{u} v₁ :=
  isTerminalEdge.from _

/-- An object of the Grothendieck model for the interval shapes: the identity of `I⁰` over the
vertex of the right mapping space. -/
abbrev edgeObject : NecklaceRightMapping intervalShape.{u} Δ[1] v₀ v₁ :=
  ⟨CategoryOfSimplices.mk edgeVertex, ShapedOver.mk (real := intervalShape) (ULift.up 0) (𝟙 _)⟩

-- The projection forgets the shaped object.
example : (necklaceRightProjection intervalShape.{u} Δ[1] v₀ v₁).obj edgeObject =
    CategoryOfSimplices.mk edgeVertex :=
  rfl

-- The forgetful functor composes with the doubly pointed map of the simplex.
example : (necklaceRightForget intervalShape.{u} Δ[1] v₀ v₁).obj edgeObject =
    ShapedOver.mk (ULift.up 0) (𝟙 _ ≫ rightMappingSimplexHom edgeVertex) :=
  necklaceRightForget_obj _ _ _ _ _

example {X Y : NecklaceRightMapping intervalShape.{u} Δ[1] v₀ v₁} (f : X ⟶ Y) :
    ((necklaceRightForget intervalShape Δ[1] v₀ v₁).map f).hom.left =
      (NecklaceRightMapping.fiberHom intervalShape Δ[1] v₀ v₁ f).hom.left := by
  simp

-- The maps of shapes of identities and composites in the Grothendieck model.
example {X Y Z : NecklaceRightMapping intervalShape.{u} Δ[1] v₀ v₁} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (necklaceRightForget intervalShape Δ[1] v₀ v₁).map (f ≫ g) =
      (necklaceRightForget intervalShape Δ[1] v₀ v₁).map f ≫
        (necklaceRightForget intervalShape Δ[1] v₀ v₁).map g := by
  ext : 1
  rw [ShapedOver.comp_hom_left, necklaceRightForget_map_hom_left, necklaceRightForget_map_hom_left,
    necklaceRightForget_map_hom_left, NecklaceRightMapping.fiberHom_comp_hom_left]

-- After `ext : 1`, `simp` also computes the maps of shapes.
example {X Y Z : NecklaceRightMapping intervalShape.{u} Δ[1] v₀ v₁} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (necklaceRightForget intervalShape Δ[1] v₀ v₁).map (f ≫ g) =
      (necklaceRightForget intervalShape Δ[1] v₀ v₁).map f ≫
        (necklaceRightForget intervalShape Δ[1] v₀ v₁).map g := by
  ext : 1
  simp

example (X : NecklaceRightMapping intervalShape.{u} Δ[1] v₀ v₁) :
    (necklaceRightForget intervalShape Δ[1] v₀ v₁).map (𝟙 X) = 𝟙 _ := by
  ext : 1
  simp

/-- `Hom^R_{Δ[1]}(0, 1) ⟶ Δ[0]` lifts against all monomorphisms. -/
theorem rlp_terminal_from_edge :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace v₀.{u} v₁)) := by
  have : IsIso (terminal.from (rightMappingSpace v₀.{u} v₁)) :=
    isIso_of_isTerminal isTerminalEdge terminalIsTerminal _
  exact rlp_of_isIso _ _

-- HHR Lemma 6.12(b) for the interval shapes over the edge.
theorem simplicialGeometricWeakEquivalences_edge :
    simplicialGeometricWeakEquivalences
      (nerveMap (necklaceRightProjection intervalShape.{u} Δ[1] v₀ v₁)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection _ _ _ _
    isWeaklyContractible_nerve_intervalShape

-- The base is weakly contractible, so the Grothendieck model is weakly contractible.
example : IsWeaklyContractible (nerve (NecklaceRightMapping intervalShape.{u} Δ[1] v₀ v₁)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    simplicialGeometricWeakEquivalences_edge).2
    (isWeaklyContractible_nerve_categoryOfSimplices_of_rlp _ rlp_terminal_from_edge)

-- For the edge shape, Lemma 6.12(b) holds once the hypothesis is supplied.
example (h : ∀ n : ℕ, IsWeaklyContractible (nerve (ShapedOver edgeShape.{u}
      (rightMappingInterval n)))) :
    simplicialGeometricWeakEquivalences
      (nerveMap (necklaceRightProjection edgeShape.{u} Δ[1] v₀ v₁)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection _ _ _ _ h

end Edge

/-! ### Lemma 6.12(b) for the interval shapes over any base -/

example (S : SSet.{u}) (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (nerveMap (necklaceRightProjection intervalShape.{u} S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection _ _ _ _
    isWeaklyContractible_nerve_intervalShape

/-! ### Projections of Grothendieck constructions -/

-- The constant functor at a weakly contractible category: the projection `J × [1] ⥤ J`.
example (J : Type u) [Category.{u} J] :
    simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.forget
      ((Functor.const J).obj (Cat.of (ULift.{u} (Fin 2)))))) := by
  have h : IsWeaklyContractible (nerve (ULift.{u} (Fin 2))) :=
    isWeaklyContractible_nerve_of_zigzag_const ⟨1⟩
      (Zigzag.of_hom { app := fun x ↦ homOfLE (ULift.up_le.mpr (Fin.le_last x.down)) })
  exact simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget _ fun _ ↦ h

/-! ### The contractibility of `Qⁿ` -/

example (n : ℕ) :
    IsWeaklyContractible (Quasicategories.RightMappingComparison.realizedHom
      coherentRealization.{u} coherentRealizationObjectsIso
      (rightMappingInterval.{u} n).src (rightMappingInterval n).tgt) :=
  isWeaklyContractible_realizedHom_rightMappingInterval n

end
end NecklaceRightMappingTests
