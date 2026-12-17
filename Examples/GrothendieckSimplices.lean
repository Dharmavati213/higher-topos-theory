import HigherToposTheory.Chapter4.GrothendieckSimplices

/-!
Examples for the category of simplices of a diagram, its comparison functor to
the category of simplices of the vertex of a cocone, and the zigzag `N(𝒜) ⟵ N(El F) ⟶ Z`.
Run with `lake env lean -DwarningAsError=true Examples/GrothendieckSimplices.lean` after building
the Book.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace GrothendieckSimplicesTests
noncomputable section

/-! ### The API on a general cocone -/

section General

variable {𝒜 : Type u} [Category.{u} 𝒜] {F : 𝒜 ⥤ SSet.{u}} {Z : SSet.{u}}
  (ι : F ⟶ (Functor.const 𝒜).obj Z) {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ Z)

example : categoryOfSimplicesFunctor.{u}.obj Z = Cat.of (CategoryOfSimplices Z) := rfl

-- The functor `K ↦ Δ/K` lifts `K ↦ N(Δ/K)` along the nerve.
example : categoryOfSimplicesFunctor.{u} ⋙ nerveFunctor = categoryOfSimplicesNerve :=
  categoryOfSimplicesFunctor_comp_nerveFunctor

example (a : 𝒜) (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) :
    (diagramSimplicesForget F).obj (DiagramSimplices.mk a x) = a :=
  rfl

example (a : 𝒜) (x : (Δ[n] : SSet.{u}) ⟶ F.obj a) :
    (diagramSimplicesComparison ι).obj (DiagramSimplices.mk a x) =
      CategoryOfSimplices.mk (x ≫ ι.app a) :=
  rfl

-- The comparison functor keeps the maps of standard simplices.
example {X Y : DiagramSimplices F} (g : X ⟶ Y) :
    ((diagramSimplicesComparison ι).map g).hom.left = DiagramSimplices.homLeft g :=
  rfl

-- Restriction to the strict fibre precomposes with the structure map.
example (X : StructuredArrow (CategoryOfSimplices.mk z) (diagramSimplicesComparison ι)) :
    ((comparisonFiberRestriction ι z).obj X).val.1 = X.hom.hom.left ≫ X.right.simplex :=
  rfl

-- The inclusion of the strict fibre uses the identity of `z`.
example (e : ComparisonFiber ι z) :
    ((comparisonFiberInclusion ι z).obj e).hom.hom.left = 𝟙 _ :=
  rfl

example : comparisonFiberInclusion ι z ⊣ comparisonFiberRestriction ι z :=
  comparisonFiberAdjunction ι z

-- The strict fibre is equivalent to Mathlib's strict fibre.
example : (comparisonFiberToFiber ι z).IsEquivalence := inferInstance

example (h : ∀ w : CategoryOfSimplices Z,
      IsWeaklyContractible (nerve ((diagramSimplicesComparison ι).Fiber w))) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesComparison ι)) :=
  simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison_of_fiber ι h

example {Z' : SSet.{u}} (g : Z ⟶ Z') :
    diagramSimplicesLastVertex (ι ≫ (Functor.const 𝒜).map g) =
      diagramSimplicesLastVertex ι ≫ g :=
  diagramSimplicesLastVertex_comp_const_map ι g

example {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F) :
    nerveMap (diagramSimplicesMap α) ≫ diagramSimplicesLastVertex ι =
      diagramSimplicesLastVertex (α ≫ ι) :=
  nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex ι α

section ZigzagIso

variable (hF : ∀ a, IsWeaklyContractible (F.obj a))
  (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z), IsWeaklyContractible (nerve (ComparisonFiber ι z)))

-- The zigzag isomorphism is natural in the vertex of the cocone.
example {Z' : SSet.{u}} (g : Z ⟶ Z')
    (h' : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z'),
      IsWeaklyContractible (nerve (ComparisonFiber (ι ≫ (Functor.const 𝒜).map g) z))) :
    (diagramSimplicesZigzagIso ι hF h).hom ≫ toKanHomotopyCategory.map g =
      (diagramSimplicesZigzagIso (ι ≫ (Functor.const 𝒜).map g) hF h').hom :=
  diagramSimplicesZigzagIso_hom_comp_toKanHomotopyCategory_map ι g hF h h'

-- Restricting the cocone along a map of diagrams does not change the zigzag isomorphism.
example {F' : 𝒜 ⥤ SSet.{u}} (α : F' ⟶ F) (hF' : ∀ a, IsWeaklyContractible (F'.obj a))
    (h' : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ Z),
      IsWeaklyContractible (nerve (ComparisonFiber (α ≫ ι) z))) :
    diagramSimplicesZigzagIso (α ≫ ι) hF' h' = diagramSimplicesZigzagIso ι hF h :=
  diagramSimplicesZigzagIso_comp ι α hF h hF' h'

end ZigzagIso

end General

/-! ### Diagrams over a category with a terminal object -/

section Terminal

variable {𝒜 : Type u} [Category.{u} 𝒜] {t : 𝒜} (ht : IsTerminal t) (F : 𝒜 ⥤ SSet.{u})

/-- The cocone of `F` with vertex `F(t)` at a terminal object `t`. -/
def terminalCocone : F ⟶ (Functor.const 𝒜).obj (F.obj t) where
  app a := F.map (ht.from a)
  naturality a b f := by
    rw [← F.map_comp, ht.hom_ext (f ≫ ht.from b) (ht.from a)]
    simp

/-- Over a terminal object, `(t, z)` is terminal in the strict fibre over `z`. -/
def isTerminalComparisonFiber {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ F.obj t) :
    IsTerminal ((comparisonFiberFunctor (terminalCocone ht F) z).elementsMk t
      ⟨z, by simp [terminalCocone]⟩) :=
  IsTerminal.ofUniqueHom (fun e ↦ ⟨ht.from e.obj, Subtype.ext e.val.2⟩)
    (fun _ _ ↦ Functor.Elements.Hom.ext (ht.hom_ext _ _))

/-- Every strict fibre is weakly contractible for the cocone at a terminal object. -/
theorem isWeaklyContractible_comparisonFiber {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ F.obj t) :
    IsWeaklyContractible (nerve (ComparisonFiber (terminalCocone ht F) z)) :=
  isWeaklyContractible_nerve_of_isTerminal (isTerminalComparisonFiber ht F z)

end Terminal

/-! ### A two-object diagram: the vertex `Δ[0] ⟶ Δ[1]` -/

/-- The diagram `Δ[0] ⟶ Δ[1]` picking the vertex `0`, indexed by the poset `0 < 1`. -/
abbrev vertexDiagram : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))

theorem isWeaklyContractible_vertexDiagram (a : Fin 2) :
    IsWeaklyContractible (vertexDiagram.obj a) := by
  fin_cases a
  · exact isWeaklyContractible_stdSimplex _
  · exact isWeaklyContractible_stdSimplex _

-- The cocone with vertex `Δ[1]` has weakly contractible strict fibres, so the zigzag
-- `N(0 < 1) ⟵ N(El F) ⟶ Δ[1]` consists of weak homotopy equivalences.
example :
    simplicialGeometricWeakEquivalences
        (nerveMap (Grothendieck.forget (vertexDiagram ⋙ categoryOfSimplicesFunctor))) ∧
      simplicialGeometricWeakEquivalences
        (diagramSimplicesLastVertex (terminalCocone isTerminalTop vertexDiagram)) :=
  simplicialGeometricWeakEquivalences_diagramSimplices_zigzag _
    isWeaklyContractible_vertexDiagram
    fun _ z ↦ isWeaklyContractible_comparisonFiber isTerminalTop vertexDiagram z

example : (vertexDiagram.obj ⊤ : SSet.{0}) = Δ[1] := rfl

example :
    toKanHomotopyCategory.obj (nerve (Fin 2)) ≅ toKanHomotopyCategory.obj (vertexDiagram.obj ⊤) :=
  diagramSimplicesZigzagIso (terminalCocone isTerminalTop vertexDiagram)
    isWeaklyContractible_vertexDiagram
    fun _ z ↦ isWeaklyContractible_comparisonFiber isTerminalTop vertexDiagram z

/-! ### The strict fibre is not the full subcategory of objects over `z`

The strict fibre is not the full subcategory of objects over `z`: its maps must have identity
simplex component. Over the point, with `F = Z = Δ[0]` and the identity cocone, the degenerate
edge of `Δ[0]` has a non-identity endomorphism in `Δ/Δ[0]`, while its strict fibre has a single
morphism. -/

/-- The constant diagram at `Δ[0]` over the point. -/
abbrev pointDiagram : Discrete PUnit.{1} ⥤ SSet.{0} :=
  (Functor.const _).obj Δ[0]

/-- The degenerate edge of `Δ[0]`. -/
abbrev degenerateEdge : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.map (SimplexCategory.σ 0)

/-- The endomorphism of the degenerate edge in `Δ/Δ[0]` collapsing `Δ[1]` onto its vertex `0`. -/
abbrev collapse :
    CategoryOfSimplices.mk degenerateEdge ⟶ CategoryOfSimplices.mk degenerateEdge :=
  CategoryOfSimplices.homMk (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

example : collapse ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun φ ↦ (stdSimplex.fullyFaithful.preimage φ.hom.left).toOrderHom 1) h
  simp at h'

example (e : ComparisonFiber (𝟙 pointDiagram) degenerateEdge) : Subsingleton (e ⟶ e) :=
  ⟨fun _ _ ↦ Functor.Elements.Hom.ext (Subsingleton.elim _ _)⟩

/-! ### Restriction exists where forward lifts do not

Let `P` be the poset with `a < b` and `a < c`, and let `p : P ⟶ [1]` send `a` and `b` to `0` and
`c` to `1`. The cocone over the point given by `N(P) ⟶ N([1]) ≅ Δ[1]` has no forward lift: the
vertex `b` lies over the vertex `0`, but no edge of `N(P)` over the nondegenerate edge of `Δ[1]`
starts at `b`. Restriction along the vertex `0` still sends the edge `a ⟶ c` to the vertex `a`, and
the coreflection `comparisonFiberAdjunction` exists for this cocone. -/

namespace ForwardLifts

/-- The poset with `a < b` and `a < c`. -/
inductive VeePoset
  | a
  | b
  | c
  deriving DecidableEq

instance : PartialOrder VeePoset where
  le x y := x = y ∨ x = VeePoset.a
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;> simp
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl <;> rcases hyx with h | h <;> simp_all

theorem not_b_le_c : ¬ VeePoset.b ≤ VeePoset.c := by
  rintro (h | h) <;> cases h

/-- The projection sending `a` and `b` to `0` and `c` to `1`. -/
def veeProjection (x : VeePoset) : ULift.{0} (Fin 2) :=
  match x with
  | VeePoset.a => ULift.up 0
  | VeePoset.b => ULift.up 0
  | VeePoset.c => ULift.up 1

theorem veeProjection_monotone : Monotone veeProjection := by
  rintro x y (rfl | rfl)
  · exact le_rfl
  · cases y <;> decide

/-- Only `c` is sent to `1`. -/
theorem eq_c_of_veeProjection (x : VeePoset) (h : (veeProjection x).down = 1) : x = VeePoset.c := by
  cases x <;> simp_all [veeProjection]

/-- The diagram over the point with value `N(P)`. -/
abbrev veeDiagram : Discrete PUnit.{1} ⥤ SSet.{0} :=
  (Functor.const _).obj (nerve VeePoset)

/-- The map `N(P) ⟶ N([1]) ≅ Δ[1]` induced by the projection. -/
def veeMap : nerve VeePoset ⟶ Δ[1] :=
  nerveMap veeProjection_monotone.functor ≫ (stdSimplex.isoNerve 1).inv

/-- The cocone with vertex `Δ[1]` over the diagram at `N(P)`. -/
abbrev veeCocone : veeDiagram ⟶ (Functor.const _).obj (Δ[1] : SSet.{0}) :=
  (Functor.const _).map veeMap

/-- The vertex `0` of `Δ[1]`. -/
abbrev vertexZero : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.δ 1)

/-- No edge `y` of `N(P)` lies over the nondegenerate edge of `Δ[1]` and starts at `b`, so the
object `b` over the vertex `0` has no forward lift along the inclusion of that vertex. -/
theorem no_forward_lift (y : (Δ[1] : SSet.{0}) ⟶ nerve VeePoset) (hy : y ≫ veeMap = 𝟙 _)
    (hb : vertexZero ≫ y = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ VeePoset.b)) :
    False := by
  set s : ComposableArrows VeePoset 1 := SSet.yonedaEquiv y
  have h0 : s.obj 0 = VeePoset.b := by
    have := congrArg (fun φ ↦ (SSet.yonedaEquiv φ : ComposableArrows VeePoset 0).obj 0) hb
    simp only [← SSet.yonedaEquiv_naturality] at this
    exact this
  have h1 : s.obj 1 = VeePoset.c := by
    have := congrArg (fun φ ↦ (SSet.yonedaEquiv φ : (Δ[1] : SSet.{0}) _⦋1⦌) 1) hy
    apply eq_c_of_veeProjection
    simp only [veeMap, SSet.yonedaEquiv_comp, NatTrans.comp_app] at this
    exact this
  have hle : s.obj 0 ≤ s.obj 1 := leOfHom (s.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [h0, h1] at hle
  exact not_b_le_c hle

/-- The edge `a ⟶ c` of `N(P)`. -/
def edgeAC : (Δ[1] : SSet.{0}) ⟶ nerve VeePoset :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (Or.inr rfl : VeePoset.a ≤ VeePoset.c)))

/-- The vertex `a` of `N(P)`. -/
def vertexA : (Δ[0] : SSet.{0}) ⟶ nerve VeePoset :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ VeePoset.a)

theorem edgeAC_comp_veeMap : edgeAC ≫ veeMap = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- The object of the comma category over the vertex `0` given by the edge `a ⟶ c` and the
inclusion of the vertex `0` into its image `Δ[1]`. -/
def commaObj :
    StructuredArrow (CategoryOfSimplices.mk vertexZero) (diagramSimplicesComparison veeCocone) :=
  StructuredArrow.mk (Y := DiagramSimplices.mk (F := veeDiagram) ⟨⟨⟩⟩ edgeAC)
    (CategoryOfSimplices.homMk vertexZero (by
      change vertexZero ≫ edgeAC ≫ veeMap = vertexZero
      rw [edgeAC_comp_veeMap, Category.comp_id]))

/-- Restricting this object along the vertex `0` gives the vertex `a`. -/
theorem restriction_commaObj :
    ((comparisonFiberRestriction veeCocone vertexZero).obj commaObj).val.1 = vertexA := by
  change vertexZero ≫ edgeAC = vertexA
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality]
  exact ComposableArrows.ext₀ rfl

-- The coreflection exists for this cocone, although forward lifts do not.
example : comparisonFiberInclusion veeCocone vertexZero ⊣
    comparisonFiberRestriction veeCocone vertexZero :=
  comparisonFiberAdjunction veeCocone vertexZero

end ForwardLifts

end
end GrothendieckSimplicesTests
