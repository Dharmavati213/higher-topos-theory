import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CocartesianEdges

/-! CoCartesian edges and HTT Proposition 2.4.1.8 on concrete witnesses. Run with `lake env lean -DwarningAsError=true Examples/CocartesianEdges.lean` after building
the Book.

Over a point, an edge of a quasicategory is Cartesian exactly when it is an equivalence, and dually
coCartesian exactly when it is an equivalence. So no edge over a point separates the two notions:
the edge `0 ⟶ 1` of `Δ[1] ⟶ Δ[0]` is neither (see `Examples/CartesianOvercategories.lean`).

The separating witness is the nerve of the functor `F : WalkingCospan ⥤ Fin 2` sending
`left` and `right` to `0` and `one` to `1`. Its nerve map `p` is a left fibration (HTT
Proposition 2.1.1.3), so every edge is `p`-coCartesian. The edge `inl : left ⟶ one` is not
`p`-Cartesian: the edge `inr : right ⟶ one` has the same target and the same image, so a Cartesian
`inl` would give a 2-simplex with edges `right ⟶ left ⟶ one`, and there is no arrow
`right ⟶ left`. In the opposite, the same edge is Cartesian but not coCartesian for `pᵒᵖ`, and
Proposition 2.4.1.8 then yields a prism over `pᵒᵖ` with no filler. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty HigherToposTheory SSet
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace CocartesianEdgesTests

noncomputable section

/-! ### The identity of `Δ[1]` -/

local instance : InnerFibration (𝟙 (Δ[1] : SSet.{u})) :=
  ⟨innerFibrations.of_isIso _⟩

-- The edge `0 ⟶ 1` of `Δ[1]` is coCartesian over the identity, which is an isomorphism.
theorem isPCocartesianEdge_id : IsPCocartesianEdge (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) :=
  isCartesianEdge_of_isIso _ _

-- Proposition 2.4.1.8, "only if": every prism carrying `{0} × Δ¹` to `0 ⟶ 1` has a filler.
example (n : ℕ) {f : (initialPrism (n + 1) : SSet.{u}) ⟶ Δ[1]} {g : Δ[n + 1] ⊗ Δ[1] ⟶ Δ[1]}
    (sq : CommSq f (initialPrism (n + 1)).ι (𝟙 _) g)
    (hf : initialPrismVerticalEdge n ≫ f = 𝟙 _) : sq.HasLift :=
  (isPCocartesianEdge_iff_hasLift_initialPrism _ _).1 isPCocartesianEdge_id n sq hf

/-! ### A coCartesian edge that is not Cartesian, and the reverse -/

private abbrev zeroToOne : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The functor `left ↦ 0`, `right ↦ 0`, `one ↦ 1`. -/
private abbrev F : WalkingCospan ⥤ Fin 2 := cospan zeroToOne zeroToOne

private abbrev p : nerve WalkingCospan ⟶ nerve (Fin 2) := nerveMap F

local instance : InnerFibration p := innerFibration_nerveMap F

/-- The edge of the nerve given by an arrow. -/
private def edgeOf {a b : WalkingCospan} (f : a ⟶ b) : (Δ[1] : SSet.{0}) ⟶ nerve WalkingCospan :=
  SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

/-- Maps from a standard simplex into the nerve of a thin category agree if they agree on
vertices. -/
private theorem hom_ext_nerve {C : Type} [SmallCategory C] [Quiver.IsThin C] {k : ℕ}
    {f g : (Δ[k] : SSet.{0}) ⟶ nerve C}
    (h : ∀ i, (show ComposableArrows C k from SSet.yonedaEquiv f).obj i =
      (show ComposableArrows C k from SSet.yonedaEquiv g).obj i) : f = g :=
  SSet.yonedaEquiv.injective (nerve.ext_of_isThin (funext h))

/-- There is no arrow `right ⟶ left`. -/
private theorem noArrow {a b : WalkingCospan} (f : a ⟶ b) (ha : a = WalkingCospan.right)
    (hb : b = WalkingCospan.left) : False := by
  have f' : WidePullbackShape.Hom a b := f
  cases f' with
  | id => exact absurd (ha.symm.trans hb) (by intro h; cases h)
  | term j => exact absurd hb (by intro h; cases h)

private theorem not_one_le_zero {a b : Fin 2} (f : a ⟶ b) (ha : a = 1) (hb : b = 0) : False :=
  absurd (ha ▸ hb ▸ leOfHom f) (by decide)

-- `F` is cofibered in groupoids: arrows of `Fin 2` lift from a given source, and the hom-set
-- comparisons are bijective.
theorem cofiberedInGroupoids_F : CofiberedInGroupoids F := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨⟨⟩⟩) y f <;> fin_cases y
    · exact (not_one_le_zero f rfl rfl).elim
    · exact ⟨WalkingCospan.one, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.left, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.one, WalkingCospan.Hom.inl, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.right, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.one, WalkingCospan.Hom.inr, rfl, Subsingleton.elim _ _⟩
  · intro x y f z
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩
    rintro ⟨⟨a, b⟩, -⟩
    have f' : WidePullbackShape.Hom x y := f
    cases f' with
    | id => exact ⟨a, Subsingleton.elim _ _⟩
    | term j =>
      rcases z with _ | j'
      · exact ⟨𝟙 _, Subsingleton.elim _ _⟩
      · rcases j' with _ | _ <;> exact absurd (leOfHom b) (by simp)

-- By HTT Proposition 2.1.1.3 the nerve map is a left fibration.
theorem isLeftFibration_p : IsLeftFibration p :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap F).1 cofiberedInGroupoids_F

-- Every edge of a left fibration is coCartesian, in particular `inl : left ⟶ one`.
theorem isPCocartesianEdge_inl : IsPCocartesianEdge p (edgeOf WalkingCospan.Hom.inl) :=
  (isPCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 isLeftFibration_p) _)

-- The edge `inl` is not Cartesian: `inr` has the same target and image, and there is no arrow
-- `right ⟶ left`.
theorem not_isPCartesianEdge_inl : ¬ IsPCartesianEdge p (edgeOf WalkingCospan.Hom.inl) := by
  intro h
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ edgeOf WalkingCospan.Hom.inl =
      stdSimplex.δ 0 ≫ edgeOf WalkingCospan.Hom.inr := by
    apply hom_ext_nerve
    intro i
    fin_cases i
    rfl
  have hbase : edgeOf WalkingCospan.Hom.inl ≫ p = edgeOf WalkingCospan.Hom.inr ≫ p := by
    apply hom_ext_nerve
    intro i
    fin_cases i <;> rfl
  obtain ⟨t, ht₀, ht₁, -⟩ := exists_triangle_of_isCartesianEdge p h htgt hbase
  let x : ComposableArrows WalkingCospan 2 := SSet.yonedaEquiv t
  have h₁ : x.obj 1 = WalkingCospan.left := by
    have := congrArg
      (fun m ↦ (show ComposableArrows WalkingCospan 1 from SSet.yonedaEquiv m).obj 0) ht₀
    simp only [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this
  have h₀ : x.obj 0 = WalkingCospan.right := by
    have := congrArg
      (fun m ↦ (show ComposableArrows WalkingCospan 1 from SSet.yonedaEquiv m).obj 0) ht₁
    simp only [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this
  exact noArrow (x.map' 0 1) h₀ h₁

-- Proposition 2.4.1.8, "only if", for the coCartesian edge `inl`.
example (n : ℕ) {f : (initialPrism (n + 1) : SSet.{0}) ⟶ nerve WalkingCospan}
    {g : Δ[n + 1] ⊗ Δ[1] ⟶ nerve (Fin 2)} (sq : CommSq f (initialPrism (n + 1)).ι p g)
    (hf : initialPrismVerticalEdge n ≫ f = edgeOf WalkingCospan.Hom.inl) : sq.HasLift :=
  (isPCocartesianEdge_iff_hasLift_initialPrism _ _).1 isPCocartesianEdge_inl n sq hf

/-! In the opposite, `inl` is Cartesian but not coCartesian. -/

local instance : InnerFibration (opFunctor.map p) :=
  (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      ((innerFibration_iff p).1 inferInstance))

-- The source's definition: `inl` is coCartesian for `p`, so its opposite is `pᵒᵖ`-Cartesian.
theorem isPCartesianEdge_op_inl :
    IsPCartesianEdge (opFunctor.map p) (opEdgeMap (edgeOf WalkingCospan.Hom.inl)) :=
  isPCocartesianEdge_inl

theorem not_isPCocartesianEdge_op_inl :
    ¬ IsPCocartesianEdge (opFunctor.map p) (opEdgeMap (edgeOf WalkingCospan.Hom.inl)) :=
  fun h ↦ not_isPCartesianEdge_inl ((isCartesianEdge_iff_isCocartesianEdge_op _ _).2 h)

-- Proposition 2.4.1.8, "if": some prism over `pᵒᵖ` carrying `{0} × Δ¹` to the opposite of `inl`
-- has no filler.
theorem not_forall_hasLift_initialPrism_op_inl :
    ¬ ∀ (n : ℕ) {f : (initialPrism (n + 1) : SSet.{0}) ⟶ (nerve WalkingCospan).op}
        {g : Δ[n + 1] ⊗ Δ[1] ⟶ (nerve (Fin 2)).op}
        (sq : CommSq f (initialPrism (n + 1)).ι (opFunctor.map p) g),
        initialPrismVerticalEdge n ≫ f = opEdgeMap (edgeOf WalkingCospan.Hom.inl) →
          sq.HasLift :=
  fun H ↦ not_isPCocartesianEdge_op_inl ((isPCocartesianEdge_iff_hasLift_initialPrism _ _).2 H)

-- The nerve map is a coCartesian fibration, with `inl` as the coCartesian lift of `0 ⟶ 1` at
-- `left`.
example : IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared p).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 isLeftFibration_p))

/-! ### Proposition 2.4.3.2 with the Book coCartesian edges -/

-- The source-form statement of HTT Proposition 2.4.3.2 (2) is the statement for the Book
-- predicate, which unfolds to Cartesian edges of the opposite.
example {K C D : SSet.{u}} {q : C ⟶ D} (hq : IsCocartesianFibration q) (r : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory r) :
    IsCocartesianEdge (simplicialOvercategoryPostcomp r q) f ↔
      IsCocartesianEdge q (f ≫ simplicialOvercategoryProjection r) :=
  hq.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff r f

end

end CocartesianEdgesTests
