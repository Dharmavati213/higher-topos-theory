/-
`cylinderEdge_fst` and `nonempty_invStruct_cylinderEdge_fst` adapt the degenerate-edge computation
in `isCocartesianEdge_const` (LeanFormalizations/Quasicategories/CocartesianInverseEdges.lean),
`nonempty_invStruct_δ₀` adapts the private two-out-of-three argument
`Edge.CompStruct.invStruct_twoOutOfThree`
(LeanFormalizations/Quasicategories/EquivalenceCoreInnerFibration.lean), the prism corner
identifications in `InvertibleCylinder.exists_relative_triangle` and
`InvertibleCylinder.exists_extension` adapt `exists_extension_preserving_vertex_fillers`
(LeanFormalizations/Quasicategories/PointwiseFirstOuterHorn.lean), the restriction of a coherent
cylinder in `naturallyEquivalent_of_functionSpaceIsoClass_eq` adapts `homotopyOfCoherentCylinder`
(LeanFormalizations/Quasicategories/EdgeTransportKanCriterion.lean), and the vertex extraction in
`isMinimalQuasicategory_nerve` adapts `exists_lift_nerveSubset`
(LeanFormalizations/Quasicategories/PosetNerveSubsets.lean), all at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import all LeanFormalizations.Quasicategories.FirstOuterHornPrismAttachment
import LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn

/-!
# Minimal inner fibrations

HTT §2.3.3, Definition 2.3.3.1 through Proposition 2.3.3.7 (April 9, 2017, printed pp. 101–103,
[PDF pp. 119–121](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=119)).

## Homotopy relative to a simplicial subset over a base

The source gives two descriptions of when two fillers `f, f' : B ⟶ X` of a square over an inner
fibration `p : X ⟶ S` are homotopic relative to `A` over `S`. We formalize the explicit one:
`IsHomotopicRelOver p i u v f f'` asks for a cylinder `F : B ⊗ Δ¹ ⟶ X` from `f` to `f'` with
`p ∘ F = v ∘ pr_B`, constant with value `u` along `i`, and with each vertex edge an equivalence
of the fiber `X_{v(b)}`. The fiber is the simplicial subset `vertexFiberSubcomplex p s` of
simplices over a degeneracy of `s`, and `IsFiberEquivalence p e` asks for inverse data inside it.
Over a terminal base this is an equivalence of `X` (`isFiberEquivalence_iff_of_isTerminal`), and
over a standard simplex every equivalence of `X` already lies in a fiber
(`isFiberEquivalence_iff_of_stdSimplex`). The description as an equivalence in the fiber of
`X^B ⟶ X^A ×_{S^A} S^B` is not formalized or compared here. The relation is reflexive
(`IsHomotopicRelOver.refl`), and over the point an invertible edge makes its endpoints homotopic
relative to `∂Δ⁰ = ∅` (`isHomotopicRelOver_const_of_invStruct`).

## Definitions and remarks

`IsMinimalInnerFibration p` is Definition 2.3.3.1, and `IsMinimalQuasicategory C` asks that
`C ⟶ ⊤_` be minimal. Remark 2.3.3.3 is `quasicategory_of_innerFibration_stdSimplex` and
`isMinimalInnerFibration_iff_isMinimalQuasicategory`: over `Δⁿ` a cylinder whose vertex edges are
invertible automatically lies over the projection (`isHomotopicRelOver_stdSimplex_iff`).
Remark 2.3.3.4 is `IsMinimalInnerFibration.of_isPullback` for any pullback square and
`isMinimalInnerFibration_iff_forall_stdSimplex`.

## Functors naturally equivalent to the identity

`NaturallyEquivalent f g` asks for a cylinder `C ⊗ Δ¹ ⟶ D` from `f` to `g` whose vertex edges are
invertible; into an ∞-category it is symmetric (`NaturallyEquivalent.symm`). Lemma 2.3.3.5
(`IsMinimalQuasicategory.mono_of_naturallyEquivalent`) and Lemma 2.3.3.6
(`IsMinimalQuasicategory.isIso_of_naturallyEquivalent`) follow the inductions of the source. The
horn extensions used there (Proposition 2.4.1.8 for equivalences) come from the shared first outer
horn prisms and are public in the namespace `InvertibleCylinder`, for cylinders `B ⊗ Δ¹ ⟶ C`
into an ∞-category whose vertex edges are invertible: `InvertibleCylinder.exists_triangle` fills
`Λ²₀ × B`, `InvertibleCylinder.exists_relative_triangle` fills `Λ²₀ × Δⁿ ∪ Δ² × ∂Δⁿ` and
`InvertibleCylinder.exists_extension` fills `{0} × Δⁿ ∪ Δ¹ × ∂Δⁿ`.
`InvertibleCylinder.exists_relHomotopy_of_common_source` turns two such cylinders over `Δⁿ` with a
common source and a common restriction to `∂Δⁿ` into a homotopy relative to `∂Δⁿ` between their
ends, and in a minimal ∞-category `IsMinimalQuasicategory.eq_of_common_source` concludes that the
ends are equal. The source works with a homotopy from
the identity and also fills `Λ²₂` and extends from the terminal end of a cylinder. We reverse the
natural equivalence first (`NaturallyEquivalent.symm`), and in Lemma 2.3.3.6 also use a coherent
triangle between it and its reverse, so only the first outer horn prisms are needed.

Proposition 2.3.3.7 is proved for maps with an inverse up to natural equivalence
(`IsMinimalQuasicategory.isIso_of_naturallyEquivalent_comp`) and for the shared test
`SSet.categoricalEquivalences` (`IsMinimalQuasicategory.isIso_of_categoricalEquivalences`). The
printed hypothesis is a categorical equivalence in the sense of Definition 1.1.5.14. Every map in
the shared test is one (`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`), but
the printed case needs the converse, from Definition 1.1.5.14 to the shared test, which is open
(see the ledger row for 2.2.5.8).

## Examples

The nerve of a partial order is minimal (`isMinimalQuasicategory_nerve`), and so is `Δⁿ`
(`isMinimalQuasicategory_stdSimplex`). The two vertices of the nerve of the walking isomorphism
are distinct (`coherentIso_x₀_ne_x₁`) but homotopic relative to `∂Δ⁰`
(`isHomotopicRelOver_coherentIso`), so it is not minimal
(`not_isMinimalQuasicategory_coherentIso`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X S : SSet.{u}}

/-- The fiber of `p : X ⟶ S` over a vertex `s`, as the simplicial subset of `X` whose simplices
lie over a degeneracy of `s`. -/
def vertexFiberSubcomplex (p : X ⟶ S) (s : S _⦋0⦌) : X.Subcomplex :=
  (Subcomplex.ofSimplex s).preimage p

/-- An edge `e` of `X` is an equivalence in a fiber of `p : X ⟶ S`: it lies in the fiber
`X_s` over some vertex `s` and admits inverse data there. -/
def IsFiberEquivalence (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  ∃ (s : S _⦋0⦌) (he : e ∈ (vertexFiberSubcomplex p s).obj (op ⦋1⦌)),
    Nonempty (Edge.mk' (X := (vertexFiberSubcomplex p s : SSet.{u})) ⟨e, he⟩).InvStruct

/-- The edge `F|{b} × Δ¹` of a cylinder `F : B ⊗ Δ¹ ⟶ X` at a vertex `b` of `B`. -/
def cylinderEdge {B : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) (b : B _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const b) (𝟙 _) ≫ F)

/-- `f, f' : B ⟶ X` are homotopic relative to `A` over `S`, for a square
`u : A ⟶ X`, `v : B ⟶ S`, `i : A ⟶ B` and `p : X ⟶ S` (HTT §2.3.3, before Definition 2.3.3.1):
there is a cylinder `F : B ⊗ Δ¹ ⟶ X` from `f` to `f'` lying over `v`, constant along `i` with
value `u`, whose edge at each vertex `b` is an equivalence of the fiber of `p` over `v(b)`.
The conditions on `F` force `f` and `f'` to fill the square. -/
def IsHomotopicRelOver {A B : SSet.{u}} (p : X ⟶ S) (i : A ⟶ B) (u : A ⟶ X) (v : B ⟶ S)
    (f f' : B ⟶ X) : Prop :=
  ∃ F : B ⊗ Δ[1] ⟶ X, ι₀ ≫ F = f ∧ ι₁ ≫ F = f' ∧ F ≫ p = fst _ _ ≫ v ∧
    (i ▷ Δ[1]) ≫ F = fst _ _ ≫ u ∧ ∀ b : B _⦋0⦌, IsFiberEquivalence p (cylinderEdge F b)

/-- HTT Definition 2.3.3.1. An inner fibration `p : X ⟶ S` is minimal if two simplices
`σ, σ' : Δⁿ ⟶ X` that are homotopic relative to `∂Δⁿ` over `S` are equal. -/
def IsMinimalInnerFibration (p : X ⟶ S) : Prop :=
  InnerFibration p ∧ ∀ (n : ℕ) (σ σ' : Δ[n] ⟶ X),
    IsHomotopicRelOver p (boundary n).ι ((boundary n).ι ≫ σ) (σ ≫ p) σ σ' → σ = σ'

/-- HTT Definition 2.3.3.1. An ∞-category is minimal if its map to the terminal simplicial set is
a minimal inner fibration. -/
def IsMinimalQuasicategory (C : SSet.{u}) : Prop :=
  IsMinimalInnerFibration (terminal.from C)

/-- A natural equivalence from `f` to `g`: a cylinder `h : C ⊗ Δ¹ ⟶ D` from `f` to `g` whose
edge at every vertex of `C` is an equivalence of `D`. -/
def NaturallyEquivalent {C D : SSet.{u}} (f g : C ⟶ D) : Prop :=
  ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = f ∧ ι₁ ≫ h = g ∧
    ∀ c : C _⦋0⦌, Nonempty (Edge.mk' (cylinderEdge h c)).InvStruct

/-! ### Fiber equivalences -/

private theorem nonempty_invStruct_subcomplex_iff (A : X.Subcomplex) (e : X _⦋1⦌)
    (he : e ∈ A.obj _) :
    Nonempty (Edge.mk' (X := (A : SSet.{u})) ⟨e, he⟩).InvStruct ↔
      ∃ I : (Edge.mk' e).InvStruct, I.inv.edge ∈ A.obj _ ∧ I.homInvId.simplex ∈ A.obj _ ∧
        I.invHomId.simplex ∈ A.obj _ := by
  constructor
  · rintro ⟨I⟩
    exact ⟨(I.map A.ι).ofEq rfl, I.inv.edge.2, I.homInvId.simplex.2, I.invHomId.simplex.2⟩
  · rintro ⟨I, h₁, h₂, h₃⟩
    let I' : ((Edge.mk' e).toSubcomplex A he).InvStruct :=
      { inv := I.inv.toSubcomplex A h₁
        homInvId := (I.homInvId.toSubcomplex A h₂).ofEq rfl rfl rfl
        invHomId := (I.invHomId.toSubcomplex A h₃).ofEq rfl rfl rfl }
    exact ⟨I'.ofEq rfl⟩

/-- A simplex lies in the fiber over `s` when its image is the degenerate simplex at `s`. -/
theorem mem_vertexFiberSubcomplex_iff (p : X ⟶ S) (s : S _⦋0⦌) {k : ℕ} (x : X _⦋k⦌) :
    x ∈ (vertexFiberSubcomplex p s).obj (op ⦋k⦌) ↔
      p.app _ x = S.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op s := by
  change p.app _ x ∈ (Subcomplex.ofSimplex s).obj _ ↔ _
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
    exact hf.symm
  · intro h
    exact ⟨_, h.symm⟩

/-- A map `φ : Y ⟶ X` lies over the vertex `s` exactly when its range is in the fiber over `s`. -/
theorem range_le_vertexFiberSubcomplex_iff (p : X ⟶ S) (s : S _⦋0⦌) {Y : SSet.{u}}
    (φ : Y ⟶ X) :
    Subcomplex.range φ ≤ vertexFiberSubcomplex p s ↔ φ ≫ p = SSet.const s := by
  constructor
  · intro h
    ext ⟨k⟩ y
    induction k using SimplexCategory.rec with | _ k => ?_
    have hy : φ.app _ y ∈ (vertexFiberSubcomplex p s).obj (op ⦋k⦌) := h _ ⟨y, rfl⟩
    rw [mem_vertexFiberSubcomplex_iff] at hy
    exact hy
  · rintro h ⟨k⟩ _ ⟨y, rfl⟩
    induction k using SimplexCategory.rec with | _ k => ?_
    rw [mem_vertexFiberSubcomplex_iff]
    exact ConcreteCategory.congr_hom (congr_app h _) y

/-- An edge is a fiber equivalence exactly when it is the image of an edge with inverse data
under a map into a single fiber. -/
theorem isFiberEquivalence_iff_exists_map (p : X ⟶ S) (e : X _⦋1⦌) :
    IsFiberEquivalence p e ↔ ∃ (Y : SSet.{u}) (φ : Y ⟶ X) (s : S _⦋0⦌) (y : Y _⦋1⦌),
      φ ≫ p = SSet.const s ∧ φ.app _ y = e ∧ Nonempty (Edge.mk' y).InvStruct := by
  constructor
  · rintro ⟨s, he, hI⟩
    refine ⟨_, (vertexFiberSubcomplex p s).ι, s, _, ?_, rfl, hI⟩
    rw [← range_le_vertexFiberSubcomplex_iff]
    rintro _ _ ⟨x, rfl⟩
    exact x.2
  · rintro ⟨Y, φ, s, y, hφ, rfl, ⟨I⟩⟩
    have hle := (range_le_vertexFiberSubcomplex_iff p s φ).2 hφ
    refine ⟨s, hle _ ⟨y, rfl⟩, ⟨(I.map (Subcomplex.lift φ hle)).ofEq rfl⟩⟩

/-- A fiber equivalence is an equivalence of the total simplicial set. -/
theorem IsFiberEquivalence.nonempty_invStruct {p : X ⟶ S} {e : X _⦋1⦌}
    (h : IsFiberEquivalence p e) : Nonempty (Edge.mk' e).InvStruct := by
  obtain ⟨Y, φ, s, y, -, rfl, ⟨I⟩⟩ := (isFiberEquivalence_iff_exists_map p e).1 h
  exact ⟨(I.map φ).ofEq rfl⟩

/-- Over a terminal simplicial set every equivalence of `X` is a fiber equivalence. -/
theorem isFiberEquivalence_iff_of_isTerminal (p : X ⟶ S) (hS : IsTerminal S) (e : X _⦋1⦌) :
    IsFiberEquivalence p e ↔ Nonempty (Edge.mk' e).InvStruct :=
  ⟨IsFiberEquivalence.nonempty_invStruct, fun h ↦ (isFiberEquivalence_iff_exists_map p e).2
    ⟨X, 𝟙 X, p.app _ (X.δ 1 e), e, hS.hom_ext _ _, rfl, h⟩⟩

/-- A map over a map of bases carries fiber equivalences to fiber equivalences. -/
theorem IsFiberEquivalence.map {X' T : SSet.{u}} {p' : X' ⟶ T} {p : X ⟶ S} {g' : X' ⟶ X}
    {g : T ⟶ S} (w : g' ≫ p = p' ≫ g) {e : X' _⦋1⦌} (h : IsFiberEquivalence p' e) :
    IsFiberEquivalence p (g'.app _ e) := by
  obtain ⟨Y, φ, t, y, hφ, rfl, hI⟩ := (isFiberEquivalence_iff_exists_map p' e).1 h
  refine (isFiberEquivalence_iff_exists_map p _).2 ⟨Y, φ ≫ g', g.app _ t, y, ?_, rfl, hI⟩
  rw [Category.assoc, w, ← Category.assoc, hφ, SSet.const_comp]

private theorem eq_of_isPullback {X' T : SSet.{u}} {g' : X' ⟶ X} {p' : X' ⟶ T} {p : X ⟶ S}
    {g : T ⟶ S} (pb : IsPullback g' p' p g) {k : ℕ} {x y : X' _⦋k⦌}
    (h₁ : g'.app _ x = g'.app _ y) (h₂ : p'.app _ x = p'.app _ y) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  apply pb.hom_ext
  · simp only [SSet.yonedaEquiv_symm_comp, h₁]
  · simp only [SSet.yonedaEquiv_symm_comp, h₂]

/-- In a pullback square, an edge lying over a degenerate edge of the new base is a fiber
equivalence as soon as its image is one. -/
theorem IsFiberEquivalence.of_isPullback {X' T : SSet.{u}} {g' : X' ⟶ X} {p' : X' ⟶ T}
    {p : X ⟶ S} {g : T ⟶ S} (pb : IsPullback g' p' p g) {e : X' _⦋1⦌} {t : T _⦋0⦌}
    (ht : SSet.yonedaEquiv.symm e ≫ p' = SSet.const t)
    (h : IsFiberEquivalence p (g'.app _ e)) : IsFiberEquivalence p' e := by
  obtain ⟨Y, φ, s, y, hφ, hy, hI⟩ := (isFiberEquivalence_iff_exists_map p _).1 h
  have hs : s = g.app _ t := by
    have h₁ : SSet.yonedaEquiv.symm y ≫ φ ≫ p = SSet.const s := by rw [hφ, SSet.comp_const]
    have h₂ : SSet.yonedaEquiv.symm y ≫ φ = SSet.yonedaEquiv.symm e ≫ g' := by
      simp only [SSet.yonedaEquiv_symm_comp, hy]
    rw [← Category.assoc, h₂, Category.assoc, pb.w, ← Category.assoc, ht,
      SSet.const_comp] at h₁
    have := congrArg (fun f ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) h₁
    simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using this.symm
  let φ' : Y ⟶ X' := pb.lift φ (SSet.const t) (by rw [hφ, SSet.const_comp, hs])
  refine (isFiberEquivalence_iff_exists_map p' e).2 ⟨Y, φ', t, y, pb.lift_snd _ _ _, ?_, hI⟩
  apply eq_of_isPullback pb
  · change (φ' ≫ g').app _ y = _
    rw [pb.lift_fst]
    exact hy
  · change (φ' ≫ p').app _ y = _
    rw [pb.lift_snd]
    have := congrArg (fun f ↦ SSet.yonedaEquiv f) ht
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    rw [this]
    rfl

/-! ### The homotopy relation -/

/-- A degenerate edge is a fiber equivalence. -/
theorem isFiberEquivalence_σ (p : X ⟶ S) (x : X _⦋0⦌) : IsFiberEquivalence p (X.σ 0 x) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine (isFiberEquivalence_iff_exists_map p _).2 ⟨Δ[0], SSet.const x, p.app _ x,
    (Δ[0] : SSet.{u}).σ 0 v, SSet.const_comp _ _, ?_,
    ⟨(Edge.InvStruct.invStructId v).ofEq rfl⟩⟩
  rw [SSet.σ_naturality_apply]
  congr 1
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id, op_id, X.map_id_apply]

/-- The vertex edges of the cylinder `B ⊗ Δ¹ ⟶ X` that is constant along `Δ¹` with value `σ` are
degenerate: the edge at `b` is the degenerate edge on `σ(b)`. -/
theorem cylinderEdge_fst {B : SSet.{u}} (σ : B ⟶ X) (b : B _⦋0⦌) :
    cylinderEdge (fst B Δ[1] ≫ σ) b = X.σ 0 (σ.app _ b) := by
  rw [cylinderEdge, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp,
    ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

/-- The homotopy relation relative to `A` over `S` is reflexive on fillers of the square. -/
theorem IsHomotopicRelOver.refl {A B : SSet.{u}} (p : X ⟶ S) (i : A ⟶ B) (f : B ⟶ X) :
    IsHomotopicRelOver p i (i ≫ f) (f ≫ p) f f := by
  refine ⟨fst _ _ ≫ f, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, rfl, ?_, fun b ↦ ?_⟩
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · rw [cylinderEdge_fst]
    exact isFiberEquivalence_σ p _

/-- Over a terminal simplicial set, a homotopy relative to `A` is a cylinder that is constant
along `A` and whose edge at each vertex is an equivalence of `X`. -/
theorem isHomotopicRelOver_iff_of_isTerminal {A B : SSet.{u}} (p : X ⟶ S) (hS : IsTerminal S)
    (i : A ⟶ B) (u : A ⟶ X) (v : B ⟶ S) (f f' : B ⟶ X) :
    IsHomotopicRelOver p i u v f f' ↔ ∃ F : B ⊗ Δ[1] ⟶ X, ι₀ ≫ F = f ∧ ι₁ ≫ F = f' ∧
      (i ▷ Δ[1]) ≫ F = fst _ _ ≫ u ∧
        ∀ b : B _⦋0⦌, Nonempty (Edge.mk' (cylinderEdge F b)).InvStruct := by
  simp only [IsHomotopicRelOver, isFiberEquivalence_iff_of_isTerminal p hS]
  exact ⟨fun ⟨F, h₀, h₁, _, hi, hF⟩ ↦ ⟨F, h₀, h₁, hi, hF⟩,
    fun ⟨F, h₀, h₁, hi, hF⟩ ↦ ⟨F, h₀, h₁, hS.hom_ext _ _, hi, hF⟩⟩

/-- Maps out of `∂Δ⁰ ⊗ Y` are unique, `∂Δ⁰` being empty. -/
theorem boundary_zero_tensor_hom_ext {Y Z : SSet.{u}}
    (f g : (∂Δ[0] : SSet.{u}) ⊗ Y ⟶ Z) : f = g := by
  ext _ ⟨⟨x, hx⟩, y⟩
  simp at hx

/-- An invertible edge `e : x ⟶ y` makes the vertices `x` and `y` homotopic relative to
`∂Δ⁰ = ∅` over the point: the homotopy `Δ⁰ ⊗ Δ¹ ⟶ X` is `e` itself. -/
theorem isHomotopicRelOver_const_of_invStruct {x y : X _⦋0⦌} {e : Edge x y} (I : e.InvStruct) :
    IsHomotopicRelOver (terminal.from X) (boundary 0).ι ((boundary 0).ι ≫ SSet.const x)
      (SSet.const x ≫ terminal.from X) (SSet.const x) (SSet.const y) := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_, terminal.hom_ext _ _,
    boundary_zero_tensor_hom_ext _ _, fun b ↦ ?_⟩
  · rw [← Category.assoc, ι₀_snd, ← stdSimplex.δ_one_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
  · rw [← Category.assoc, ι₁_snd, ← stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  · refine (isFiberEquivalence_iff_of_isTerminal _ terminalIsTerminal _).2 ⟨I.ofEq ?_⟩
    rw [Edge.mk'_edge, cylinderEdge, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp, Equiv.apply_symm_apply]

/-! ### Fibers over standard simplices -/

/-- Maps into a standard simplex are determined by their values on vertices. -/
private theorem stdSimplex_hom_ext {K : SSet.{u}} {n : ℕ} {φ ψ : K ⟶ Δ[n]}
    (h : ∀ v : K _⦋0⦌, φ.app _ v = ψ.app _ v) : φ = ψ := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k => ?_
  apply stdSimplex.ext
  intro i
  have key (χ : K ⟶ Δ[n]) :
      (χ.app _ x) i = (χ.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x)) 0 := by
    rw [NatTrans.naturality_apply]; rfl
  exact (key φ).trans (by rw [h]; exact (key ψ).symm)

private theorem mem_vertexFiberSubcomplex_stdSimplex_iff {n : ℕ} (p : X ⟶ Δ[n])
    (s : (Δ[n] : SSet.{u}) _⦋0⦌) {k : ℕ} (x : X _⦋k⦌) :
    x ∈ (vertexFiberSubcomplex p s).obj (op ⦋k⦌) ↔ ∀ i, (p.app _ x) i = s 0 := by
  rw [mem_vertexFiberSubcomplex_iff]
  exact ⟨fun h i ↦ by rw [h]; rfl, fun h ↦ stdSimplex.ext _ _ h⟩

/-- Over a standard simplex, an edge of `X` is a fiber equivalence exactly when it is an
equivalence of `X`: an invertible edge of the nerve of a poset is degenerate, and so are the
simplices of its inverse data. -/
theorem isFiberEquivalence_iff_of_stdSimplex {n : ℕ} (p : X ⟶ Δ[n]) (e : X _⦋1⦌) :
    IsFiberEquivalence p e ↔ Nonempty (Edge.mk' e).InvStruct := by
  refine ⟨IsFiberEquivalence.nonempty_invStruct, fun ⟨I⟩ ↦ ?_⟩
  let s := p.app _ (X.δ 1 e)
  have δ₁ (z : X _⦋1⦌) : (p.app _ z) 0 = (p.app _ (X.δ 1 z)) 0 := by
    rw [SSet.δ_naturality_apply]; rfl
  have δ₀ (z : X _⦋1⦌) : (p.app _ z) 1 = (p.app _ (X.δ 0 z)) 0 := by
    rw [SSet.δ_naturality_apply]; rfl
  have mono (z : X _⦋1⦌) : (p.app _ (X.δ 1 z)) 0 ≤ (p.app _ (X.δ 0 z)) 0 := by
    rw [← δ₁, ← δ₀]
    exact stdSimplex.monotone_apply _ (by decide)
  have h₁ : (p.app _ (X.δ 0 e)) 0 = s 0 := by
    apply le_antisymm _ (mono e)
    have := mono I.inv.edge
    rwa [Edge.src_eq, Edge.tgt_eq] at this
  have edgeMem {x₀ x₁ : X _⦋0⦌} (a : Edge x₀ x₁) (ha₀ : (p.app _ x₀) 0 = s 0)
      (ha₁ : (p.app _ x₁) 0 = s 0) : a.edge ∈ (vertexFiberSubcomplex p s).obj (op ⦋1⦌) := by
    rw [mem_vertexFiberSubcomplex_stdSimplex_iff]
    intro i
    fin_cases i
    · change (p.app _ a.edge) 0 = _
      rw [δ₁, a.src_eq, ha₀]
    · change (p.app _ a.edge) 1 = _
      rw [δ₀, a.tgt_eq, ha₁]
  have triMem {x₀ x₁ x₂ : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₀ x₂}
      (h : Edge.CompStruct a b c) (ha₀ : (p.app _ x₀) 0 = s 0)
      (ha₁ : (p.app _ x₁) 0 = s 0) (ha₂ : (p.app _ x₂) 0 = s 0) :
      h.simplex ∈ (vertexFiberSubcomplex p s).obj (op ⦋2⦌) := by
    rw [mem_vertexFiberSubcomplex_stdSimplex_iff]
    intro i
    fin_cases i
    · change (p.app _ h.simplex) 0 = _
      have : (p.app _ h.simplex) 0 = (p.app _ (X.δ 2 h.simplex)) 0 := by
        rw [SSet.δ_naturality_apply]; rfl
      rw [this, h.d₂, δ₁, a.src_eq, ha₀]
    · change (p.app _ h.simplex) 1 = _
      have : (p.app _ h.simplex) 1 = (p.app _ (X.δ 2 h.simplex)) 1 := by
        rw [SSet.δ_naturality_apply]; rfl
      rw [this, h.d₂, δ₀, a.tgt_eq, ha₁]
    · change (p.app _ h.simplex) 2 = _
      have : (p.app _ h.simplex) 2 = (p.app _ (X.δ 0 h.simplex)) 1 := by
        rw [SSet.δ_naturality_apply]; rfl
      rw [this, h.d₀, δ₀, b.tgt_eq, ha₂]
  have he := edgeMem (Edge.mk' e) rfl h₁
  refine ⟨s, he, (nonempty_invStruct_subcomplex_iff _ e he).2
    ⟨I, edgeMem I.inv h₁ rfl, triMem I.homInvId rfl h₁ rfl, triMem I.invHomId h₁ rfl h₁⟩⟩

/-! ### Cylinder edges -/

/-- Restricting a cylinder along `g : B' ⟶ B` restricts its vertex edges. -/
theorem cylinderEdge_whiskerRight {B B' : SSet.{u}} (g : B' ⟶ B) (F : B ⊗ Δ[1] ⟶ X)
    (b : B' _⦋0⦌) : cylinderEdge ((g ▷ Δ[1]) ≫ F) b = cylinderEdge F (g.app _ b) := by
  simp only [cylinderEdge, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp]

/-- Composing a cylinder with `q` applies `q` to its vertex edges. -/
theorem cylinderEdge_comp {B Y : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) (q : X ⟶ Y) (b : B _⦋0⦌) :
    cylinderEdge (F ≫ q) b = q.app _ (cylinderEdge F b) := by
  simp only [cylinderEdge, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- The vertex edge of a cylinder starts at the value of its initial end. -/
theorem cylinderEdge_src {B : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) (b : B _⦋0⦌) :
    X.δ 1 (cylinderEdge F b) = (ι₀ ≫ F).app _ b := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const b) (𝟙 _) = SSet.const b ≫ ι₀ := by
    ext : 1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, ι₀_fst,
        Category.comp_id, SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.assoc,
        ι₀_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]
  rw [cylinderEdge, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- The vertex edge of a cylinder ends at the value of its final end. -/
theorem cylinderEdge_tgt {B : SSet.{u}} (F : B ⊗ Δ[1] ⟶ X) (b : B _⦋0⦌) :
    X.δ 0 (cylinderEdge F b) = (ι₁ ≫ F).app _ b := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const b) (𝟙 _) = SSet.const b ≫ ι₁ := by
    ext : 1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, ι₁_fst,
        Category.comp_id, SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.assoc,
        ι₁_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  rw [cylinderEdge, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- A constant cylinder has degenerate, hence invertible, edges. -/
theorem nonempty_invStruct_cylinderEdge_fst {B : SSet.{u}} (σ : B ⟶ X) (b : B _⦋0⦌) :
    Nonempty (Edge.mk' (cylinderEdge (fst B Δ[1] ≫ σ) b)).InvStruct := by
  refine ⟨(Edge.InvStruct.invStructId (σ.app _ b)).ofEq ?_⟩
  rw [Edge.mk'_edge, Edge.id_edge, cylinderEdge_fst]

/-- The triangle `T|{b} × Δ²` of a map `T : B ⊗ Δ² ⟶ X` at a vertex `b`. -/
private def cylinderTriangle {B : SSet.{u}} (T : B ⊗ Δ[2] ⟶ X) (b : B _⦋0⦌) : X _⦋2⦌ :=
  SSet.yonedaEquiv (lift (SSet.const b) (𝟙 _) ≫ T)

private theorem δ_cylinderTriangle {B : SSet.{u}} (T : B ⊗ Δ[2] ⟶ X) (b : B _⦋0⦌)
    (i : Fin 3) :
    X.δ i (cylinderTriangle T b) = cylinderEdge ((B ◁ stdSimplex.δ i) ≫ T) b := by
  rw [cylinderTriangle, ← stdSimplex.yonedaEquiv_δ_comp, cylinderEdge]
  simp only [← Category.assoc]
  congr 2

open Truncated.HomotopyCategory₂ in
/-- Two out of three for invertible edges of a triangle in a quasicategory. -/
private theorem nonempty_invStruct_δ₀ {C : SSet.{u}} [C.Quasicategory] (s : C _⦋2⦌)
    (h₂ : Nonempty (Edge.mk' (C.δ 2 s)).InvStruct)
    (h₁ : Nonempty (Edge.mk' (C.δ 1 s)).InvStruct) :
    Nonempty (Edge.mk' (C.δ 0 s)).InvStruct := by
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  have a : Nonempty e₀₁.InvStruct := h₂.map (·.ofEq h.d₂)
  have b : Nonempty e₀₂.InvStruct := h₁.map (·.ofEq h.d₁)
  rw [edge_invStruct_iff_isIso₂] at a b
  have fac := h.toTruncated.homotopyCategory₂_fac
  have : IsIso (homMk e₁₂.toTruncated) := by
    rw [← fac] at b
    exact IsIso.of_isIso_comp_left (homMk e₀₁.toTruncated) _
  obtain ⟨I⟩ := (edge_invStruct_iff_isIso₂ e₁₂).2 this
  exact ⟨I.ofEq h.d₀.symm⟩

/-- The edges of a triangle family at a vertex: if the edges from `0` are invertible then so is
the edge from `1` to `2`. -/
private theorem nonempty_invStruct_cylinderEdge_δ₀ {B C : SSet.{u}} [C.Quasicategory]
    (T : B ⊗ Δ[2] ⟶ C) (b : B _⦋0⦌)
    (h₂ : Nonempty (Edge.mk' (cylinderEdge ((B ◁ stdSimplex.δ 2) ≫ T) b)).InvStruct)
    (h₁ : Nonempty (Edge.mk' (cylinderEdge ((B ◁ stdSimplex.δ 1) ≫ T) b)).InvStruct) :
    Nonempty (Edge.mk' (cylinderEdge ((B ◁ stdSimplex.δ 0) ≫ T) b)).InvStruct := by
  rw [← δ_cylinderTriangle] at h₂ h₁ ⊢
  exact nonempty_invStruct_δ₀ _ h₂ h₁

/-! ### Extensions of cylinders and triangle families -/

private theorem whiskerLeft_δ_one_eq (B : SSet.{u}) :
    B ◁ stdSimplex.δ (1 : Fin 2) = fst B Δ[0] ≫ ι₀ := by
  ext : 1
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const,
      stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- Two cylinders with a common source glue to a map out of `B ⊗ Λ²₀`. -/
private def hornGlue {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) :
    B ⊗ (Λ[2, 0] : SSet.{u}) ⟶ C :=
  (horn₂₀.isPushout.map (tensorLeft B)).desc H₁ H₂ (by
    change (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ H₁ = (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ H₂
    rw [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, h₀])

private theorem whiskerLeft_ι₀₁_hornGlue {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) : (B ◁ horn₂₀.ι₀₁) ≫ hornGlue H₁ H₂ h₀ = H₁ :=
  (horn₂₀.isPushout.map (tensorLeft B)).inl_desc _ _ _

private theorem whiskerLeft_ι₀₂_hornGlue {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) : (B ◁ horn₂₀.ι₀₂) ≫ hornGlue H₁ H₂ h₀ = H₂ :=
  (horn₂₀.isPushout.map (tensorLeft B)).inr_desc _ _ _

private theorem hornGlue_hom_ext {B C : SSet.{u}} {f g : B ⊗ (Λ[2, 0] : SSet.{u}) ⟶ C}
    (h₁ : (B ◁ horn₂₀.ι₀₁) ≫ f = (B ◁ horn₂₀.ι₀₁) ≫ g)
    (h₂ : (B ◁ horn₂₀.ι₀₂) ≫ f = (B ◁ horn₂₀.ι₀₂) ≫ g) : f = g :=
  (horn₂₀.isPushout.map (tensorLeft B)).hom_ext h₁ h₂

private theorem firstOuterHornInitialEdge_zero :
    (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 :
      Δ[1] ⟶ (Λ[0 + 0 + 2, 0] : SSet.{u})) = horn₂₀.ι₀₁ := by
  rw [← cancel_mono (horn (0 + 0 + 2) 0).ι,
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
  decide

/-- The braided form of the glued horn has the required initial edges. -/
private theorem nonempty_invStruct_hornGlue_edge {B C : SSet.{u}} (H₁ H₂ : B ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) (b : B _⦋0⦌)
    (hinv : Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv
      (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 ≫
        LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn.atVertex
          (horn 2 0 : SSet.{u}) b ≫ (β_ _ _).hom ≫ hornGlue H₁ H₂ h₀))).InvStruct := by
  have h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 ≫
      LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn.atVertex
        (horn 2 0 : SSet.{u}) b ≫ (β_ _ _).hom ≫ hornGlue H₁ H₂ h₀ =
        lift (SSet.const b) (𝟙 _) ≫ H₁ := by
    rw [firstOuterHornInitialEdge_zero]
    conv_rhs => rw [← whiskerLeft_ι₀₁_hornGlue H₁ H₂ h₀]
    simp only [← Category.assoc]
    congr 1
  rw [h]
  exact hinv

/-- Two cylinders `H₁, H₂ : B ⊗ Δ¹ ⟶ C` into an ∞-category with a common source span a family of
triangles `T : B ⊗ Δ² ⟶ C` with `d₂ T = H₁` and `d₁ T = H₂`, when `H₁` has invertible vertex
edges. This fills the first outer horn `Λ²₀ × B` whose initial edges are invertible, over an
arbitrary parameter `B`. -/
theorem InvertibleCylinder.exists_triangle {B C : SSet.{u}} [C.Quasicategory]
    (H₁ H₂ : B ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hinv : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct) :
    ∃ T : B ⊗ Δ[2] ⟶ C, (B ◁ stdSimplex.δ 2) ≫ T = H₁ ∧ (B ◁ stdSimplex.δ 1) ≫ T = H₂ := by
  obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn.exists_extension
    ((β_ _ _).hom ≫ hornGlue H₁ H₂ h₀)
    (fun b ↦ nonempty_invStruct_hornGlue_edge H₁ H₂ h₀ b (hinv b))
  have key (j : Δ[1] ⟶ (Λ[2, 0] : SSet.{u})) :
      (B ◁ (j ≫ (horn 2 0).ι)) ≫ (β_ B Δ[2]).hom ≫ g = (B ◁ j) ≫ hornGlue H₁ H₂ h₀ := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc, hg, SymmetricCategory.symmetry_assoc]
  refine ⟨(β_ B Δ[2]).hom ≫ g, ?_, ?_⟩
  · have : stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι := by simp
    rw [this, key, whiskerLeft_ι₀₁_hornGlue]
  · have : stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι := by simp
    rw [this, key, whiskerLeft_ι₀₂_hornGlue]

/-- The relative form of `InvertibleCylinder.exists_triangle` over `∂Δⁿ ⊆ Δⁿ`: a family of
triangles `K` already given over the boundary extends, keeping the two prescribed cylinders. This
fills `Λ²₀ × Δⁿ ∪ Δ² × ∂Δⁿ` when the initial edges are invertible, the special first outer horn
filling used in the proofs of HTT Lemmas 2.3.3.5 and 2.3.3.6. -/
theorem InvertibleCylinder.exists_relative_triangle {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (K : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ C)
    (hK₂ : (_ ◁ stdSimplex.δ 2) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₁)
    (hK₁ : (_ ◁ stdSimplex.δ 1) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (hinv : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct) :
    ∃ T : Δ[n] ⊗ Δ[2] ⟶ C, (Δ[n] ◁ stdSimplex.δ 2) ≫ T = H₁ ∧
      (Δ[n] ◁ stdSimplex.δ 1) ≫ T = H₂ ∧ ((boundary n).ι ▷ Δ[2]) ≫ T = K := by
  cases n with
  | zero =>
    obtain ⟨T, h₁, h₂⟩ := exists_triangle H₁ H₂ h₀ hinv
    exact ⟨T, h₁, h₂, boundary_zero_tensor_hom_ext _ _⟩
  | succ m =>
    let P : SSet.{u} := Δ[m + 1]
    let B := boundary.{u} (m + 1)
    let f₀ := hornGlue H₁ H₂ h₀
    let f : (Λ[2, 0] : SSet.{u}) ⊗ P ⟶ C := (β_ _ _).hom ≫ f₀
    let old : (Δ[2] : SSet.{u}) ⊗ (B : SSet.{u}) ⟶ C := (β_ _ _).hom ≫ K
    have hOld : ((horn 2 0).ι ▷ (B : SSet.{u})) ≫ old = (horn 2 0 : SSet.{u}) ◁ B.ι ≫ f := by
      dsimp only [old, f]
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc]
      congr 1
      apply hornGlue_hom_ext
      · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, horn₂₀.ι₀₁, horn.ι_ι, hK₂,
          whisker_exchange_assoc, whiskerLeft_ι₀₁_hornGlue]
      · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, horn₂₀.ι₀₂, horn.ι_ι, hK₁,
          whisker_exchange_assoc, whiskerLeft_ι₀₂_hornGlue]
    have hCorner : Nonempty (Edge.mk' (((horn 2 0 : SSet.{u}) ◁ 𝟙 P ≫ f).app (op ⦋1⦌)
        (LeanFormalizations.Quasicategories.firstOuterTwoHornPrismHornCorner m))).InvStruct := by
      have hc : LeanFormalizations.Quasicategories.firstOuterTwoHornPrismHornCorner.{u} m =
          SSet.yonedaEquiv (lift horn₂₀.ι₀₁
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[m + 1])) := by
        apply Prod.ext
        · apply Subtype.ext
          apply stdSimplex.ext
          intro i; fin_cases i <;> rfl
        · apply stdSimplex.ext
          intro i; fin_cases i <;> rfl
      have he : ((horn 2 0 : SSet.{u}) ◁ 𝟙 P ≫ f).app (op ⦋1⦌)
          (LeanFormalizations.Quasicategories.firstOuterTwoHornPrismHornCorner.{u} m) =
          cylinderEdge H₁ (stdSimplex.obj₀Equiv.symm 0) := by
        rw [hc, ← SSet.yonedaEquiv_comp, cylinderEdge, ← whiskerLeft_ι₀₁_hornGlue H₁ H₂ h₀]
        dsimp only [f, f₀]
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
        simp only [← Category.assoc]
        congr 2
      rw [he]
      exact hinv _
    obtain ⟨g, hgOld, hg⟩ :=
      LeanFormalizations.Quasicategories.exists_firstOuterTwoHorn_extension_of_attach
        (K := (B : SSet.{u})) (P := P) (b := 𝟙 _) (j := B.ι) (k := 𝟙 P) IsPushout.of_id_fst
        f old hOld hCorner
    have key (j : Δ[1] ⟶ (Λ[2, 0] : SSet.{u})) :
        (P ◁ (j ≫ (horn 2 0).ι)) ≫ (β_ P Δ[2]).hom ≫ g = (P ◁ j) ≫ f₀ := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        BraidedCategory.braiding_naturality_right_assoc, hg, SymmetricCategory.symmetry_assoc]
    refine ⟨(β_ P Δ[2]).hom ≫ g, ?_, ?_, ?_⟩
    · have : stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι := by simp
      rw [this, key, whiskerLeft_ι₀₁_hornGlue]
    · have : stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι := by simp
      rw [this, key, whiskerLeft_ι₀₂_hornGlue]
    · rw [BraidedCategory.braiding_naturality_left_assoc, hgOld, SymmetricCategory.symmetry_assoc]

private theorem horn_one_zero_ι :
    (horn.{u} 1 0).ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply stdSimplex_hom_ext
  intro ⟨v, hv⟩
  change v = stdSimplex.obj₀Equiv.symm 0
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  by_contra h
  apply hv
  ext i
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  fin_cases i
  · exact Or.inr rfl
  · refine Or.inl ⟨0, ?_⟩
    change v 0 = 1
    revert h
    change ¬ v 0 = 0 → v 0 = 1
    generalize v 0 = a
    fin_cases a <;> decide

/-- A cylinder `K : ∂Δⁿ ⊗ Δ¹ ⟶ C` into an ∞-category with invertible vertex edges whose initial
end is the restriction of `σ : Δⁿ ⟶ C` extends to a cylinder over `Δⁿ` starting at `σ`, again
with invertible vertex edges. This fills `{0} × Δⁿ ∪ Δ¹ × ∂Δⁿ`, the case of HTT Proposition
2.4.1.8 for equivalences in an ∞-category, via the first outer horn prism. -/
theorem InvertibleCylinder.exists_extension {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (σ : Δ[n] ⟶ C) (K : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hK : ι₀ ≫ K = (boundary n).ι ≫ σ)
    (hinv : ∀ b, Nonempty (Edge.mk' (cylinderEdge K b)).InvStruct) :
    ∃ G : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ G = σ ∧ ((boundary n).ι ▷ Δ[1]) ≫ G = K ∧
      ∀ b, Nonempty (Edge.mk' (cylinderEdge G b)).InvStruct := by
  cases n with
  | zero =>
    exact ⟨fst _ _ ≫ σ, by rw [ι₀_fst_assoc], boundary_zero_tensor_hom_ext _ _,
      nonempty_invStruct_cylinderEdge_fst σ⟩
  | succ m =>
    let S := horn.{u} 1 0
    let T := boundary.{u} (m + 1)
    let U := S.unionProd T
    have hvert : stdSimplex.obj₀Equiv.symm 0 ∈ T.obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (m + 1)]; trivial
    have hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌) :=
      face_le_horn (1 : Fin 2) (0 : Fin 2) (by decide) _
        ((stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2 (by decide))
    have hT : ((T : SSet.{u}) ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
        (T : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ _) = fst _ _ ≫ ι₀ := by
      ext : 1
      · simp
      · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const,
          SSet.comp_const]
    have w : (S.ι ▷ (T : SSet.{u})) ≫ (β_ _ _).hom ≫ K =
        ((S : SSet.{u}) ◁ T.ι) ≫ snd _ _ ≫ σ := by
      rw [horn_one_zero_ι, BraidedCategory.braiding_naturality_left_assoc, hT,
        Category.assoc, hK, CartesianMonoidalCategory.braiding_hom_fst_assoc,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    let f : (U : SSet.{u}) ⟶ C := (Subcomplex.unionProd.isPushout S T).desc
      ((β_ _ _).hom ≫ K) (snd _ _ ≫ σ) w
    have hf₁ : Subcomplex.unionProd.ι₁ S T ≫ f = (β_ _ _).hom ≫ K :=
      (Subcomplex.unionProd.isPushout S T).inl_desc _ _ _
    have hf₂ : Subcomplex.unionProd.ι₂ S T ≫ f = snd _ _ ≫ σ :=
      (Subcomplex.unionProd.isPushout S T).inr_desc _ _ _
    let q : C ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from C
    have : InnerFibration q :=
      (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
    have sq : CommSq f U.ι q (stdSimplex.isTerminalObj₀.from _) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hCorner : Nonempty (Edge.mk' (f.app (op ⦋1⦌)
        (LeanFormalizations.Quasicategories.firstOuterHornPrismCorner 0 m))).InvStruct := by
      have hc : LeanFormalizations.Quasicategories.firstOuterHornPrismCorner.{u} 0 m =
          (Subcomplex.unionProd.ι₁ S T).app _ (SSet.yonedaEquiv
            (lift (𝟙 Δ[1]) (SSet.const (⟨_, hvert⟩ : (T : SSet.{u}) _⦋0⦌)))) := by
        apply Subtype.ext
        rw [LeanFormalizations.Quasicategories.firstOuterHornPrismCorner_val]
        apply Prod.ext
        · apply stdSimplex.ext
          intro i; fin_cases i <;> rfl
        · apply stdSimplex.ext
          intro i; fin_cases i <;> rfl
      have he : f.app (op ⦋1⦌) (LeanFormalizations.Quasicategories.firstOuterHornPrismCorner 0 m) =
          cylinderEdge K ⟨_, hvert⟩ := by
        rw [hc]
        change (Subcomplex.unionProd.ι₁ S T ≫ f).app _ _ = _
        rw [hf₁, cylinderEdge, ← SSet.yonedaEquiv_comp, ← Category.assoc]
        congr 2
      rw [he]
      exact hinv _
    obtain ⟨l⟩ := (LeanFormalizations.Quasicategories.hasLift_firstOuterHornPrism_of_invStruct
      q 0 m sq hCorner).exists_lift
    refine ⟨(β_ _ _).hom ≫ l.l, ?_, ?_, ?_⟩
    · have : ι₀ ≫ (β_ (Δ[m + 1] : SSet.{u}) Δ[1]).hom =
          lift (SSet.const (⟨_, hS0⟩ : (S : SSet.{u}) _⦋0⦌)) (𝟙 _) ≫
            Subcomplex.unionProd.ι₂ S T ≫ U.ι := by
        rw [Subcomplex.unionProd.ι₂_ι]
        ext : 1 <;> simp [ι₀]
      rw [← Category.assoc, this, Category.assoc, Category.assoc, l.fac_left, hf₂]
      simp
    · rw [BraidedCategory.braiding_naturality_left_assoc, ← Subcomplex.unionProd.ι₁_ι,
        Category.assoc, l.fac_left, hf₁, SymmetricCategory.symmetry_assoc]
    · intro b
      have hb : b ∈ T.obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (m + 1)]; trivial
      have := cylinderEdge_whiskerRight T.ι ((β_ _ _).hom ≫ l.l) ⟨b, hb⟩
      change _ = cylinderEdge ((β_ _ _).hom ≫ l.l) b at this
      rw [← this]
      have hK' : (T.ι ▷ Δ[1]) ≫ (β_ _ _).hom ≫ l.l = K := by
        rw [BraidedCategory.braiding_naturality_left_assoc, ← Subcomplex.unionProd.ι₁_ι,
          Category.assoc, l.fac_left, hf₁, SymmetricCategory.symmetry_assoc]
      rw [hK']
      exact hinv _

/-! ### Vertices and degeneracies of the triangle -/

private theorem δ₂_σ₁ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    𝟙 (Δ[1] : SSet.{u}) := by decide

private theorem δ₁_σ₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    𝟙 (Δ[1] : SSet.{u}) := by decide

private theorem δ₀_σ₁ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    SSet.const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) := by decide

private theorem ι₀_whiskerLeft_δ₀ (B : SSet.{u}) :
    ι₀ ≫ (B ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (B ◁ stdSimplex.δ (2 : Fin 3)) := by
  ext : 1
  · simp
  · simp only [ι₀, ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    rfl

private theorem ι₁_whiskerLeft_δ₀ (B : SSet.{u}) :
    ι₁ ≫ (B ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (B ◁ stdSimplex.δ (1 : Fin 3)) := by
  ext : 1
  · simp
  · simp only [ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    rfl

private theorem whiskerLeft_δ₀_σ₁ (B : SSet.{u}) :
    B ◁ (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) = fst B Δ[1] ≫ ι₁ := by
  rw [δ₀_σ₁]
  ext : 1
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const,
      SSet.comp_const]

/-- The third edge of a family of triangles spanned by two cylinders with a common source. -/
private theorem exists_third_edge {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (K : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ C)
    (hK₂ : (_ ◁ stdSimplex.δ 2) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₁)
    (hK₁ : (_ ◁ stdSimplex.δ 1) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (hinv₁ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct)
    (hinv₂ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₂ b)).InvStruct) :
    ∃ G : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ G = ι₁ ≫ H₁ ∧ ι₁ ≫ G = ι₁ ≫ H₂ ∧
      ((boundary n).ι ▷ Δ[1]) ≫ G = (_ ◁ stdSimplex.δ 0) ≫ K ∧
      ∀ b, Nonempty (Edge.mk' (cylinderEdge G b)).InvStruct := by
  obtain ⟨T, hT₂, hT₁, hT⟩ :=
    InvertibleCylinder.exists_relative_triangle n H₁ H₂ h₀ K hK₂ hK₁ hinv₁
  refine ⟨(Δ[n] ◁ stdSimplex.δ 0) ≫ T, ?_, ?_, ?_, fun b ↦ ?_⟩
  · rw [← Category.assoc, ι₀_whiskerLeft_δ₀, Category.assoc, hT₂]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ₀, Category.assoc, hT₁]
  · rw [← whisker_exchange_assoc, hT]
  · exact nonempty_invStruct_cylinderEdge_δ₀ T b (hT₂ ▸ hinv₁ b) (hT₁ ▸ hinv₂ b)

/-- Two cylinders `H₁, H₂ : Δⁿ ⊗ Δ¹ ⟶ C` into an ∞-category with invertible vertex edges, a
common source and a common restriction to `∂Δⁿ` give a homotopy relative to `∂Δⁿ` between their
targets, again with invertible vertex edges. -/
theorem InvertibleCylinder.exists_relHomotopy_of_common_source {C : SSet.{u}} [C.Quasicategory]
    (n : ℕ) (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hbd : ((boundary n).ι ▷ Δ[1]) ≫ H₁ = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (hinv₁ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct)
    (hinv₂ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₂ b)).InvStruct) :
    ∃ G : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ G = ι₁ ≫ H₁ ∧ ι₁ ≫ G = ι₁ ≫ H₂ ∧
      ((boundary n).ι ▷ Δ[1]) ≫ G = fst _ _ ≫ (boundary n).ι ≫ ι₁ ≫ H₁ ∧
      ∀ b, Nonempty (Edge.mk' (cylinderEdge G b)).InvStruct := by
  let L := ((boundary n).ι ▷ Δ[1]) ≫ H₁
  obtain ⟨G, hG₀, hG₁, hG, hGinv⟩ := exists_third_edge n H₁ H₂ h₀
    ((_ ◁ stdSimplex.σ 1) ≫ L)
    (by rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, δ₂_σ₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, δ₁_σ₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact hbd)
    hinv₁ hinv₂
  refine ⟨G, hG₀, hG₁, ?_, hGinv⟩
  rw [hG, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_δ₀_σ₁,
    Category.assoc]
  dsimp only [L]
  rw [ι₁_comp_assoc]

/-- In a minimal ∞-category, two cylinders `H₁, H₂ : Δⁿ ⊗ Δ¹ ⟶ C` with invertible vertex edges, a
common source and a common restriction to `∂Δⁿ` have the same target, since their targets are
homotopic relative to `∂Δⁿ`. This is the step shared by the proofs of HTT Lemmas 2.3.3.5 and
2.3.3.6. -/
theorem IsMinimalQuasicategory.eq_of_common_source {C : SSet.{u}}
    (hC : IsMinimalQuasicategory C) (n : ℕ)
    (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hbd : ((boundary n).ι ▷ Δ[1]) ≫ H₁ = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (hinv₁ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct)
    (hinv₂ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₂ b)).InvStruct) :
    ι₁ ≫ H₁ = ι₁ ≫ H₂ := by
  have : C.Quasicategory := (quasicategory_iff_innerFibration C).2 hC.1
  obtain ⟨G, hG₀, hG₁, hG, hGinv⟩ :=
    InvertibleCylinder.exists_relHomotopy_of_common_source n H₁ H₂ h₀ hbd hinv₁ hinv₂
  refine hC.2 n _ _ ⟨G, hG₀, hG₁, terminal.hom_ext _ _, hG, fun b ↦ ?_⟩
  exact (isFiberEquivalence_iff_of_isTerminal _ terminalIsTerminal _).2 (hGinv b)

/-! ### Natural equivalences -/

/-- Every map is naturally equivalent to itself through the constant cylinder. -/
theorem NaturallyEquivalent.refl {C D : SSet.{u}} (f : C ⟶ D) : NaturallyEquivalent f f :=
  ⟨fst _ _ ≫ f, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, nonempty_invStruct_cylinderEdge_fst f⟩

/-- Natural equivalences into an ∞-category can be reversed: fill the first outer horn
`Λ²₀ × C` whose edges are the given natural equivalence and the identity of the source. -/
theorem NaturallyEquivalent.symm {C D : SSet.{u}} [D.Quasicategory] {f g : C ⟶ D}
    (h : NaturallyEquivalent f g) : NaturallyEquivalent g f := by
  obtain ⟨h, h₀, h₁, hinv⟩ := h
  obtain ⟨T, hT₂, hT₁⟩ :=
    InvertibleCylinder.exists_triangle h (fst _ _ ≫ f) (by rw [h₀, ι₀_fst_assoc]) hinv
  refine ⟨(C ◁ stdSimplex.δ 0) ≫ T, ?_, ?_, fun c ↦ ?_⟩
  · rw [← Category.assoc, ι₀_whiskerLeft_δ₀, Category.assoc, hT₂, h₁]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ₀, Category.assoc, hT₁, ι₁_fst_assoc]
  · exact nonempty_invStruct_cylinderEdge_δ₀ T c (hT₂ ▸ hinv c)
      (hT₁ ▸ nonempty_invStruct_cylinderEdge_fst f c)

/-! ### Lemmas 2.3.3.5 and 2.3.3.6 -/

/-- HTT Lemma 2.3.3.5. On a minimal ∞-category, a functor naturally equivalent to the identity
is a monomorphism. The induction on dimension follows the source: two simplices with the same
image agree on the boundary, and the natural equivalence evaluated on them spans a horn relative to
the boundary, whose filler is a homotopy relative to the boundary. The source fills `Λ²₂` with a
homotopy from the identity; here the natural equivalence is reversed first, so the two cylinders
share their source and the first outer horn `Λ²₀` is filled. -/
theorem IsMinimalQuasicategory.mono_of_naturallyEquivalent {C : SSet.{u}}
    (hC : IsMinimalQuasicategory C) {f : C ⟶ C} (hf : NaturallyEquivalent (𝟙 C) f) : Mono f := by
  have : C.Quasicategory := (quasicategory_iff_innerFibration C).2 hC.1
  obtain ⟨h, h₀, h₁, hinv⟩ := hf.symm
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with | _ n => ?_
  rw [mono_iff_injective]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ σ' hσ
  have hbd : (boundary n).ι ≫ SSet.yonedaEquiv.symm σ =
      (boundary n).ι ≫ SSet.yonedaEquiv.symm σ' := by
    cases n with
    | zero => exact boundary.hom_ext₀
    | succ m =>
      apply boundary.hom_ext
      intro i
      rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
        stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      apply ih m (Nat.lt_succ_self m)
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply]
      exact congrArg _ hσ
  have key := hC.eq_of_common_source n ((SSet.yonedaEquiv.symm σ ▷ Δ[1]) ≫ h)
    ((SSet.yonedaEquiv.symm σ' ▷ Δ[1]) ≫ h)
    (by rw [ι₀_comp_assoc, ι₀_comp_assoc, h₀, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp]; exact congrArg _ hσ)
    (by rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hbd])
    (fun b ↦ by rw [cylinderEdge_whiskerRight]; exact hinv _)
    (fun b ↦ by rw [cylinderEdge_whiskerRight]; exact hinv _)
  rw [ι₁_comp_assoc, ι₁_comp_assoc, h₁, Category.comp_id, Category.comp_id] at key
  exact SSet.yonedaEquiv.symm.injective key

/-- HTT Lemma 2.3.3.6. On a minimal ∞-category, a functor naturally equivalent to the identity
is an isomorphism of simplicial sets. Injectivity is Lemma 2.3.3.5. For surjectivity in
dimension `n`, the boundary of a simplex `σ` is the image of some `σ₀ : ∂Δⁿ ⟶ C`; a cylinder from
`σ` extending the natural equivalence on `σ₀` ends at some `σ'`, and two first outer horn
fillings relative to the boundary give a homotopy from `f ∘ σ'` to `σ` relative to `∂Δⁿ`. The
source extends its cylinder from the terminal end and needs one horn filling; here the natural
equivalence is reversed, the cylinder extends from its initial end, and a coherent triangle
between the natural equivalence and its reverse lets two first outer horn fillings finish. -/
theorem IsMinimalQuasicategory.isIso_of_naturallyEquivalent {C : SSet.{u}}
    (hC : IsMinimalQuasicategory C) {f : C ⟶ C} (hf : NaturallyEquivalent (𝟙 C) f) :
    IsIso f := by
  have : C.Quasicategory := (quasicategory_iff_innerFibration C).2 hC.1
  have : Mono f := hC.mono_of_naturallyEquivalent hf
  obtain ⟨h, h₀, h₁, hinv⟩ := hf.symm
  obtain ⟨T₀, hT₀₂, hT₀₁⟩ :=
    InvertibleCylinder.exists_triangle h (fst _ _ ≫ f) (by rw [h₀, ι₀_fst_assoc]) hinv
  let k := (C ◁ stdSimplex.δ 0) ≫ T₀
  have k₀ : ι₀ ≫ k = 𝟙 C := by
    rw [← Category.assoc, ι₀_whiskerLeft_δ₀, Category.assoc, hT₀₂, h₁]
  have k₁ : ι₁ ≫ k = f := by
    rw [← Category.assoc, ι₁_whiskerLeft_δ₀, Category.assoc, hT₀₁, ι₁_fst_assoc]
  have kinv (c : C _⦋0⦌) : Nonempty (Edge.mk' (cylinderEdge k c)).InvStruct :=
    nonempty_invStruct_cylinderEdge_δ₀ T₀ c (hT₀₂ ▸ hinv c)
      (hT₀₁ ▸ nonempty_invStruct_cylinderEdge_fst f c)
  have surj (n : ℕ) : Function.Surjective (f.app (op ⦋n⦌)) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro σ
    let s := SSet.yonedaEquiv.symm σ
    have hle : Subcomplex.range ((boundary n).ι ≫ s) ≤ Subcomplex.range f := by
      rintro d _ ⟨⟨x, hx⟩, rfl⟩
      cases n with
      | zero => simp at hx
      | succ m =>
        simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
          Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff] at hx
        obtain ⟨i, y, rfl⟩ := hx
        obtain ⟨τ, hτ⟩ := ih m (Nat.lt_succ_self m) (C.δ i σ)
        refine ⟨C.map y.op τ, ?_⟩
        change f.app _ (C.map y.op τ) = s.app _ ((Δ[m + 1] : SSet.{u}).map y.op _)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hτ]
        rfl
    let σ₀ : (∂Δ[n] : SSet.{u}) ⟶ C := Subcomplex.lift _ hle ≫ inv (Subcomplex.toRange f)
    have hσ₀ : σ₀ ≫ f = (boundary n).ι ≫ s := by
      have e : inv (Subcomplex.toRange f) ≫ f = (Subcomplex.range f).ι := by
        rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
      dsimp only [σ₀]
      rw [Category.assoc, e, Subcomplex.lift_ι]
    obtain ⟨G, hG₀, hG, hGinv⟩ := InvertibleCylinder.exists_extension n s ((σ₀ ▷ Δ[1]) ≫ h)
      (by rw [ι₀_comp_assoc, h₀, hσ₀])
      (fun b ↦ by rw [cylinderEdge_whiskerRight]; exact hinv _)
    let s' := ι₁ ≫ G
    have hs' : (boundary n).ι ≫ s' = σ₀ := by
      dsimp only [s']
      rw [← ι₁_comp_assoc, hG, ι₁_comp_assoc, h₁, Category.comp_id]
    obtain ⟨G', hG'₀, hG'₁, hG', hG'inv⟩ := exists_third_edge n G (fst _ _ ≫ s)
      (by rw [hG₀, ι₀_fst_assoc]) ((σ₀ ▷ Δ[2]) ≫ T₀)
      (by rw [whisker_exchange_assoc, hT₀₂, hG])
      (by rw [whisker_exchange_assoc, hT₀₁, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        hσ₀, CartesianMonoidalCategory.whiskerRight_fst_assoc])
      hGinv (nonempty_invStruct_cylinderEdge_fst s)
    rw [whisker_exchange_assoc] at hG'
    have key := hC.eq_of_common_source n ((s' ▷ Δ[1]) ≫ k) G'
      (by rw [ι₀_comp_assoc, k₀, Category.comp_id, hG'₀])
      (by rw [← comp_whiskerRight_assoc, hs', hG'])
      (fun b ↦ by rw [cylinderEdge_whiskerRight]; exact kinv _) hG'inv
    rw [ι₁_comp_assoc, k₁, hG'₁, ι₁_fst_assoc] at key
    refine ⟨SSet.yonedaEquiv s', SSet.yonedaEquiv.symm.injective ?_⟩
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, key]
  have : ∀ d : SimplexCategoryᵒᵖ, IsIso (f.app d) := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n => ?_
    rw [isIso_iff_bijective]
    refine ⟨(mono_iff_injective _).1 ?_, surj n⟩
    exact (NatTrans.mono_iff_mono_app f).1 inferInstance _
  exact NatIso.isIso_of_isIso_app f

/-! ### Proposition 2.3.3.7 -/

/-- HTT Proposition 2.3.3.7, for a map with a homotopy inverse: if `f : C ⟶ D` and `g : D ⟶ C`
are maps of minimal ∞-categories whose composites are naturally equivalent to the identities,
then `f` is an isomorphism. The printed statement assumes a categorical equivalence
(Definition 1.1.5.14); its comparison with this hypothesis is not recorded here. -/
theorem IsMinimalQuasicategory.isIso_of_naturallyEquivalent_comp {C D : SSet.{u}}
    (hC : IsMinimalQuasicategory C) (hD : IsMinimalQuasicategory D) {f : C ⟶ D} {g : D ⟶ C}
    (hfg : NaturallyEquivalent (f ≫ g) (𝟙 C)) (hgf : NaturallyEquivalent (g ≫ f) (𝟙 D)) :
    IsIso f := by
  have : C.Quasicategory := (quasicategory_iff_innerFibration C).2 hC.1
  have : D.Quasicategory := (quasicategory_iff_innerFibration D).2 hD.1
  have : IsIso (f ≫ g) := hC.isIso_of_naturallyEquivalent hfg.symm
  have : IsIso (g ≫ f) := hD.isIso_of_naturallyEquivalent hgf.symm
  have : Mono f := mono_of_mono f g
  have : IsSplitEpi f := ⟨⟨⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi f

/-- Two maps into an ∞-category whose vertices of the function ∞-category are isomorphic in its
homotopy category are naturally equivalent: restrict the shared coherent cylinder along the
forward edge of the walking isomorphism. -/
theorem naturallyEquivalent_of_functionSpaceIsoClass_eq {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (h : SSet.functionSpaceIsoClass f = SSet.functionSpaceIsoClass g) :
    NaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  refine ⟨(A ◁ e) ≫ H, ?_, ?_, fun c ↦ ⟨coherentIso.invStructOfEqMapHom
    (g := lift (SSet.const c) (𝟙 _) ≫ H) ?_⟩⟩
  · rw [← h₀, ← Category.assoc]
    congr 1
  · rw [← h₁, ← Category.assoc]
    congr 1
  · rw [Edge.mk'_edge, cylinderEdge, ← Category.assoc]
    have : lift (SSet.const c) (𝟙 _) ≫ (A ◁ e) = e ≫ lift (SSet.const c) (𝟙 _) := by
      ext : 1 <;> simp
    rw [this, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- HTT Proposition 2.3.3.7 for the shared categorical-equivalence test: a map of minimal
∞-categories in `SSet.categoricalEquivalences` is an isomorphism. The printed hypothesis is a
categorical equivalence in the sense of Definition 1.1.5.14. Passing to it needs the direction of
the comparison from Definition 1.1.5.14 to this test, which is open; the other direction is proved
(see the ledger row for 2.2.5.8). -/
theorem IsMinimalQuasicategory.isIso_of_categoricalEquivalences {C D : SSet.{u}}
    (hC : IsMinimalQuasicategory C) (hD : IsMinimalQuasicategory D) {f : C ⟶ D}
    (hf : SSet.categoricalEquivalences f) : IsIso f := by
  have : C.Quasicategory := (quasicategory_iff_innerFibration C).2 hC.1
  have : D.Quasicategory := (quasicategory_iff_innerFibration D).2 hD.1
  obtain ⟨g, hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact hC.isIso_of_naturallyEquivalent_comp hD (naturallyEquivalent_of_functionSpaceIsoClass_eq hA)
    (naturallyEquivalent_of_functionSpaceIsoClass_eq hB)

/-! ### Remarks 2.3.3.3 and 2.3.3.4 -/

/-- The two endpoints of a fiber equivalence lie over the same vertex. -/
theorem IsFiberEquivalence.app_δ_one_eq {p : X ⟶ S} {e : X _⦋1⦌} (h : IsFiberEquivalence p e) :
    p.app _ (X.δ 1 e) = p.app _ (X.δ 0 e) := by
  obtain ⟨s, he, -⟩ := h
  rw [mem_vertexFiberSubcomplex_iff] at he
  have key (i : Fin 2) : p.app _ (X.δ i e) = s := by
    rw [SSet.δ_naturality_apply, he, SimplicialObject.δ, ← S.map_comp_apply,
      ← op_comp, Subsingleton.elim (SimplexCategory.δ i ≫ _) (𝟙 _), op_id, S.map_id_apply]
  rw [key, key]

/-- Over a standard simplex, a homotopy relative to `A` over the point is already a homotopy
relative to `A` over `Δⁿ`: its vertex edges are invertible, so both ends of each lie over one
vertex, and maps into `Δⁿ` are determined by their vertices. -/
theorem isHomotopicRelOver_stdSimplex_iff {A B : SSet.{u}} {n : ℕ} (p : X ⟶ Δ[n])
    (i : A ⟶ B) (u : A ⟶ X) (f f' : B ⟶ X) :
    IsHomotopicRelOver p i u (f ≫ p) f f' ↔
      IsHomotopicRelOver (terminal.from X) i u (f ≫ terminal.from X) f f' := by
  constructor
  · rintro ⟨F, h₀, h₁, -, hi, hF⟩
    exact ⟨F, h₀, h₁, terminal.hom_ext _ _, hi, fun b ↦
      (isFiberEquivalence_iff_of_isTerminal _ terminalIsTerminal _).2 (hF b).nonempty_invStruct⟩
  · rintro ⟨F, h₀, h₁, -, hi, hF⟩
    have hF' (b : B _⦋0⦌) : IsFiberEquivalence p (cylinderEdge F b) :=
      (isFiberEquivalence_iff_of_stdSimplex p _).2 (hF b).nonempty_invStruct
    refine ⟨F, h₀, h₁, stdSimplex_hom_ext fun ⟨b, t⟩ ↦ ?_, hi, hF'⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have hvert (j : Fin 2) : ((b, stdSimplex.obj₀Equiv.symm j) : (B ⊗ Δ[1]) _⦋0⦌) =
        (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j))).app _ b :=
      Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)
    rw [hvert]
    change p.app _ ((lift (𝟙 B) (SSet.const _) ≫ F).app _ b) = p.app _ (f.app _ b)
    fin_cases j
    · change p.app _ ((ι₀ ≫ F).app _ b) = _
      rw [h₀]
    · change p.app _ ((ι₁ ≫ F).app _ b) = _
      have := (hF' b).app_δ_one_eq
      rw [cylinderEdge_src, cylinderEdge_tgt, h₀, h₁] at this
      rw [h₁, this]

/-- HTT Remark 2.3.3.3, first assertion: the source of an inner fibration over `Δⁿ` is an
∞-category. -/
theorem quasicategory_of_innerFibration_stdSimplex {n : ℕ} (p : X ⟶ Δ[n]) [InnerFibration p] :
    X.Quasicategory :=
  quasicategory_of_innerFibration p

/-- HTT Remark 2.3.3.3: an inner fibration over `Δⁿ` is minimal exactly when its source is a
minimal ∞-category. -/
theorem isMinimalInnerFibration_iff_isMinimalQuasicategory {n : ℕ} (p : X ⟶ Δ[n])
    [InnerFibration p] : IsMinimalInnerFibration p ↔ IsMinimalQuasicategory X := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  constructor
  · rintro ⟨-, h⟩
    exact ⟨inferInstance, fun m σ σ' hσ ↦
      h m σ σ' ((isHomotopicRelOver_stdSimplex_iff p _ _ _ _).2 hσ)⟩
  · rintro ⟨-, h⟩
    exact ⟨inferInstance, fun m σ σ' hσ ↦
      h m σ σ' ((isHomotopicRelOver_stdSimplex_iff p _ _ _ _).1 hσ)⟩

/-- HTT Remark 2.3.3.4, first assertion: a base change of a minimal inner fibration is minimal.
The square `X' ⟶ X` over `T ⟶ S` is any pullback square. -/
theorem IsMinimalInnerFibration.of_isPullback {X' T : SSet.{u}} {g' : X' ⟶ X} {p' : X' ⟶ T}
    {p : X ⟶ S} {g : T ⟶ S} (pb : IsPullback g' p' p g) (hp : IsMinimalInnerFibration p) :
    IsMinimalInnerFibration p' := by
  refine ⟨(innerFibration_iff p').2 (innerFibrations.of_isPullback pb
    ((innerFibration_iff p).1 hp.1)), fun n σ σ' ⟨F, h₀, h₁, hp', hi, hF⟩ ↦ ?_⟩
  have hσ : σ ≫ g' = σ' ≫ g' := hp.2 n _ _ ⟨F ≫ g', by rw [reassoc_of% h₀],
    by rw [reassoc_of% h₁], by simp only [Category.assoc, pb.w, reassoc_of% hp'],
    by rw [reassoc_of% hi],
    fun b ↦ by rw [cylinderEdge_comp]; exact (hF b).map pb.w⟩
  apply pb.hom_ext hσ
  rw [← h₀, ← h₁, Category.assoc, Category.assoc, hp', ι₀_fst_assoc, ι₁_fst_assoc]

/-- HTT Remark 2.3.3.4, second assertion: an inner fibration whose base changes to all simplices
of the base are minimal is minimal. -/
theorem isMinimalInnerFibration_of_forall_stdSimplex (p : X ⟶ S) [InnerFibration p]
    (h : ∀ (n : ℕ) (σ : Δ[n] ⟶ S), IsMinimalInnerFibration (pullback.snd p σ)) :
    IsMinimalInnerFibration p := by
  refine ⟨inferInstance, fun n σ σ' ⟨F, h₀, h₁, hp, hi, hF⟩ ↦ ?_⟩
  let v := σ ≫ p
  have hσ' : σ' ≫ p = v := by rw [← h₁, Category.assoc, hp, ι₁_fst_assoc]
  let lift' (τ : Δ[n] ⟶ X) (hτ : τ ≫ p = v) : Δ[n] ⟶ pullback p v :=
    pullback.lift τ (𝟙 _) (by rw [hτ, Category.id_comp])
  let F' : Δ[n] ⊗ Δ[1] ⟶ pullback p v := pullback.lift F (fst _ _) hp
  have hF' : IsHomotopicRelOver (pullback.snd p v) (boundary n).ι
      ((boundary n).ι ≫ lift' σ rfl) (lift' σ rfl ≫ pullback.snd p v) (lift' σ rfl)
      (lift' σ' hσ') := by
    refine ⟨F', ?_, ?_, ?_, ?_, fun b ↦ ?_⟩
    · apply pullback.hom_ext <;> simp [F', lift', h₀]
    · apply pullback.hom_ext <;> simp [F', lift', h₁]
    · simp [F', lift']
    · apply pullback.hom_ext
      · simp [F', lift', hi]
      · simp [F', lift']
    · refine IsFiberEquivalence.of_isPullback (IsPullback.of_hasPullback p v) (t := b) ?_ ?_
      · rw [SSet.yonedaEquiv_symm_comp, ← cylinderEdge_comp, pullback.lift_snd, cylinderEdge,
          CartesianMonoidalCategory.lift_fst, Equiv.symm_apply_apply]
      · rw [← cylinderEdge_comp, pullback.lift_fst]
        exact hF b
  have := (h n v).2 n _ _ hF'
  simpa [lift'] using congrArg (· ≫ pullback.fst p v) this

/-- HTT Remark 2.3.3.4: an inner fibration is minimal exactly when its base changes to all
simplices of the base are minimal. -/
theorem isMinimalInnerFibration_iff_forall_stdSimplex (p : X ⟶ S) [InnerFibration p] :
    IsMinimalInnerFibration p ↔
      ∀ (n : ℕ) (σ : Δ[n] ⟶ S), IsMinimalInnerFibration (pullback.snd p σ) :=
  ⟨fun hp _ σ ↦ hp.of_isPullback (IsPullback.of_hasPullback p σ),
    isMinimalInnerFibration_of_forall_stdSimplex p⟩

/-! ### Examples -/

/-- The nerve of a partially ordered set is a minimal ∞-category: an invertible edge of the
nerve has equal endpoints, and maps into the nerve are determined by their values on
vertices. -/
theorem isMinimalQuasicategory_nerve (P : Type u) [PartialOrder P] :
    IsMinimalQuasicategory (nerve P) := by
  refine ⟨inferInstance, fun n σ σ' ⟨F, h₀, h₁, _, _, hF⟩ ↦ ?_⟩
  have vertex {K : SSet.{u}} (φ : K ⟶ nerve P) {d : ℕ} (x : K _⦋d⦌) (i : Fin (d + 1)) :
      (φ.app _ x).obj i =
        (φ.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)).obj 0 := by
    rw [NatTrans.naturality_apply]; rfl
  have hv (a : Δ[n] _⦋0⦌) : (σ.app _ a).obj 0 = (σ'.app _ a).obj 0 := by
    obtain ⟨I⟩ := (hF a).nonempty_invStruct
    have src := cylinderEdge_src F a
    have tgt := cylinderEdge_tgt F a
    rw [h₀] at src
    rw [h₁] at tgt
    have le (e : (nerve P) _⦋1⦌) : ((nerve P).δ 1 e).obj 0 ≤ ((nerve P).δ 0 e).obj 0 :=
      leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    apply le_antisymm
    · have := le (cylinderEdge F a)
      rwa [src, tgt] at this
    · have := le I.inv.edge
      rwa [Edge.src_eq, Edge.tgt_eq, src, tgt] at this
  ext ⟨d⟩ x i
  induction d using SimplexCategory.rec with | _ d => ?_
  exact (vertex σ x i).trans ((hv _).trans (vertex σ' x i).symm)

/-- The standard simplex `Δⁿ`, the nerve of the poset `[n]`, is a minimal ∞-category. -/
theorem isMinimalQuasicategory_stdSimplex (n : ℕ) : IsMinimalQuasicategory (Δ[n] : SSet.{u}) := by
  refine ⟨inferInstance, fun m σ σ' ⟨F, h₀, h₁, _, _, hF⟩ ↦ stdSimplex_hom_ext fun a ↦ ?_⟩
  have := ((isFiberEquivalence_iff_of_stdSimplex (𝟙 _) _).2 (hF a).nonempty_invStruct).app_δ_one_eq
  change (Δ[n] : SSet.{u}).δ 1 (cylinderEdge F a) = (Δ[n] : SSet.{u}).δ 0 (cylinderEdge F a) at this
  rwa [cylinderEdge_src, cylinderEdge_tgt, h₀, h₁] at this

/-- The two vertices of the nerve of the walking isomorphism are homotopic relative to
`∂Δ⁰ = ∅` over the point, through its forward edge. -/
theorem isHomotopicRelOver_coherentIso :
    IsHomotopicRelOver (terminal.from coherentIso.{u}) (boundary 0).ι
      ((boundary 0).ι ≫ SSet.const coherentIso.x₀)
      (SSet.const coherentIso.x₀ ≫ terminal.from _) (SSet.const coherentIso.x₀)
      (SSet.const coherentIso.x₁) :=
  isHomotopicRelOver_const_of_invStruct coherentIso.invStructHom

/-- The two vertices of the nerve of the walking isomorphism are distinct. -/
theorem coherentIso_x₀_ne_x₁ : coherentIso.x₀.{u} ≠ coherentIso.x₁ := fun h ↦
  Bool.false_ne_true
    (congrArg (fun x : ComposableArrows WalkingIso.{u} 0 ↦ WalkingIso.equivBool (x.obj 0)) h)

/-- The nerve of the walking isomorphism is not a minimal ∞-category: its two vertices are
distinct but homotopic relative to `∂Δ⁰ = ∅`. -/
theorem not_isMinimalQuasicategory_coherentIso : ¬ IsMinimalQuasicategory coherentIso.{u} :=
  fun h ↦ coherentIso_x₀_ne_x₁ (by
    simpa only [SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv (h.2 0 _ _ isHomotopicRelOver_coherentIso))

end

end HigherToposTheory
