module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.Filtered
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.GeneralFatPointJoinEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# Cofinal diagonals and filtered ∞-categories

HTT Proposition 5.3.1.22 (April 9, 2017, printed p. 388,
[PDF p. 406](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406)), the converse
direction: an ∞-category `C` is `κ`-filtered as soon as each `κ`-small simplicial set `K`
has a cofinal diagonal `d : C ⟶ Fun(K, C)`. The forward direction is not proved here.

`Fun(K, C)` is the Book functor simplicial set `functorSimplicialSet K C` of HTT Notation
1.2.7.2, the Cartesian internal hom. The diagonal `functorDiagonal K C` is the transpose of
the projection `K × C ⟶ C`, so it sends a vertex to the constant diagram at it
(`functorSimplicialSetVertexEquiv_functorDiagonal`).

## Proof

The argument is the printed one. Let `j : K ⟶ C` be a `κ`-small diagram.

* Cofinality of `d` and the Book form of HTT Theorem 4.1.3.1
  (`isCofinal_iff_isWeaklyContractible_pullback`) make the comma object
  `C ×_{Fun(K, C)} Fun(K, C)_{j/}` weakly contractible. A weakly contractible simplicial set
  has a vertex (`IsWeaklyContractible.nonempty`). Such a vertex is an object `c` with a
  morphism from `j` to `d(c)` in `Fun(K, C)`, which we present as a cylinder `Δ¹ × K ⟶ C`
  from `j` to the constant diagram at `c`.
* The printed proof then cites HTT Proposition A.2.3.1 to replace the cone `K ⋆ Δ⁰` by the
  categorically equivalent fat join `K ⋄ Δ⁰` (HTT Definition 4.2.1.1 and Proposition
  4.2.1.2), which is the cylinder with its end at `1` collapsed. We use A.2.3.1 only in its
  special case for a monomorphism that is a categorical equivalence: a map into a
  quasicategory extends along it (the shared `extends_of_mono_categoricalEquivalence`).
  The comparison `K ⋄ Δ⁰ ⟶ K ⋆ Δ⁰` is not a monomorphism. We factor it as a monomorphism
  followed by a trivial Kan fibration, extend along the monomorphism, and restrict along a
  section of the trivial fibration that is compatible on `K`.
* The shared library has the comparison with the point on the left,
  `categoricalEquivalences_pointFatJoinComparison` for `Δ⁰ ⋄ T ⟶ Δ⁰ ⋆ T`. We apply it to
  `T = Kᵒᵖ` in `Cᵒᵖ`, and return along the shared join duality `simplicialJoinOpIso`. The
  shared `cylinderReverse` identifies the opposite of the cylinder, with its interval
  reversed.

`exists_simplicialRightCone_of_cylinder` is that extension step, and
`isKappaFiltered_of_exists_cylinder` the resulting criterion: a quasicategory is
`κ`-filtered when every `κ`-small diagram maps to a constant diagram.

## Hypothesis scope

The regular cardinal `κ` and the shapes `K` follow `IsKappaFiltered`: `K` ranges over
`SSet.{u}`, the universe of `C`, and is `κ`-small when it has fewer than `κ` nondegenerate
simplices (see `HigherToposTheory.Chapter5.Filtered`). The hypothesis of
`isKappaFiltered_of_isCofinal_functorDiagonal` is therefore the printed one. For each `K`
the proof uses cofinality only to obtain a vertex of each comma object, and
`isKappaFiltered_of_exists_cylinder` assumes only the resulting cylinders.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial
open SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)

universe u v

/-! The extension step is stated with the shared joins and the shared fat join, so its
private lemmas sit in the shared namespace. -/

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Relative extension across the left point comparison `Δ⁰ ⋄ T ⟶ Δ⁰ ⋆ T`. A map from the
fat join into a quasicategory gives a map from the join that agrees with it on `T`. -/
private theorem extends_simplicialJoin_of_pointFatJoin {T Q : SSet.{u}} [Q.Quasicategory]
    (f : pointFatJoin T ⟶ Q) :
    ∃ b : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ Q,
      simplicialJoinInr Δ[0] T ≫ b = leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T ≫ f := by
  let φ := pointFatJoinComparison T
  let l := leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T
  have hl : l ≫ φ = simplicialJoinInr Δ[0] T := by
    simp only [l, φ, Category.assoc, pointFatJoinComparison_onCylinder,
      leftCylinderEndpoint_one_cylinderToPrefixJoin]
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp φ
  let : Mono d.i := d.hi
  have hi : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp _ d.p
      (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rw [d.fac]
    exact categoricalEquivalences_pointFatJoinComparison T
  obtain ⟨c, hc⟩ := extends_of_mono_categoricalEquivalence d.i hi f
  -- The private shared `mono_inr`, imported with `import all`.
  let : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) T) := mono_inr _ _
  have sq : CommSq (l ≫ d.i) (simplicialJoinInr Δ[0] T) d.p (𝟙 _) := by
    constructor
    rw [Category.assoc, d.fac, hl, Category.comp_id]
  let := d.hp (simplicialJoinInr Δ[0] T) (monomorphisms.infer_property _)
  exact ⟨sq.lift ≫ c, by rw [← Category.assoc, sq.fac_left, Category.assoc, hc]; rfl⟩

/-- The extension step of `exists_simplicialRightCone_of_cylinder`. -/
private theorem exists_rightCone_of_cylinder {K Q : SSet.{u}} [Q.Quasicategory]
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (q : Q _⦋0⦌)
    (h₁ : leftCylinderEndpoint 1 K ≫ h = SSet.const q) :
    ∃ g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Q,
      simplicialJoinInl K Δ[0] ≫ g = leftCylinderEndpoint 0 K ≫ h := by
  let : Q.op.Quasicategory := quasicategory_op
  let h' : (Δ[1] : SSet.{u}) ⊗ K.op ⟶ Q.op := (cylinderReverse K).hom ≫ opFunctor.map h
  let c' : (Δ[0] : SSet.{u}) ⟶ Q.op := SSet.const (opObjEquiv.symm q)
  have hend (i : Fin 2) : leftCylinderEndpoint i K.op ≫ h' =
      opFunctor.map (leftCylinderEndpoint i.rev K ≫ h) := by
    rw [Functor.map_comp, ← cylinderReverse_hom_endpoint, Category.assoc]
  have hpush : leftCylinderEndpoint 0 K.op ≫ h' = stdSimplex.isTerminalObj₀.from K.op ≫ c' := by
    rw [hend, show (0 : Fin 2).rev = 1 from rfl, h₁, op_const, SSet.comp_const]
  obtain ⟨b, hb⟩ := extends_simplicialJoin_of_pointFatJoin (pushout.desc h' c' hpush)
  have hb' : simplicialJoinInr Δ[0] K.op ≫ b = opFunctor.map (leftCylinderEndpoint 0 K ≫ h) := by
    rw [hb]
    change leftCylinderEndpoint 1 K.op ≫ (pushout.inl _ _ ≫ pushout.desc h' c' hpush) = _
    rw [pushout.inl_desc, hend]
    rfl
  let ε := opFunctorCompOpFunctorIso.{u}
  let α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialJoin K.op.op (Δ[0] : SSet.{u}).op :=
    simplicialJoinBifunctor.map ((ε.app K).inv ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv)
  refine ⟨α ≫ (simplicialJoinOpIso Δ[0] K.op).inv ≫ opFunctor.map b ≫ ε.hom.app Q, ?_⟩
  have hinl : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ α =
      (ε.app K).inv ≫ simplicialJoinInl K.op.op (Δ[0] : SSet.{u}).op :=
    simplicialJoinInl_naturality _ _
  have hiso : simplicialJoinInl K.op.op (Δ[0] : SSet.{u}).op ≫
      (simplicialJoinOpIso Δ[0] K.op).inv = opFunctor.map (simplicialJoinInr Δ[0] K.op) := by
    rw [Iso.comp_inv_eq, simplicialJoinOpIso_inr]
  rw [reassoc_of% hinl, reassoc_of% hiso, ← Functor.map_comp_assoc, hb']
  have nat := ε.hom.naturality (leftCylinderEndpoint 0 K ≫ h)
  change opFunctor.map (opFunctor.map _) ≫ ε.hom.app Q = ε.hom.app K ≫ _ at nat
  rw [nat]
  exact (ε.app K).inv_hom_id_assoc _

end

end LeanFormalizations.Quasicategories

namespace HigherToposTheory

noncomputable section

/-- The diagonal `d : C ⟶ Fun(K, C)` of HTT Proposition 5.3.1.22. It is the transpose of the
projection `K × C ⟶ C` and sends an object of `C` to the constant diagram at it. -/
@[expose]
def functorDiagonal (K C : SSet.{u}) : C ⟶ (ihom K).obj C :=
  curry (snd K C)

/-- The diagonal transposes to the projection `K × C ⟶ C`. -/
@[simp]
theorem uncurry_functorDiagonal (K C : SSet.{u}) : uncurry (functorDiagonal K C) = snd K C :=
  uncurry_curry _

/-- The diagonal sends a vertex `c` to the constant diagram `K ⟶ C` at `c`. -/
theorem functorSimplicialSetVertexEquiv_functorDiagonal (K C : SSet.{u}) (c : C _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C ((functorDiagonal K C).app (op ⦋0⦌) c) =
      SSet.const c := by
  have h : (functorDiagonal K C).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm c ≫ functorDiagonal K C) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) ≫ 𝟙 C = _
  rw [Equiv.symm_apply_apply, uncurry_natural_left, uncurry_functorDiagonal,
    CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, Category.comp_id,
    ← Category.assoc, SSet.comp_const]

/-- A natural transformation from a diagram to a constant diagram yields a right cone on the
diagram. The transformation is a cylinder `h : Δ¹ × K ⟶ Q` whose end at `1` is constant at
`q`, and the cone restricts to the end of `h` at `0`. The cone point need not be `q`. This
is the step of HTT Proposition 5.3.1.22 that uses Proposition A.2.3.1 and the case
`K ⋄ Δ⁰ ⟶ K ⋆ Δ⁰` of Proposition 4.2.1.2. -/
theorem exists_simplicialRightCone_of_cylinder {K Q : SSet.{u}} [Q.Quasicategory]
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (q : Q _⦋0⦌)
    (h₁ : leftCylinderEndpoint 1 K ≫ h = SSet.const q) :
    ∃ g : simplicialRightCone K ⟶ Q,
      simplicialRightConeDiagram.app K ≫ g = leftCylinderEndpoint 0 K ≫ h :=
  LeanFormalizations.Quasicategories.exists_rightCone_of_cylinder h q h₁

/-- The criterion behind the converse of HTT Proposition 5.3.1.22. A quasicategory is
`κ`-filtered when every `κ`-small diagram `j` admits a natural transformation to a constant
diagram, given as a cylinder from `j` to the constant diagram at a vertex `c`. -/
theorem isKappaFiltered_of_exists_cylinder {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ j : K ⟶ C,
      ∃ (c : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
        leftCylinderEndpoint 0 K ≫ w = j ∧ leftCylinderEndpoint 1 K ≫ w = SSet.const c) :
    IsKappaFiltered C κ := by
  refine ⟨inferInstance, hκ, fun K hK j ↦ ?_⟩
  obtain ⟨c, w, hw₀, hw₁⟩ := h hK j
  obtain ⟨g, hg⟩ := exists_simplicialRightCone_of_cylinder w c hw₁
  exact ⟨g, hg.trans hw₀⟩

section Comma

/-- The comma object `C ×_{Fun(K, C)} Fun(K, C)_{x/}` of HTT Proposition 5.3.1.22. -/
private abbrev comma {K C : SSet.{u}} (x : K ⟶ C) : SSet.{u} :=
  pullback (functorDiagonal K C)
    (simplicialUndercategoryProjection (SSet.const (functionSpaceVertexEquiv K C x) :
      (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C))

/-- The vertex of `Fun(K, C)` named by `x` transposes to `x`. -/
private theorem uncurry_const_vertex {K C : SSet.{u}} (x : K ⟶ C) :
    uncurry (SSet.const (functionSpaceVertexEquiv K C x) :
      (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C) = fst K Δ[0] ≫ x := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  have hc : (SSet.const (functionSpaceVertexEquiv K C x) : (Δ[0] : SSet.{u}) ⟶ _) =
      e.inv ≫ curry' x := by
    rw [← SSet.yonedaEquiv_symm_zero]
    simp [functionSpaceVertexEquiv, e]
  rw [hc, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
  congr 1

/-- A `T`-point of the comma object gives a map `σ : T ⟶ C` and a map
`K × (Δ⁰ ⋆ T) ⟶ C` from `x` to `σ`. -/
private theorem comma_point {K C T : SSet.{u}} (x : K ⟶ C) (t : T ⟶ comma x) :
    ∃ (σ : T ⟶ C) (w : K ⊗ simplicialJoin (Δ[0] : SSet.{u}) T ⟶ C),
      (K ◁ simplicialJoinInl Δ[0] T) ≫ w = fst K Δ[0] ≫ x ∧
      (K ◁ simplicialJoinInr Δ[0] T) ≫ w = snd K T ≫ σ := by
  let p : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C := SSet.const (functionSpaceVertexEquiv K C x)
  let ψ : T ⟶ simplicialUndercategory p := t ≫ pullback.snd _ _
  let w₀ := simplicialUndercategoryHomEquiv p T ψ
  refine ⟨t ≫ pullback.fst _ _, uncurry w₀.val, ?_, ?_⟩
  · rw [← uncurry_natural_left, w₀.property]
    exact uncurry_const_vertex x
  · rw [← uncurry_natural_left, ← simplicialUndercategoryProjection_homEquiv p ψ]
    have hc : ψ ≫ simplicialUndercategoryProjection p =
        (t ≫ pullback.fst _ _) ≫ functorDiagonal K C := by
      simp only [ψ, Category.assoc]
      rw [← pullback.condition]
    rw [hc, uncurry_natural_left, uncurry_functorDiagonal]
    exact CartesianMonoidalCategory.whiskerLeft_snd _ _

/-- The two vertices of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`. -/
private theorem inl_eq_const :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 0 + 1]) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem inr_eq_const :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 0 + 1]) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- A vertex of the comma object of `x` is a cylinder from `x` to a constant diagram. -/
private theorem exists_cylinder_of_comma_vertex {K C : SSet.{u}} (x : K ⟶ C)
    (t : (comma x) _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
      leftCylinderEndpoint 0 K ≫ w = x ∧ leftCylinderEndpoint 1 K ≫ w = SSet.const c := by
  obtain ⟨σ, w, hw₀, hw₁⟩ := comma_point x (SSet.yonedaEquiv.symm t)
  let e := simplicialJoinStdIso.{u} 0 0
  let hcyl : (Δ[1] : SSet.{u}) ⊗ K ⟶ C := (β_ _ _).hom ≫ (K ◁ e.inv) ≫ w
  have end_i (i : Fin 2) (a : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0])
      (ha : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ e.inv = a) :
      leftCylinderEndpoint i K ≫ hcyl =
        lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ a) ≫ w := by
    simp only [hcyl, LeanFormalizations.Quasicategories.leftCylinderEndpoint, ← Category.assoc]
    congr 1
    ext : 1
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, ← ha]
      simp
  have h₀ := end_i 0 (simplicialJoinInl Δ[0] Δ[0]) (by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, inl_eq_const])
  have h₁ := end_i 1 (simplicialJoinInr Δ[0] Δ[0]) (by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr, inr_eq_const])
  rw [hw₀] at h₀
  rw [hw₁] at h₁
  refine ⟨SSet.yonedaEquiv σ, hcyl, ?_, ?_⟩
  · rw [h₀, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · rw [h₁, ← Category.assoc, CartesianMonoidalCategory.lift_snd]
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply σ, SSet.yonedaEquiv_symm_zero]
    exact SSet.comp_const _ _

end Comma

/-- HTT Proposition 5.3.1.22, converse direction. For a regular cardinal `κ`, an
∞-category `C` is `κ`-filtered if every `κ`-small simplicial set `K` has a cofinal diagonal
`C ⟶ Fun(K, C)`. -/
theorem isKappaFiltered_of_isCofinal_functorDiagonal {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C)) :
    IsKappaFiltered C κ := by
  refine isKappaFiltered_of_exists_cylinder hκ fun K hK j ↦ ?_
  have hc := (isCofinal_iff_isWeaklyContractible_pullback (functorDiagonal K C)).1 (h hK)
    (functionSpaceVertexEquiv K C j)
  obtain ⟨t⟩ := hc.nonempty
  exact exists_cylinder_of_comma_vertex j t

end

end HigherToposTheory
