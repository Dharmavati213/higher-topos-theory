module

public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Limits in subcategories determined by their edges

Let `A ⊆ S` be a subcomplex of a simplicial set which is *determined by its edges*: a simplex of
`S` lies in `A` as soon as each of its edges does. The subcategories `Pr^L` and `Pr^R` of
HTT Definition 5.5.3.1 are of this form. This file proves the reduction used in the proof of
HTT Theorem 5.5.3.18 (April 9, 2017, printed p. 472):

* `isLimitDiagram_of_isLimitDiagram_comp_ι`: a cone in `A` which is a limit cone in `S` is a
  limit cone in `A` as soon as, for every cone in `A` over the same diagram, the cone point
  component of each comparison edge in `S` lies in `A`.

The proof uses the lifting form of finality. Every simplex of `Δ[n + 1] ⋆ K` of dimension one
lies in `∂Δ[n + 1] ⋆ K` once `n ≥ 1`; for `n = 0` the only new edge is the edge `Δ[1]` itself.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex simplicialJoinDegreeEquiv
  simplicialJoin_map_mem_range_iff simplicialJoinCutTerms)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- A subcomplex `A ⊆ S` is *determined by its edges* if a simplex of `S` belongs to `A` whenever
all of its edges do. -/
@[expose] def IsEdgeDeterminedSubcomplex {S : SSet.{u}} (A : S.Subcomplex) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (σ : S.obj n),
    (∀ θ : ⦋1⦌ ⟶ n.unop, S.map θ.op σ ∈ A.obj (op ⦋1⦌)) → σ ∈ A.obj n

/-- A map into an edge-determined subcomplex factors through it as soon as all its edges do. -/
theorem IsEdgeDeterminedSubcomplex.mem_of_forall_edge {S Y : SSet.{u}} {A : S.Subcomplex}
    (hA : IsEdgeDeterminedSubcomplex A) (f : Y ⟶ S)
    (hf : ∀ e : Y _⦋1⦌, f.app (op ⦋1⦌) e ∈ A.obj (op ⦋1⦌)) (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
    f.app n y ∈ A.obj n := by
  apply hA
  intro θ
  have h := hf (Y.map θ.op y)
  rwa [f.naturality_apply θ.op y] at h

private theorem terminalAugmentation_mem_range_of_le {X : SSet.{u}} (B : X.Subcomplex) (m : ℕ)
    (hB : ∀ k : ℕ, k < m → B.obj (op ⦋k⦌) = Set.univ) (a : AugmentedSimplexCategoryᵒᵖ)
    (ha : AugmentedSimplexCategory.vertexCount a.unop ≤ m)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X).obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map B.ι).app a) := by
  rcases a with ⟨a⟩
  cases a with
  | star => exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | of K =>
    let z' : X.obj (op K) := z
    change z' ∈ Set.range (B.ι.app (op K))
    have hK : K.len < m := by
      change K.len + 1 ≤ m at ha
      omega
    have hmem : z' ∈ B.obj (op K) := by
      have h := hB K.len hK
      change B.obj (op ⦋K.len⦌) = Set.univ at h
      rw [h]; trivial
    exact ⟨⟨z', hmem⟩, rfl⟩

/-- If a subcomplex `B ⊆ X` contains every simplex of dimension at most `d`, then every
`d`-simplex of `X ⋆ Y` lies in `B ⋆ Y`. -/
theorem simplicialJoin_mem_range_of_le {X Y : SSet.{u}} (B : X.Subcomplex) (d : SimplexCategoryᵒᵖ)
    (hB : ∀ k : ℕ, k ≤ d.unop.len → B.obj (op ⦋k⦌) = Set.univ)
    (z : (simplicialJoin X Y).obj d) :
    z ∈ Set.range ((simplicialJoinBifunctor.map (B.ι ×ₘ 𝟙 Y)).app d) := by
  obtain ⟨⟨c, p⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d).surjective z
  refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff B.ι (𝟙 Y) d c p).2
    ⟨?_, ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩
  apply terminalAugmentation_mem_range_of_le B (d.unop.len + 1)
    (fun k hk ↦ hB k (Nat.le_of_lt_succ hk))
  rw [congrArg Prod.fst (LeanFormalizations.Quasicategories.joinCutObject_left
    (WithInitial.of d.unop) c)]
  change AugmentedSimplexCategory.vertexCount
    (AugmentedSimplexCategory.ofVertexCount c.val) ≤ d.unop.len + 1
  rw [AugmentedSimplexCategory.vertexCount_ofVertexCount]
  exact Nat.le_of_lt_succ c.isLt

private theorem terminalAugmentation_mem_range_of_eq_star' {X X' : SSet.{u}} (f : X ⟶ X')
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op WithInitial.star)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X').obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map f).app a) := by
  subst ha
  exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩

open Limits in
/-- If a subcomplex `B ⊆ X` contains every simplex of dimension less than `d`, then every
`d`-simplex of `X ⋆ Y` lies in `B ⋆ Y` or comes from `X`. -/
theorem simplicialJoin_mem_range_or_inl {X Y : SSet.{u}} (B : X.Subcomplex) (d : SimplexCategoryᵒᵖ)
    (hB : ∀ k : ℕ, k < d.unop.len → B.obj (op ⦋k⦌) = Set.univ)
    (z : (simplicialJoin X Y).obj d) :
    z ∈ Set.range ((simplicialJoinBifunctor.map (B.ι ×ₘ 𝟙 Y)).app d) ∨
      z ∈ Set.range ((simplicialJoinInl X Y).app d) := by
  obtain ⟨⟨c, p⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d).surjective z
  have hcut := LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of d.unop) c
  by_cases hc : c.val ≤ d.unop.len
  · left
    refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff B.ι (𝟙 Y) d c
      p).2 ⟨?_, ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩
    apply terminalAugmentation_mem_range_of_le B d.unop.len hB
    rw [congrArg Prod.fst hcut]
    change AugmentedSimplexCategory.vertexCount
      (AugmentedSimplexCategory.ofVertexCount c.val) ≤ d.unop.len
    rw [AugmentedSimplexCategory.vertexCount_ofVertexCount]
    exact hc
  · right
    let E := ⊥_ SSet.{u}
    have hstar : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.2 =
        op WithInitial.star := by
      rw [congrArg Prod.snd hcut]
      have h0 : AugmentedSimplexCategory.vertexCount (WithInitial.of d.unop) - c.val = 0 := by
        change d.unop.len + 1 - c.val = 0
        omega
      rw [h0]
      rfl
    have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
      (𝟙 X) (initial.to Y) d c p).2
      ⟨⟨p.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩,
        terminalAugmentation_mem_range_of_eq_star' _ hstar p.2⟩
    obtain ⟨a, ha⟩ := hmem
    let : IsIso (simplicialJoinInl X E) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial X
    refine ⟨(inv (simplicialJoinInl X E)).app d a, ?_⟩
    have h := simplicialJoinInl_naturality (𝟙 X) (initial.to Y)
    rw [Category.id_comp] at h
    have h' : inv (simplicialJoinInl X E) ≫ simplicialJoinInl X Y =
        simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y) := by
      rw [← h, IsIso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom (congr_app h' d) a).trans ha

/-- The point `{1} ⊆ ∂Δ[1]`, the last vertex of the boundary. -/
private def boundaryOneVertexOne : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (boundaryLastVertex 0)

/-- The point `{0} ⊆ ∂Δ[1]`. -/
private def boundaryOneVertexZero : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩

private theorem boundaryOneVertexOne_ι :
    boundaryOneVertexOne.{u} ≫ (SSet.boundary.{u} 1).ι = stdSimplex.δ 0 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, boundaryOneVertexOne, Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem boundaryOneVertexZero_ι :
    boundaryOneVertexZero.{u} ≫ (SSet.boundary.{u} 1).ι = stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, boundaryOneVertexZero, Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The vertex of the overcategory given by a cone is sent by postcomposition to the vertex given
by the postcomposed cone. -/
theorem simplicialOvercategoryPostcomp_app_vertexEquiv_symm {K X S : SSet.{u}} (p : K ⟶ X)
    (i : X ⟶ S) (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hq : simplicialJoinInr _ K ≫ q = p) :
    (simplicialOvercategoryPostcomp p i).app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) =
      (simplicialOvercategoryVertexEquiv (p ≫ i)).symm ⟨q ≫ i, by rw [← hq, Category.assoc]⟩ := by
  apply (simplicialOvercategoryVertexEquiv (p ≫ i)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  have h : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p i).app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩)) =
      SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) ≫
        simplicialOvercategoryPostcomp p i := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h, simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]

/-- **Limits in an edge-determined subcategory.** Let `A ⊆ S` be determined by its edges and let
`q : Δ⁰ ⋆ K ⟶ A` be a cone whose image in `S` is a limit cone. Suppose that for every cone
`r₀ : Δ⁰ ⋆ K ⟶ A` over the same diagram and every map `r : Δ¹ ⋆ K ⟶ S` restricting to `r₀` and
`q` at the two vertices of `Δ¹`, the cone point component `Δ¹ ⟶ S` of `r` lies in `A`. Then `q`
is a limit cone in `A`. This is the reduction used in the proof of HTT Theorem 5.5.3.18. -/
theorem isLimitDiagram_of_isLimitDiagram_comp_ι {S : SSet.{u}} {A : S.Subcomplex}
    (hA : IsEdgeDeterminedSubcomplex A) {K : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A) (hq : IsLimitDiagram (q ≫ A.ι))
    (hedge : ∀ (r : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ S)
      (r₀ : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A),
      simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ r = q ≫ A.ι →
      simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r = r₀ ≫ A.ι →
      SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ r) ∈ A.obj (op ⦋1⦌)) :
    IsLimitDiagram q := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let c' := (simplicialOvercategoryVertexEquiv (p ≫ A.ι)).symm ⟨q ≫ A.ι, (Category.assoc _ _ _).symm⟩
  have hq' : IsFinal (simplicialOvercategory (p ≫ A.ι)) c' := by
    have key : ∀ (p' : K ⟶ S) (h : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q ≫ A.ι = p'),
        IsFinal (simplicialOvercategory p') ((simplicialOvercategoryVertexEquiv p').symm ⟨q ≫ A.ι, h⟩) := by
      rintro _ rfl
      exact hq
    exact key _ _
  let P := simplicialOvercategoryPostcomp p A.ι
  have hP : P.app (op ⦋0⦌) c = c' := simplicialOvercategoryPostcomp_app_vertexEquiv_symm p A.ι q rfl
  change IsFinal (simplicialOvercategory p) c
  intro n f hf
  obtain ⟨g', hg'⟩ := hq' n (f ≫ P) (by
    change P.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex n)) = c'
    rw [hf, hP])
  let G' := (simplicialOvercategoryHomEquiv (p ≫ A.ι) Δ[n + 1] g').val
  have hGb : simplicialJoinBifunctor.map ((SSet.boundary.{u} (n + 1)).ι ×ₘ 𝟙 K) ≫ G' =
      (simplicialOvercategoryHomEquiv p ∂Δ[n + 1] f).val ≫ A.ι := by
    rw [← simplicialOvercategoryHomEquiv_naturality, hg', simplicialOvercategoryHomEquiv_postcomp]
  have hBoundaryEdge : ∀ e₀ : (simplicialJoin (∂Δ[n + 1] : SSet.{u}) K) _⦋1⦌,
      G'.app (op ⦋1⦌) ((simplicialJoinBifunctor.map ((SSet.boundary.{u} (n + 1)).ι ×ₘ 𝟙 K)).app
        (op ⦋1⦌) e₀) ∈ A.obj (op ⦋1⦌) := by
    intro e₀
    have h := ConcreteCategory.congr_hom (congr_app hGb (op ⦋1⦌)) e₀
    change G'.app (op ⦋1⦌) ((simplicialJoinBifunctor.map ((SSet.boundary.{u} (n + 1)).ι ×ₘ 𝟙 K)).app
        (op ⦋1⦌) e₀) = A.ι.app (op ⦋1⦌) _ at h
    rw [h]
    exact Subtype.property _
  have hedge' : ∀ e : (simplicialJoin (Δ[n + 1] : SSet.{u}) K) _⦋1⦌,
      G'.app (op ⦋1⦌) e ∈ A.obj (op ⦋1⦌) := by
    intro e
    rcases n with _ | n
    · rcases simplicialJoin_mem_range_or_inl (SSet.boundary.{u} 1) (op ⦋1⦌)
          (fun k hk ↦ SSet.boundary_obj_eq_univ k 1 hk) e with ⟨e₀, rfl⟩ | ⟨x, rfl⟩
      · exact hBoundaryEdge e₀
      · -- the new edge: apply the hypothesis to the comparison map
        have hvertex : ∀ (v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})),
            simplicialJoinBifunctor.map ((v ≫ (SSet.boundary.{u} 1).ι) ×ₘ 𝟙 K) ≫ G' =
              (simplicialOvercategoryHomEquiv p Δ[0] (v ≫ f)).val ≫ A.ι := by
          intro v
          have h1 : simplicialJoinBifunctor.map ((v ≫ (SSet.boundary.{u} 1).ι) ×ₘ 𝟙 K) =
              simplicialJoinBifunctor.map (v ×ₘ 𝟙 K) ≫
                simplicialJoinBifunctor.map ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 K) := by
            rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id]
          rw [h1, Category.assoc, hGb, simplicialOvercategoryHomEquiv_naturality]
          rfl
        have h₀ : simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ G' = q ≫ A.ι := by
          rw [← boundaryOneVertexOne_ι, hvertex]
          congr 1
          have hv : boundaryOneVertexOne.{u} ≫ f = SSet.yonedaEquiv.symm c := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, boundaryOneVertexOne, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
            exact hf
          rw [hv, ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
        have h₁ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ G' =
            (simplicialOvercategoryHomEquiv p Δ[0] (boundaryOneVertexZero ≫ f)).val ≫ A.ι := by
          rw [← boundaryOneVertexZero_ι, hvertex]
        have hmem := hedge G' _ h₀ h₁
        have hx : (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ G') =
            SSet.yonedaEquiv.symm (SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ G')) :=
          (Equiv.symm_apply_apply _ _).symm
        have hcomp := ConcreteCategory.congr_hom (congr_app hx (op ⦋1⦌)) x
        change G'.app (op ⦋1⦌) ((simplicialJoinInl (Δ[1] : SSet.{u}) K).app (op ⦋1⦌) x) = _ at hcomp
        rw [hcomp, SSet.yonedaEquiv_symm_app]
        exact A.map _ hmem
    · obtain ⟨e₀, rfl⟩ := simplicialJoin_mem_range_of_le (SSet.boundary.{u} (n + 2)) (op ⦋1⦌)
        (fun k hk ↦ SSet.boundary_obj_eq_univ k (n + 2) (by
          change k ≤ 1 at hk
          omega)) e
      exact hBoundaryEdge e₀
  have hG'mem := hA.mem_of_forall_edge G' hedge'
  let G : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ A :=
    Subcomplex.lift G' (by
      rintro d _ ⟨z, rfl⟩
      exact hG'mem d z)
  have hGp : simplicialJoinInr (Δ[n + 1] : SSet.{u}) K ≫ G = p := by
    rw [← cancel_mono A.ι, Category.assoc]
    exact (simplicialOvercategoryHomEquiv (p ≫ A.ι) Δ[n + 1] g').property
  refine ⟨(simplicialOvercategoryHomEquiv p Δ[n + 1]).symm ⟨G, hGp⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv p ∂Δ[n + 1]).injective
  apply Subtype.ext
  rw [← cancel_mono A.ι, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
    Category.assoc]
  exact hGb

private theorem isFinal_overcategory_of_eq {K S : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ S)
    (p : K ⟶ S) (h : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p) :
    IsLimitDiagram q ↔
      IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨q, h⟩) := by
  subst h
  rfl

/-- **Preservation of limits by the inclusion of a subcategory.** Let `A ⊆ S` be a subcomplex of a
quasicategory which is itself a quasicategory. If a diagram in `A` has a limit cone in `A` whose
image is a limit cone in `S`, then the image of every limit cone in `A` over the same diagram is a
limit cone in `S`. -/
theorem isLimitDiagram_comp_ι_of_isLimitDiagram {S : SSet.{u}} [S.Quasicategory]
    {A : S.Subcomplex} [A.toSSet.Quasicategory] {K : SSet.{u}}
    (q q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A)
    (hres : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q' = simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)
    (hq : IsLimitDiagram q) (hqS : IsLimitDiagram (q ≫ A.ι)) (hq' : IsLimitDiagram q') :
    IsLimitDiagram (q' ≫ A.ι) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (simplicialOvercategory (p ≫ A.ι)).Quasicategory := quasicategory_simplicialOvercategory _
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let c₁ := (simplicialOvercategoryVertexEquiv p).symm ⟨q', hres⟩
  have hc : IsFinal (simplicialOvercategory p) c := (isFinal_overcategory_of_eq q p rfl).1 hq
  have hc₁ : IsFinal (simplicialOvercategory p) c₁ := (isFinal_overcategory_of_eq q' p hres).1 hq'
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal c).2 hc).isTerminal_homotopyCategory
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal c₁).2 hc₁).isTerminal_homotopyCategory
  let P := simplicialOvercategoryPostcomp p A.ι
  let i := (mapHomotopyCategory P).mapIso (t.uniqueUpToIso t₁)
  have hS : IsFinal (simplicialOvercategory (p ≫ A.ι)) (P.app (op ⦋0⦌) c) := by
    rw [simplicialOvercategoryPostcomp_app_vertexEquiv_symm p A.ι q rfl]
    exact (isFinal_overcategory_of_eq (q ≫ A.ι) (p ≫ A.ι) _).1 hqS
  have hS₁ : IsFinal (simplicialOvercategory (p ≫ A.ι)) (P.app (op ⦋0⦌) c₁) :=
    isFinal_of_nonempty_iso hS ⟨i⟩
  rw [simplicialOvercategoryPostcomp_app_vertexEquiv_symm p A.ι q' hres] at hS₁
  exact (isFinal_overcategory_of_eq (q' ≫ A.ι) (p ≫ A.ι) _).2 hS₁

/-! ### Edges of a join -/

private theorem terminalAugmentation_mem_range_const {X : SSet.{u}}
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op (WithInitial.of ⦋0⦌))
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X).obj a) :
    ∃ x : X _⦋0⦌, z ∈ Set.range
      ((LeanFormalizations.Quasicategories.terminalAugmentation.map
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app a) := by
  subst ha
  let z' : X _⦋0⦌ := z
  refine ⟨z', stdSimplex.obj₀Equiv.symm 0, ?_⟩
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z' = z'
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

private theorem simplicialJoin_mem_range_inr_of_star {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (p : LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y d c)
    (hstar : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.1 =
      op WithInitial.star) :
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d ⟨c, p⟩ ∈ Set.range ((simplicialJoinInr X Y).app d) := by
  let E := ⊥_ SSet.{u}
  have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff (initial.to X) (𝟙 Y) d c p).2
    ⟨terminalAugmentation_mem_range_of_eq_star' _ hstar p.1,
      ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩
  obtain ⟨a, ha⟩ := hmem
  let : IsIso (simplicialJoinInr E Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  refine ⟨(inv (simplicialJoinInr E Y)).app d a, ?_⟩
  have h := simplicialJoinInr_naturality (initial.to X) (𝟙 Y)
  rw [Category.id_comp] at h
  have h' : inv (simplicialJoinInr E Y) ≫ simplicialJoinInr X Y =
      simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y) := by
    rw [← h, IsIso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom (congr_app h' d) a).trans ha

private theorem simplicialJoin_mem_range_inl_of_star {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (p : LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y d c)
    (hstar : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.2 =
      op WithInitial.star) :
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d ⟨c, p⟩ ∈ Set.range ((simplicialJoinInl X Y).app d) := by
  let E := ⊥_ SSet.{u}
  have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff (𝟙 X) (initial.to Y) d c p).2
    ⟨⟨p.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩,
      terminalAugmentation_mem_range_of_eq_star' _ hstar p.2⟩
  obtain ⟨a, ha⟩ := hmem
  let : IsIso (simplicialJoinInl X E) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial X
  refine ⟨(inv (simplicialJoinInl X E)).app d a, ?_⟩
  have h := simplicialJoinInl_naturality (𝟙 X) (initial.to Y)
  rw [Category.id_comp] at h
  have h' : inv (simplicialJoinInl X E) ≫ simplicialJoinInl X Y =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y) := by
    rw [← h, IsIso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom (congr_app h' d) a).trans ha

/-- Every edge of a join `X ⋆ Y` is an edge of `X`, an edge of `Y`, or the image of an edge of
`Δ[0] ⋆ Δ[0]` under the join of two vertices `x ∈ X` and `y ∈ Y`. -/
theorem simplicialJoin_edge_cases {X Y : SSet.{u}} (z : (simplicialJoin X Y) _⦋1⦌) :
    z ∈ Set.range ((simplicialJoinInl X Y).app _) ∨
      z ∈ Set.range ((simplicialJoinInr X Y).app _) ∨
      ∃ (x : X _⦋0⦌) (y : Y _⦋0⦌), z ∈ Set.range ((simplicialJoinBifunctor.map
        ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ×ₘ (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))).app _) := by
  obtain ⟨⟨c, p⟩, rfl⟩ := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋1⦌)).surjective z
  have hcut := LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋1⦌) c
  have hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by
    have := c.isLt
    change c.val < 3 at this
    omega
  rcases hc with hc | hc | hc
  · right; left
    apply simplicialJoin_mem_range_inr_of_star
    rw [congrArg Prod.fst hcut, hc]
    rfl
  · right; right
    obtain ⟨x, hx⟩ := terminalAugmentation_mem_range_const (X := X)
      (by rw [congrArg Prod.fst hcut, hc]; rfl) p.1
    obtain ⟨y, hy⟩ := terminalAugmentation_mem_range_const (X := Y)
      (by rw [congrArg Prod.snd hcut, hc]; rfl) p.2
    exact ⟨x, y, (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff _ _ _ c p).2 ⟨hx, hy⟩⟩
  · left
    apply simplicialJoin_mem_range_inl_of_star
    rw [congrArg Prod.snd hcut, hc]
    rfl

end

end HigherToposTheory
