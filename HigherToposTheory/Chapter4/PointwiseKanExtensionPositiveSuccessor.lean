module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionAssembly
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRelativeCells
public import HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink

/-!
# The positive nondegenerate successor for pointwise left Kan extension

In case (b) of [HTT Lemma 4.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=301)
(April 2017, printed p. 283), the first vertex of a positive-dimensional suffix was attached
before the suffix. The restriction of its joined boundary at that vertex factors through the
actual attached vertex cell via restriction of the relative link. This gives the first-vertex
and base equalities needed to apply the relative cell lift and extend across the successor
pushout.
-/

public section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B D E : SSet.{u}}

/-- The actual first vertex of the indexed suffix, which is outside the full subcategory. -/
def outsideCellFirstVertex (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :
    OutsideVertex P :=
  ⟨SSet.yonedaEquiv (firstVertex s.1 ≫ SSet.yonedaEquiv.symm s.2.val), by
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, vertexAt_map]
    exact s.2.property⟩

/-- The map represented by that vertex is the initial vertex on the right factor. -/
theorem outsideCellFirstVertex_map (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :
    SSet.yonedaEquiv.symm (outsideCellFirstVertex P s).val =
      firstVertex s.1 ≫ SSet.yonedaEquiv.symm s.2.val := by
  dsimp only [outsideCellFirstVertex]
  rw [Equiv.symm_apply_apply]

/-- Restrict the actual relative link of the suffix to the link of its first vertex. -/
abbrev outsideCellFirstVertexLink (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :
    cellLink P s ⟶ cellLink P (outsideVertexIndex (outsideCellFirstVertex P s)) :=
  linkRestriction (fullSubcategory B P).ι (firstVertex s.1) (outsideCellFirstVertex_map P s).symm

@[reassoc]
theorem outsideCellFirstVertexLink_eval (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) :
    simplicialJoinBifunctor.map (𝟙 (cellLink P s) ×ₘ firstVertex s.1) ≫
        outsideCellEvaluation P s =
      simplicialJoinBifunctor.map (outsideCellFirstVertexLink P s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        outsideCellEvaluation P (outsideVertexIndex (outsideCellFirstVertex P s)) := by
  have restrict {S T A : SSet.{u}} (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) {τ : T ⟶ B}
      (h : k ≫ σ = τ) :
      simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ k) ≫ linkEvaluation i σ =
        simplicialJoinBifunctor.map (linkRestriction i k h ×ₘ 𝟙 T) ≫ linkEvaluation i τ := by
    subst τ
    exact linkEvaluation_restrict i σ k
  exact restrict _ _ _ _

/-- Restricting the joined boundary to its first vertex agrees with first restricting
the link, then using the already attached vertex cell. The equality is in the old stage. -/
@[reassoc]
theorem outsideCellBoundaryLift_firstVertex (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (n : ℕ)
    (x : {x : B _⦋n + 1⦌ // ¬ P (vertexAt x 0)})
    (hlo : ∀ t : OutsideSimplex P, t.1 < n + 1 → t ∈ U) :
    let s : OutsideSimplex P := ⟨n + 1, x⟩
    let v := outsideCellFirstVertex P s
    simplicialJoinBifunctor.map (𝟙 (cellLink P s) ×ₘ boundaryFirstVertexMap n) ≫
        outsideCellBoundaryLift P s hlo =
      simplicialJoinBifunctor.map (outsideCellFirstVertexLink P s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        outsideCellStageMap P (hlo (outsideVertexIndex v) (Nat.zero_lt_succ n)) := by
  dsimp only
  let s : OutsideSimplex P := ⟨n + 1, x⟩
  apply (cancel_mono (suffixStage P U).ι).1
  rw [Category.assoc, Category.assoc, outsideCellStageMap_ι, outsideCellBoundaryLift,
    SSet.Subcomplex.lift_ι, ← Category.assoc, outsideCellBoundary,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, boundaryFirstVertexMap_ι]
  exact outsideCellFirstVertexLink_eval P s

section Successor

variable {P : ObjectProperty B.HomotopyCategory}
  {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {p : D ⟶ E} {G : B ⟶ E}
  {q : OutsideVertexCones P D}

private theorem exists_relativeLinkCellExtension_of_firstVertex_eq [B.Quasicategory]
    [SSet.InnerFibration p] {A : SSet.{u}} (i : A ⟶ B) (F : A ⟶ D)
    (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) {τ : (Δ[0] : SSet.{u}) ⟶ B}
    (hτ : firstVertex (n + 1) ≫ σ = τ)
    (c : simplicialJoin (relativeLink i τ) Δ[0] ⟶ D)
    (hc : IsRelativeColimitDiagram p c)
    (hcF : simplicialJoinInl _ _ ≫ c = linkProjection i τ ≫ F)
    (b : simplicialJoin (relativeLink i σ) (∂Δ[n + 1] : SSet.{u}) ⟶ D)
    (g : simplicialJoin (relativeLink i σ) Δ[n + 1] ⟶ E)
    (hb : b ≫ p = linkCellBoundary i n σ ≫ g)
    (hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫ b =
      simplicialJoinBifunctor.map (linkRestriction i (firstVertex (n + 1)) hτ ×ₘ 𝟙 _) ≫ c) :
    ∃ f : simplicialJoin (relativeLink i σ) Δ[n + 1] ⟶ D,
      linkCellBoundary i n σ ≫ f = b ∧ f ≫ p = g := by
  subst τ
  obtain ⟨f, hf, hp, _, _⟩ := exists_relativeLinkCellExtension i F p n σ c hc hcF b g hb hfirst
  exact ⟨f, hf, hp⟩

/-- The actual positive nondegenerate successor extends a strict partial lift over
the base, using the already attached first-vertex comma colimit. -/
theorem SuffixExtensionStage.exists_positive_nondegenerate_prolongation
    [B.Quasicategory] [SSet.InnerFibration p]
    (X : SuffixExtensionStage P F₀ p G q) (n : ℕ)
    (x : {x : B _⦋n + 1⦌ // ¬ P (vertexAt x 0)})
    (hs : (⟨n + 1, x⟩ : OutsideSimplex P) ∉ X.indices)
    (hlo : ∀ t : OutsideSimplex P, t.1 < n + 1 → t ∈ X.indices)
    (hhi : ∀ t ∈ X.indices, t.1 ≤ n + 1)
    (hnd : x.val ∈ B.nonDegenerate (n + 1))
    (hc : IsRelativeColimitDiagram p (q (outsideCellFirstVertex P ⟨n + 1, x⟩)))
    (hcF : simplicialJoinInl _ _ ≫ q (outsideCellFirstVertex P ⟨n + 1, x⟩) =
      linkProjection (fullSubcategory B P).ι
        (SSet.yonedaEquiv.symm (outsideCellFirstVertex P ⟨n + 1, x⟩).val) ≫ F₀) :
    let s : OutsideSimplex P := ⟨n + 1, x⟩
    ∃ f : (suffixStage P (insert s X.indices) : SSet.{u}) ⟶ D,
      suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f = X.diagram ∧
      f ≫ p = (suffixStage P (insert s X.indices)).ι ≫ G := by
  dsimp only
  let s : OutsideSimplex P := ⟨n + 1, x⟩
  let i := (fullSubcategory B P).ι
  let σ := SSet.yonedaEquiv.symm s.2.val
  let v := outsideCellFirstVertex P s
  let b := outsideCellBoundaryLift P s hlo ≫ X.diagram
  let g := outsideCellEvaluation P s ≫ G
  have hb : b ≫ p = linkCellBoundary i n σ ≫ g := by
    rw [← Category.assoc, ← show outsideCellBoundary P s = linkCellBoundary i n σ from rfl]
    dsimp only [b, g]
    rw [Category.assoc, X.base_eq, ← Category.assoc, outsideCellBoundaryLift, SSet.Subcomplex.lift_ι]
  have hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫ b =
      simplicialJoinBifunctor.map (outsideCellFirstVertexLink P s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q v := by
    dsimp only [b]
    rw [outsideCellBoundaryLift_firstVertex_assoc P n x hlo, X.vertex_eq]
  obtain ⟨c, hcb, hcg⟩ := exists_relativeLinkCellExtension_of_firstVertex_eq i F₀ n σ
    (outsideCellFirstVertex_map P s).symm (q v) hc hcF b g hb hfirst
  let sq := isPushout_outsideCell_successor P s hlo hhi hs hnd
  let f := sq.desc X.diagram c hcb.symm
  refine ⟨f, sq.inl_desc _ _ _, ?_⟩
  apply sq.hom_ext
  · rw [← Category.assoc, sq.inl_desc, X.base_eq, SSet.Subcomplex.homOfLE_ι_assoc]
  · rw [← Category.assoc, sq.inr_desc, hcg, ← outsideCellStageMap_insert, outsideCellStageMap_ι_assoc]

end Successor

end

end HigherToposTheory.PointwiseKanExtension
