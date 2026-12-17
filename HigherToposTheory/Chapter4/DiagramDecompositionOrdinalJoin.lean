module

public import HigherToposTheory.Chapter4.DiagramDecompositionExtension
public import Mathlib.CategoryTheory.Join.Basic
public import Mathlib.Order.ULift

/-!
# The decomposition of a diagram extended over `I ⋆ [m]`

This module prepares the second assertion of
[HTT Proposition 4.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=267), printed
pp. 249–250 (April 9, 2017): for `q : K_F → C` as in the first assertion, the restriction
`C_{q/} → C_{p/}` is a trivial Kan fibration. The source deduces this from a tower of trivial
fibrations given by Lemma 4.2.3.3. The Book takes a variant route that solves the lifting
problems directly with the construction of the first assertion, and does not use Lemma 4.2.3.3.

A lifting problem for `∂Δ[m] ⊆ Δ[m]` against `C_{q/} → C_{p/}` is an extension problem along
`(K_F ⋆ ∂Δ[m]) ∪ (K ⋆ Δ[m]) ⊆ K_F ⋆ Δ[m]`. The join `K_F ⋆ Δ[m]` is the decomposition simplicial set
of the diagram `F′ = joinDiagram m F` on `I ⋆ [m]`, equal to `F` on `I` and to `K` over itself on
`[m]`. Under this identification the subset is `K′_{X₀}` for `X₀ = joinBoundary I m`, the chains
of `I ⋆ [m]` that lie in `[m]` or miss a vertex of `[m]`. Under `N(I ⋆ [m]) ≅ N(I) ⋆ Δ[m]`
(`nerveJoinIso` composed with the join of `SSet.stdSimplex.isoNerve m`), `X₀` corresponds to
`(N(I) ⋆ ∂Δ[m]) ∪ Δ[m]`. That correspondence of subsets is not formalized; the route does not
need it.

Here we prove the extension step (`exists_joinDiagram_extension`). Every vertex of `I ⋆ [m]` lies
in `X₀` (`mk₀_mem_joinBoundary`), and every chain outside `X₀` starts at an object of `I`
(`exists_obj_zero_eq_left`). The inclusion of `F` into `F′` (`joinDiagramHom`) carries `K_F` into
`K′_{X₀}` and the cell of an object of `I` to its cell in `K_F` (`cellMap_joinDiagram_left`). So a
map `K′_{X₀} → C` extends over `K_{F′}` as soon as its restriction to `K_F` restricts to a colimit
diagram along `π′_I` for each object `I` of `I`. The colimit hypothesis need not hold at the
objects `j` of `[m]`: there `F′(j) = K`, and the restriction along `π′_j` need not be a colimit
diagram.

The identification of `K_F ⋆ Δ[m]` with `K_{F′}` is in
`HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin`, and the rest of the proof of the
second assertion in `HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {K : SSet.{u}} (I : Type u) [SmallCategory I] (m : ℕ)

/-- The category `I ⋆ [m]`, with `[m]` lifted to the universe of `I`. -/
abbrev JoinOrdinal : Type u := Join I (ULift.{u} (Fin (m + 1)))

/-- The simplicial subset `X₀` of `N(I ⋆ [m])`: the chains that lie in `[m]` or miss a vertex of
`[m]`. It corresponds to `(N(I) ⋆ ∂Δ[m]) ∪ Δ[m]` under `N(I ⋆ [m]) ≅ N(I) ⋆ Δ[m]`. -/
def joinBoundary : (nerve (JoinOrdinal I m)).Subcomplex where
  obj n := {c | (∀ k, ∃ j, c.obj k = .right j) ∨ ∃ j, ∀ k, c.obj k ≠ .right j}
  map _ c hc := by
    rcases hc with h | ⟨j, h⟩
    · exact Or.inl fun _ ↦ h _
    · exact Or.inr ⟨j, fun _ ↦ h _⟩

/-- Every vertex of `N(I ⋆ [m])` lies in `X₀`. -/
theorem mk₀_mem_joinBoundary (x : JoinOrdinal I m) :
    ComposableArrows.mk₀ x ∈ (joinBoundary I m).obj (op ⦋0⦌) := by
  cases x with
  | left i => exact Or.inr ⟨⟨0⟩, fun _ h ↦ by cases h⟩
  | right j => exact Or.inl fun _ ↦ ⟨j, rfl⟩

/-- A chain of `I ⋆ [m]` outside `X₀` starts at an object of `I`. -/
theorem exists_obj_zero_eq_left {n : ℕ} (c : ComposableArrows (JoinOrdinal I m) n)
    (hc : c ∉ (joinBoundary I m).obj (op ⦋n⦌)) : ∃ i, c.obj 0 = .left i := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, c.obj k ≠ .right j := by
    by_contra h
    push Not at h
    exact hc (Or.inl h)
  cases h0 : c.obj 0 with
  | left i => exact ⟨i, rfl⟩
  | right j =>
    have f := c.map (homOfLE (Fin.zero_le k))
    rw [h0] at f
    cases hk' : c.obj k with
    | left _ =>
      rw [hk'] at f
      exact (Join.false_of_right_to_left f).elim
    | right j' => exact (hk j' hk').elim

variable {I} (F : I ⥤ Over K)

/-- The diagram `F′ : I ⋆ [m] → (Set_Δ)_{/K}`. It is `F` on `I` and `K` over itself, the final
object, on `[m]`. The map `F′(I → j)` is `π_I`. -/
def joinDiagram : JoinOrdinal I m ⥤ Over K :=
  Join.mkFunctor F ((Functor.const _).obj (Over.mk (𝟙 K)))
    { app x := Over.homMk (F.obj x.1).hom
      naturality _ _ _ := Over.OverMorphism.ext (by simp) }

/-- The inclusion of `F` into `F′`, over the identity of `K`. -/
def joinDiagramHom : DiagramHom F (joinDiagram m F) where
  base := 𝟙 K
  index := Join.inclLeft _ _
  lift _ := 𝟙 _
  lift_hom _ := (Category.id_comp _).trans (Category.comp_id _).symm
  lift_naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- `K_F` lies in `K′_{X₀}`. -/
theorem range_joinDiagramHom_map_le :
    SSet.Subcomplex.range (joinDiagramHom m F).map ≤
      decompositionSubcomplex (joinDiagram m F) (joinBoundary I m) := by
  rintro n _ ⟨⟨s, hs, d⟩, rfl⟩
  cases s with
  | leftOnly _ => trivial
  | rightOnly _ => exact Or.inr ⟨⟨0⟩, fun _ h ↦ by cases h⟩
  | mixed _ _ => exact Or.inr ⟨⟨0⟩, fun _ h ↦ by cases h⟩

/-- The cell of an object `I` of `I` in `K_{F′}` is its cell in `K_F`. -/
theorem cellMap_joinDiagram_left (i : I) :
    cellMap (joinDiagram m F) (ComposableArrows.mk₀ (.left i)) =
      cellMap F (ComposableArrows.mk₀ i) ≫ (joinDiagramHom m F).map := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  cases s with
  | leftOnly _ => rfl
  | rightOnly _ => rfl
  | mixed _ _ =>
    refine congrArg (CutFamily.Simplex.mk (D := cutFamily (joinDiagram m F)) _ hs)
      (MixedData.ext_of_heq _ rfl (heq_of_eq ?_))
    change ((F.map (𝟙 i)).left).app _ d.1 = ((F.map (𝟙 i)).left).app _ d.1
    rfl

variable {C : SSet.{u}}

/-- The restriction of a map `K′_{X₀} → C` along `π′_I` is the restriction along `π′_I` of its
restriction to `K_F`. -/
theorem vertexDiagram_joinDiagram_left
    (g₀ : (decompositionSubcomplex (joinDiagram m F) (joinBoundary I m) : SSet.{u}) ⟶ C)
    (i : I) :
    vertexDiagram (joinDiagram m F) g₀ (.left i) (mk₀_mem_joinBoundary I m _) =
      coneMap F i ≫ SSet.Subcomplex.lift (joinDiagramHom m F).map
        (range_joinDiagramHom_map_le m F) ≫ g₀ := by
  have h : SSet.Subcomplex.lift (cellMap (joinDiagram m F) (ComposableArrows.mk₀ (.left i)))
      (range_cellMap_le _ (mk₀_mem_joinBoundary I m _)) = cellMap F (ComposableArrows.mk₀ i) ≫
        SSet.Subcomplex.lift (joinDiagramHom m F).map (range_joinDiagramHom_map_le m F) :=
    (cancel_mono (decompositionSubcomplex (joinDiagram m F) (joinBoundary I m)).ι).1
      (cellMap_joinDiagram_left m F i)
  unfold vertexDiagram
  rw [h]
  exact congrArg (· ≫ SSet.Subcomplex.lift (joinDiagramHom m F).map
    (range_joinDiagramHom_map_le m F) ≫ g₀) (concreteJoinComparison_cellMap F i)

/-- The extension step of the second assertion of HTT Proposition 4.2.3.4 in the variant route.
A map `g₀ : K′_{X₀} → C` extends over `K_{F′}` when its restriction to `K_F` restricts to a
colimit diagram along `π′_I` for every object `I` of `I`. -/
theorem exists_joinDiagram_extension
    (g₀ : (decompositionSubcomplex (joinDiagram m F) (joinBoundary I m) : SSet.{u}) ⟶ C)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ SSet.Subcomplex.lift (joinDiagramHom m F).map
      (range_joinDiagramHom_map_le m F) ≫ g₀)) :
    ∃ r : decompositionSSet (joinDiagram m F) ⟶ C,
      (decompositionSubcomplex (joinDiagram m F) (joinBoundary I m)).ι ≫ r = g₀ :=
  exists_decompositionSubcomplex_extension_of_vertices _ _ g₀ (mk₀_mem_joinBoundary I m)
    fun σ hσ _ ↦ by
      obtain ⟨i, hi⟩ := exists_obj_zero_eq_left I m σ hσ
      rw [hi, vertexDiagram_joinDiagram_left]
      exact hc i

end

end HigherToposTheory.DiagramDecomposition
