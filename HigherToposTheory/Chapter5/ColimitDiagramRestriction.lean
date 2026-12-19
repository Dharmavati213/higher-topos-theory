module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter5.KappaClosed

import HigherToposTheory.Chapter2.CartesianFiberSequences

/-!
# Colimit diagrams and their restriction

In [HTT §5.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411),
April 2017, pp. 393–394, the full subcategory of cocones on colimit diagrams
restricts to the functor category of their bases. A section of this restriction
chooses colimit diagrams, and evaluation at their cone points gives a colimit
functor. Proposition 4.3.2.15 supplies a trivial-fibration hypothesis for this
construction in the source.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- The full subcategory of the actual functor simplicial set on colimit diagrams. -/
def colimitDiagrams (K C : SSet.{u}) :
    (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u})) C).Subcomplex :=
  fullSubcategory _ fun c ↦ IsColimitDiagram
    (functorSimplicialSetVertexEquiv _ _ (SSet.HomotopyCategory.objEquiv c))

/-- A vertex belongs to the full subcategory exactly when it is a colimit diagram. -/
theorem mem_colimitDiagrams_vertex
    (x : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u})) C) _⦋0⦌) :
    x ∈ (colimitDiagrams K C).obj (op ⦋0⦌) ↔
      IsColimitDiagram (functorSimplicialSetVertexEquiv _ _ x) := by
  rw [colimitDiagrams, mem_fullSubcategory_obj_zero]
  rfl

/-- A simplex lies in the full subcategory precisely when all its vertices are colimit diagrams. -/
theorem mem_colimitDiagrams {n : SimplexCategory}
    (x : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u})) C).obj (op n)) :
    x ∈ (colimitDiagrams K C).obj (op n) ↔
      ∀ vertex : ⦋0⦌ ⟶ n, IsColimitDiagram
        (functorSimplicialSetVertexEquiv _ _
          ((functorSimplicialSet (simplicialJoin K Δ[0]) C).map vertex.op x)) := by
  rw [colimitDiagrams, mem_fullSubcategory_obj]
  rfl

/-- The actual restriction of a colimit diagram to the base of its cone. -/
def colimitDiagramRestriction (K C : SSet.{u}) :
    (colimitDiagrams K C : SSet.{u}) ⟶ functorSimplicialSet K C :=
  (colimitDiagrams K C).ι ≫ (pre (simplicialJoinInl K Δ[0])).app C

private theorem functorSimplex_pre {A B : SSet.{u}} (i : A ⟶ B) (n : SimplexCategory)
    (x : (functorSimplicialSet B C).obj (op n)) :
    functorSimplicialSetSimplexEquiv A C n (((pre i).app C).app (op n) x) =
      (i ▷ SSet.stdSimplex.obj n) ≫ functorSimplicialSetSimplexEquiv B C n x := by
  change ((ihom B).obj C).obj (op n) at x
  change uncurry (SSet.yonedaEquiv.symm (((pre i).app C).app (op n) x)) =
    (i ▷ SSet.stdSimplex.obj n) ≫ uncurry (SSet.yonedaEquiv.symm x)
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]

/-- In every degree, restriction precomposes the family with the base inclusion. -/
theorem colimitDiagramRestriction_app {n : SimplexCategory}
    (x : (colimitDiagrams K C : SSet.{u}).obj (op n)) :
    functorSimplicialSetSimplexEquiv K C n ((colimitDiagramRestriction K C).app (op n) x) =
      (simplicialJoinInl K Δ[0] ▷ SSet.stdSimplex.obj n) ≫
        functorSimplicialSetSimplexEquiv (simplicialJoin K Δ[0]) C n x.val :=
  functorSimplex_pre (simplicialJoinInl K Δ[0]) n x.val

private abbrev vertexParam (A : SSet.{u}) : A ⟶ A ⊗ (Δ[0] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A)

private theorem functorVertex_eq_simplex (A : SSet.{u}) (x : (functorSimplicialSet A C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A C x =
      vertexParam A ≫ functorSimplicialSetSimplexEquiv A C ⦋0⦌ x := by
  change (((Iso.refl A ⊗ᵢ _) ≪≫ ρ_ A).homCongr (Iso.refl C))
    (functorSimplicialSetSimplexEquiv A C ⦋0⦌ x) = _
  rw [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  congr 1

/-- On vertices the restriction sends an actual cone to its actual base. -/
theorem colimitDiagramRestriction_vertex (x : (colimitDiagrams K C : SSet.{u}) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C ((colimitDiagramRestriction K C).app (op ⦋0⦌) x) =
      simplicialJoinInl K Δ[0] ≫
        functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) C x.val := by
  rw [functorVertex_eq_simplex, colimitDiagramRestriction_app, functorVertex_eq_simplex]
  simp only [← Category.assoc]
  congr 1

/-- Include the cone apex in each member of the family parametrized by `T`. -/
abbrev colimitDiagramApexInclusion (K T : SSet.{u}) :
    T ⟶ simplicialJoin K (Δ[0] : SSet.{u}) ⊗ T :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr K Δ[0]) (𝟙 T)

/-- Evaluate a family of colimit diagrams at the cone apex. -/
def colimitDiagramApex (K C : SSet.{u}) : (colimitDiagrams K C : SSet.{u}) ⟶ C :=
  (colimitDiagrams K C).ι ≫ colimitDiagramApexInclusion K _ ≫
    (ihom.ev (simplicialJoin K Δ[0])).app C

/-- Apex evaluation is given by restriction of the family to the cone point in every degree. -/
theorem colimitDiagramApex_app {n : SimplexCategory}
    (x : (colimitDiagrams K C : SSet.{u}).obj (op n)) :
    (colimitDiagramApex K C).app (op n) x =
      SSet.yonedaEquiv
        (colimitDiagramApexInclusion K (SSet.stdSimplex.obj n) ≫
          functorSimplicialSetSimplexEquiv (simplicialJoin K Δ[0]) C n x.val) := by
  let f : SSet.stdSimplex.obj n ⟶ (ihom (simplicialJoin K Δ[0])).obj C :=
    SSet.yonedaEquiv.symm x.val
  change ((colimitDiagramApexInclusion K _ ≫ (ihom.ev (simplicialJoin K Δ[0])).app C).app
    (op n) (SSet.yonedaEquiv f)) = _
  rw [← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  change f ≫ colimitDiagramApexInclusion K _ ≫ (ihom.ev (simplicialJoin K Δ[0])).app C =
    colimitDiagramApexInclusion K _ ≫ uncurry f
  simp only [uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev (simplicialJoin K Δ[0])).app C) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
    rw [← Category.assoc]
    exact congrArg (· ≫ simplicialJoinInr K Δ[0]) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp

/-- On vertices apex evaluation takes the actual cone point of a colimit diagram. -/
theorem colimitDiagramApex_vertex (x : (colimitDiagrams K C : SSet.{u}) _⦋0⦌) :
    (colimitDiagramApex K C).app (op ⦋0⦌) x =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫
        functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) C x.val) := by
  rw [colimitDiagramApex_app, functorVertex_eq_simplex, ← Category.assoc]
  refine congrArg SSet.yonedaEquiv (congrArg (· ≫ _) ?_)
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- If all diagrams of this shape have colimits, the restriction is surjective on vertices. -/
theorem colimitDiagramRestriction_surjective
    (h : ∀ p : K ⟶ C, ∃ f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ f = p ∧ IsColimitDiagram f) :
    Function.Surjective ((colimitDiagramRestriction K C).app (op ⦋0⦌)) := by
  intro p
  obtain ⟨f, hf, hcolim⟩ := h (functorSimplicialSetVertexEquiv K C p)
  let x := (functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) C).symm f
  have hx : x ∈ (colimitDiagrams K C).obj (op ⦋0⦌) :=
    (mem_colimitDiagrams_vertex x).2 (by simpa [x] using hcolim)
  refine ⟨⟨x, hx⟩, (functorSimplicialSetVertexEquiv K C).injective ?_⟩
  rw [colimitDiagramRestriction_vertex]
  simpa [x] using hf

/-- For a small shape in a κ-closed target, there is a colimit diagram over each base. -/
theorem IsKappaClosed.colimitDiagramRestriction_surjective {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hK : HasCardinalLT K.N κ) :
    Function.Surjective ((colimitDiagramRestriction K C).app (op ⦋0⦌)) :=
  HigherToposTheory.colimitDiagramRestriction_surjective (hC.exists_colimitDiagram hK)

/-- A section of restriction chooses a colimit diagram for each diagram of shape `K`.
The colimit functor evaluates that chosen diagram at the cone point. -/
def colimitFunctorFromSection
    (s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u})) :
    functorSimplicialSet K C ⟶ C :=
  s ≫ colimitDiagramApex K C

/-- For an actual section, the chosen diagram has the specified base,
satisfies the colimit predicate, and has the functor's value as its apex. -/
theorem colimitFunctorFromSection_vertex
    {s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K C = 𝟙 _)
    (p : (functorSimplicialSet K C) _⦋0⦌) :
    let f := functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) C
      (s.app (op ⦋0⦌) p).val
    simplicialJoinInl K Δ[0] ≫ f = functorSimplicialSetVertexEquiv K C p ∧
      IsColimitDiagram f ∧
      (colimitFunctorFromSection (K := K) (C := C) s).app (op ⦋0⦌) p =
        SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ f) := by
  let x : (colimitDiagrams K C : SSet.{u}) _⦋0⦌ := s.app (op ⦋0⦌) p
  have hp : (colimitDiagramRestriction K C).app (op ⦋0⦌) x = p := by
    change (s ≫ colimitDiagramRestriction K C).app (op ⦋0⦌) p = p
    rw [hs]
    rfl
  have hbase := colimitDiagramRestriction_vertex (K := K) (C := C) x
  rw [hp] at hbase
  exact ⟨hbase.symm, (mem_colimitDiagrams_vertex (K := K) (C := C) x.val).1 x.property,
    colimitDiagramApex_vertex (K := K) (C := C) x⟩

/-- A trivial Kan fibration of colimit diagrams onto their bases supplies a
section for the colimit-functor construction. -/
theorem exists_colimitDiagramSection_of_trivialKanFibrations
    (h : trivialKanFibrations (colimitDiagramRestriction K C)) :
    ∃ s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u}),
      s ≫ colimitDiagramRestriction K C = 𝟙 _ :=
  exists_section_of_trivialKanFibrations h

end

end HigherToposTheory
