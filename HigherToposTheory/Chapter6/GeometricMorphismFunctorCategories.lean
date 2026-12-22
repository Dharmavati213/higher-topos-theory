module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma

/-!
# The ∞-categories of geometric morphisms

[HTT Definition 6.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)
(printed p. 602): for ∞-topoi `X` and `Y`, `Fun_*(X, Y)` is the full subcategory of `Fun(X, Y)`
spanned by the geometric morphisms `f_* : X → Y`, and `Fun^*(Y, X)` is the full subcategory of
`Fun(Y, X)` spanned by their left adjoints.

Following HTT Definition 6.3.1.1, a functor `f_* : X → Y` is a geometric morphism when it admits
a left exact left adjoint.

* `geometricMorphismFunctors X Y` is `Fun_*(X, Y)`.
* `pushforward_mem_geometricMorphismFunctors` places the pushforward of a `GeometricMorphism`
  in it, and `exists_geometricMorphism_of_mem_geometricMorphismFunctors` is the converse between
  ∞-topoi.

The subcategory is defined for arbitrary simplicial sets; the definition is used with
∞-topoi `X` and `Y`, as in the source. The Book's `inverseImageFunctors` is the full subcategory
of `Fun(Y, X)` on the left exact functors preserving small colimits. Identifying it with
`Fun^*(Y, X)`, the left adjoints of geometric morphisms, uses the adjoint functor theorem
(HTT Corollary 5.5.2.9), and is not done here.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w u v

namespace HigherToposTheory

noncomputable section

/-- A functor `f_* : X → Y` is a geometric morphism (HTT Definition 6.3.1.1) when it admits a
left exact left adjoint. -/
def IsGeometricMorphismFunctor {X Y : SSet.{w}} (f : X ⟶ Y) : Prop :=
  ∃ L : Y ⟶ X, IsQuasicategoryLeftAdjoint L f ∧ IsLeftExact L

/-- **HTT Definition 6.3.1.10.** `Fun_*(X, Y)`: the full subcategory of `Fun(X, Y)` spanned by
the geometric morphisms. -/
abbrev geometricMorphismFunctors (X Y : SSet.{w}) : (functorSimplicialSet X Y).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsGeometricMorphismFunctor
      (functorSimplicialSetVertexEquiv X Y (SSet.HomotopyCategory.objEquiv x))

theorem mem_geometricMorphismFunctors_iff {X Y : SSet.{w}} (x : (functorSimplicialSet X Y) _⦋0⦌) :
    x ∈ (geometricMorphismFunctors X Y).obj (op ⦋0⦌) ↔
      IsGeometricMorphismFunctor (functorSimplicialSetVertexEquiv X Y x) := by
  rw [geometricMorphismFunctors, mem_fullSubcategory_obj_zero]
  rfl

/-- `Fun_*(X, Y)` is an ∞-category whenever `Y` is. -/
theorem quasicategory_geometricMorphismFunctors (X Y : SSet.{w}) [Y.Quasicategory] :
    (geometricMorphismFunctors X Y : SSet.{w}).Quasicategory := by
  let := functorSimplicialSet_quasicategory X Y
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

/-- The pushforward of a geometric morphism is a vertex of `Fun_*(X, Y)`. -/
theorem pushforward_mem_geometricMorphismFunctors {X Y : SSet.{max (u + 1) v}}
    (φ : GeometricMorphism.{u, v} X Y) :
    (functorSimplicialSetVertexEquiv X Y).symm φ.pushforward ∈
      (geometricMorphismFunctors X Y).obj (op ⦋0⦌) := by
  rw [mem_geometricMorphismFunctors_iff, Equiv.apply_symm_apply]
  exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-- Between ∞-topoi, every vertex of `Fun_*(X, Y)` is the pushforward of a geometric morphism. -/
theorem exists_geometricMorphism_of_mem_geometricMorphismFunctors {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y)
    {x : (functorSimplicialSet X Y) _⦋0⦌} (hx : x ∈ (geometricMorphismFunctors X Y).obj (op ⦋0⦌)) :
    ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = functorSimplicialSetVertexEquiv X Y x := by
  obtain ⟨L, hL, hLex⟩ := (mem_geometricMorphismFunctors_iff x).1 hx
  exact ⟨⟨hX, hY, _, L, hL, hLex⟩, rfl⟩

end

end HigherToposTheory
