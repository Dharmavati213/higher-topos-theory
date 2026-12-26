module

public import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution

/-!
# The two-endpoint comma index

The ordinary indexing calculation for the left Kan extension in the proof of
[HTT 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=642),
April 2017, printed p. 624.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.AugmentedParallelPair

noncomputable section

/-- Degree zero of the original positive index. -/
abbrev zero : PositiveIndex.{u} := ⟨op ⟨.degreeZero⟩, by
  nofun⟩

/-- Degree one of the original positive index. -/
abbrev one : PositiveIndex.{u} := ⟨op ⟨.degreeOne⟩, by
  nofun⟩

/-- The original endpoint arrow indexed by its image in `[1]`. -/
@[expose] def endpoint (e : Fin 2) : one.{u} ⟶ zero.{u} :=
  ⟨(AsSmall.up.map ((augmentationHomEquiv 0 .degreeOne).symm
    (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)))).op⟩

/-- The ordinary comma category over degree `n` of the two-endpoint inclusion. -/
abbrev EndpointComma (n : ℕ) :=
  CostructuredArrow positiveToSimplex (op (⟨⦋n⦌⟩ : AsSmall.{u} SimplexCategory))

/-- The degree-zero object in the comma category. -/
@[expose] def commaZero (n : ℕ) : EndpointComma.{u} n :=
  CostructuredArrow.mk (Y := zero) (AsSmall.up.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).op

/-- The degree-one comma object with structure map `c` in the simplex category. -/
@[expose] def commaOne {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) : EndpointComma.{u} n :=
  CostructuredArrow.mk (Y := one) (AsSmall.up.map c).op

@[simp] theorem commaZero_left (n : ℕ) : (commaZero.{u} n).left = zero := rfl

@[simp] theorem commaOne_left {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) : (commaOne.{u} c).left = one := rfl

/-- The original endpoint arrow is the comma morphism from the matching constant. -/
@[expose] def commaCollapse (n : ℕ) (e : Fin 2) :
    commaOne.{u} (SimplexCategory.const ⦋n⦌ ⦋1⦌ e) ⟶ commaZero n :=
  CostructuredArrow.homMk (endpoint e) (by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map (SimplexCategory.const_fac_thru_zero _ _ e).symm)

@[simp] theorem commaCollapse_left (n : ℕ) (e : Fin 2) :
    (commaCollapse.{u} n e).left = endpoint e := rfl

/-- The actual comma transition induced by a simplex morphism. -/
abbrev commaTransition {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    EndpointComma.{u} n ⥤ EndpointComma.{u} m :=
  CostructuredArrow.map (AsSmall.up.map α).op

@[simp] theorem commaTransition_zero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (commaTransition.{u} α).obj (commaZero n) = commaZero m := by
  have h : α ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 :=
    SimplexCategory.eq_const_to_zero _
  exact congrArg (fun f => CostructuredArrow.mk (S := positiveToSimplex) (Y := zero)
    (AsSmall.up.map f).op) h

@[simp] theorem commaTransition_one {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) :
    (commaTransition.{u} α).obj (commaOne c) = commaOne (α ≫ c) := rfl

/-- If the composite is constant, the image of the original comma leg factors through the
zero summand by the original endpoint with that value. -/
def commaTransition_collapse {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌)
    (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (commaTransition.{u} α).obj (commaOne c) ⟶ commaZero m :=
  CostructuredArrow.homMk (endpoint e) (by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map ((SimplexCategory.const_fac_thru_zero _ _ e).symm.trans h.symm))

@[simp] theorem commaTransition_collapse_left {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (commaTransition_collapse.{u} α c e h).left = endpoint e := by
  unfold commaTransition_collapse
  rfl

end

end HigherToposTheory.AugmentedParallelPair
