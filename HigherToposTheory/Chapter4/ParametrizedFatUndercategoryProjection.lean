module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryCartesian

/-!
# The projection of the relative fat undercategory

[HTT Remark 4.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=265),
printed p. 247, identifies the relative fat undercategory in the identity
object over `S` with `S`. This identifies the map of Proposition 4.2.2.4 with
the projection used in Proposition 4.2.2.7.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

variable {S : SSet.{u}} {K X : Over S}

/-- A fat undercategory with terminal target is terminal in the slice. -/
def isTerminal_obj_identityTarget (p : K ⟶ Over.mk (𝟙 S)) : IsTerminal (obj p) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ (homEquiv p T).symm
    ⟨Over.mkIdTerminal.from _, Over.mkIdTerminal.hom_ext _ _⟩) (fun T a ↦ ?_)
  apply (homEquiv p T).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact Over.mkIdTerminal.hom_ext _ _

/-- The free-endpoint projection identifies the fat undercategory in `S`
with the base itself. -/
def identityTargetIso (p : K ⟶ Over.mk (𝟙 S)) : (obj p).left ≅ S := by
  let : IsIso (projection p) :=
    isIso_of_isTerminal (isTerminal_obj_identityTarget p) Over.mkIdTerminal (projection p)
  exact (Over.forget S).mapIso (asIso (projection p))

@[reassoc]
theorem identityTargetIso_hom (p : K ⟶ Over.mk (𝟙 S)) :
    (identityTargetIso p).hom = (obj p).hom := by
  change (projection p).left = (obj p).hom
  simpa using Over.w (projection p)

/-- Under the terminal-target identification, postcomposition remembers the
original structure map to `S`. -/
@[reassoc]
theorem postcomp_identityTargetIso_hom (p : K ⟶ X) (q : X ⟶ Over.mk (𝟙 S)) :
    (postcomp p q).left ≫ (identityTargetIso (p ≫ q)).hom = (obj p).hom := by
  rw [identityTargetIso_hom]
  exact Over.w (postcomp p q)

/-- **HTT Remark 4.2.2.5.** The relative fat undercategory of a coCartesian
parameter diagram in a Cartesian fibration has Cartesian projection to the
original base. -/
theorem isCartesianFibration_structureMap (hK : IsCocartesianFibration K.hom)
    (p : K ⟶ X) (hX : IsCartesianFibration X.hom) :
    IsCartesianFibration (obj p).hom := by
  let q : X ⟶ Over.mk (𝟙 S) := Over.mkIdTerminal.from X
  have hq : IsCartesianFibration q.left := by
    have eq : q.left = X.hom := by simpa using Over.w q
    rw [eq]
    exact hX
  rw [← postcomp_identityTargetIso_hom p q]
  exact isCartesianFibration_comp (isCartesianFibration_postcomp hK p q hq).1
    (isCartesianFibration_of_isIso (identityTargetIso (p ≫ q)).hom)

end

end HigherToposTheory.ParametrizedFatUndercategory
