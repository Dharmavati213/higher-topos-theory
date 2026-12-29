module

import HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections

/-!
A diagram in the functor simplicial set of a nonterminal parameter simplex
varies as the identity in that parameter. Its fat cone is checked on a
proper parameter face, under postcomposition, and at a vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

namespace HigherToposTheory.Examples.ParametrizedFatUndercategorySections

noncomputable section

private abbrev S : SSet := Δ[2]
private abbrev K : SSet := Δ[1]
private abbrev A : SSet := Δ[1]

private def q : K ⟶ (ihom S).obj S := curry (fst S K)

private def a : A ⟶ fatUndercategory q :=
  (fatUndercategoryHomEquiv q A).symm ⟨curry (fst S (fatJoin K A)), by
    apply uncurry_injective
    rw [q, uncurry_natural_left, uncurry_curry, uncurry_curry, whiskerLeft_fst]⟩

private def face : (Δ[1] : SSet) ⟶ S := SSet.stdSimplex.map (SimplexCategory.δ 1)

private def vertex : (Δ[0] : SSet) ⟶ S :=
  SSet.stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1)

private def p : S ⟶ (Δ[3] : SSet) := SSet.stdSimplex.map (SimplexCategory.δ 2)

example :
    sectionHomEquivOver q face A (a ≫ fatUndercategoryPostcomp q ((pre face).app S)) =
      probeRestriction A face ≫ sectionHomEquiv q A a :=
  sectionHomEquivOver_restrict q face a

example :
    sectionHomEquiv (q ≫ (ihom S).map p) A (a ≫ fatUndercategoryPostcomp q ((ihom S).map p)) =
      sectionHomEquiv q A a ≫ postcomp (parameterHomEquiv S K S q) (constantShapeMap S p) ≫
        eqToHom (congrArg obj (parameterHomEquiv_postcomp q p).symm) :=
  sectionHomEquiv_postcomp q p a

private def aFace : A ⟶ fatUndercategory (q ≫ (pre face).app S) :=
  a ≫ fatUndercategoryPostcomp q ((pre face).app S)

example :
    sectionHomEquivOver q face Δ[0] (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ aFace) =
      probeMap face (SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ sectionHomEquivOver q face A aFace :=
  sectionHomEquivOver_precomp q face _ aFace

example :
    sectionHomEquivOver (q ≫ (ihom S).map p) face A
      (aFace ≫ fatUndercategoryChange (q ≫ (pre face).app S) (𝟙 K) ((ihom Δ[1]).map p)
        ((Category.id_comp _).trans (parameterPostcomp_restrict q face p))) =
      sectionHomEquivOver q face A aFace ≫ postcomp (parameterHomEquiv S K S q) (constantShapeMap S p) ≫
        eqToHom (congrArg obj (parameterHomEquiv_postcomp q p).symm) :=
  sectionHomEquivOver_postcomp q face p aFace

example :
    constantShapeDiagramAtVertex (sectionExtensionFamily q
      (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ a)) vertex =
    SSet.stdSimplex.isTerminalObj₀.from (fatJoin K Δ[0]) ≫ vertex := by
  rw [sectionExtensionFamily_atVertex, fatUndercategoryHomEquiv_naturality, uncurry_natural_left]
  have h : (fatUndercategoryHomEquiv q A a).val = curry (fst S (fatJoin K A)) := by
    rw [a, Equiv.apply_symm_apply]
  rw [h, uncurry_curry, whiskerLeft_fst, lift_fst]

end

end HigherToposTheory.Examples.ParametrizedFatUndercategorySections
