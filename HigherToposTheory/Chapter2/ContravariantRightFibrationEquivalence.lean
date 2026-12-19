module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.CofinalRestriction
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-!
# Contravariant equivalences of right fibrations

[HTT Corollary 2.2.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=104)
(April 9, 2017, printed p. 86). A map of right fibrations over an arbitrary
simplicial base is a contravariant equivalence if it is an equivalence on
the strict pullback fibers of the original maps.
-/

public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {S : SSet.{u}} {P Q R : Over S}

private theorem contravariantHEquivalences_of_comp {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : contravariantHEquivalences S f) (hg : contravariantHEquivalences S g) :
    contravariantHEquivalences S (f ≫ g) := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hf hg ⊢
  rw [← simplicialRelativeLeftConeFunctor_map, Functor.map_comp, Functor.map_comp]
  exact hf.comp hg

private theorem contravariantHEquivalences_of_precomp {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : contravariantHEquivalences S f) (hfg : contravariantHEquivalences S (f ≫ g)) :
    contravariantHEquivalences S g := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hf hfg ⊢
  rw [← simplicialRelativeLeftConeFunctor_map, Functor.map_comp, Functor.map_comp] at hfg
  exact hf.of_precomp hfg

private theorem contravariantHEquivalences_id (P : Over S) :
    contravariantHEquivalences S (𝟙 P) := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff,
    ← simplicialRelativeLeftConeFunctor_map]
  let F := overOpFunctor S ⋙ simplicialRelativeLeftConeFunctor S.op
  change SimplicialMap.IsCategoricalEquivalence (F.map (𝟙 P))
  rw [F.map_id]
  exact SimplicialMap.IsCategoricalEquivalence.id _

/-- A trivial Kan fibration over any base is an equivalence in the printed
contravariant sense. -/
theorem contravariantHEquivalences_of_rlp_monomorphisms (f : P ⟶ Q)
    (hf : (monomorphisms SSet.{u}).rlp f.left) : contravariantHEquivalences S f := by
  let i : (⊥_ SSet.{u}) ⟶ Q.left := initial.to _
  have hs' : HasLiftingProperty i f.left := hf _ inferInstance
  let square : CommSq (initial.to P.left) i f.left (𝟙 Q.left) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := (hs'.sq_hasLift square).exists_lift
  let s := l.l
  have hs : s ≫ f.left = 𝟙 _ := l.fac_right
  let r : Q ⟶ P := Over.homMk s (by rw [← f.w, ← Category.assoc, hs, Category.id_comp])
  have hr : contravariantHEquivalences S r :=
    contravariantHEquivalences_of_isRightAnodyne _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyneExtensions_of_section hf s hs))
  apply contravariantHEquivalences_of_precomp hr
  have hrf : r ≫ f = 𝟙 Q := Over.OverMorphism.ext hs
  rw [hrf]
  exact contravariantHEquivalences_id Q

private theorem strictFiberMap_eq_pullback_left (f : P ⟶ Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiberMap P.hom Q.hom f.left f.w v = ((Over.pullback v).map f).left := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A pointwise equivalence between right fibrations over an arbitrary base
induces a categorical equivalence of the actual reversed relative cones. -/
theorem contravariantHEquivalences_of_rightFibrationPointwiseEquivalence
    (f : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : RightFibrationPointwiseEquivalence f) : contravariantHEquivalences S f := by
  have h (v : (Δ[0] : SSet.{u}) ⟶ S) : IsIso (toKanHomotopyCategory.map ((Over.pullback v).map f).left) := by
    rw [← strictFiberMap_eq_pullback_left]
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hf v))
  obtain ⟨M, a, g, fac, _, ha, hg⟩ := factors_rightFibration_comparison f hp hq h
  rw [← fac]
  exact contravariantHEquivalences_of_comp
    (contravariantHEquivalences_of_isRightAnodyne _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 ha))
    (contravariantHEquivalences_of_rlp_monomorphisms g hg)

end HigherToposTheory
