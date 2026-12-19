module

public import HigherToposTheory.Chapter2.CovariantModelStructure
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Covariant equivalences and overcategories

[HTT Lemma 4.1.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=252)
(April 9, 2017, printed pp. 234–235). The projection from the overcategory at a
vertex of a quasicategory preserves covariant equivalences by pullback.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}} {P Q R : Over S}

private theorem covariantHEquivalences_iff_coneMap (f : P ⟶ Q) :
    covariantHEquivalences S f ↔
      SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor S).map f) :=
  covariantHEquivalences_iff f

/-- Covariant equivalences compose in the slice. -/
theorem covariantHEquivalences_comp {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : covariantHEquivalences S f) (hg : covariantHEquivalences S g) :
    covariantHEquivalences S (f ≫ g) := by
  rw [covariantHEquivalences_iff_coneMap] at hf hg ⊢
  rw [Functor.map_comp]
  exact hf.comp hg

private theorem covariantHEquivalences_of_precomp {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : covariantHEquivalences S f) (hfg : covariantHEquivalences S (f ≫ g)) :
    covariantHEquivalences S g := by
  rw [covariantHEquivalences_iff_coneMap] at hf hfg ⊢
  rw [Functor.map_comp] at hfg
  exact hf.of_precomp hfg

/-- A covariant equivalence can be cancelled from the right of a composite. -/
theorem covariantHEquivalences_of_postcomp {f : P ⟶ Q} {g : Q ⟶ R}
    (hg : covariantHEquivalences S g) (hfg : covariantHEquivalences S (f ≫ g)) :
    covariantHEquivalences S f := by
  rw [covariantHEquivalences_iff_coneMap] at hg hfg ⊢
  rw [Functor.map_comp] at hfg
  exact hg.of_postcomp hfg

/-- A map over the base whose underlying map lifts against all monomorphisms
is a covariant equivalence. -/
theorem covariantHEquivalences_of_rlp_monomorphisms (f : P ⟶ Q)
    (hf : (monomorphisms SSet.{u}).rlp f.left) : covariantHEquivalences S f := by
  let i : (⊥_ SSet.{u}) ⟶ Q.left := initial.to _
  have hl : HasLiftingProperty i f.left := hf _ inferInstance
  let square : CommSq (initial.to P.left) i f.left (𝟙 Q.left) := ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := (hl.sq_hasLift square).exists_lift
  let s : Q ⟶ P :=
    Over.homMk l.l (by rw [← f.w, ← Category.assoc, l.fac_right, Category.id_comp])
  have hs : covariantHEquivalences S s :=
    covariantHEquivalences_of_isLeftAnodyne s ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
      (leftAnodyneExtensions_of_section hf l.l l.fac_right))
  apply covariantHEquivalences_of_precomp hs
  rw [show s ≫ f = 𝟙 Q from Over.OverMorphism.ext l.fac_right, covariantHEquivalences_iff_coneMap,
    (simplicialRelativeLeftConeFunctor S).map_id]
  exact SimplicialMap.IsCategoricalEquivalence.id _

/-- A left fibration between left fibrations that is a covariant equivalence
is a trivial Kan fibration. Reverse simplices to apply the contravariant test
on its strict vertex fibers. -/
private theorem rlp_monomorphisms_of_covariantHEquivalences_of_leftFibrations (f : P ⟶ Q)
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) (hfib : leftFibrations f.left)
    (hf : covariantHEquivalences S f) : (monomorphisms SSet.{u}).rlp f.left := by
  let F := overOpFunctor S
  have hp' : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hq' : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).1 hq
  have hfib' : rightFibrations (F.map f).left := (leftFibrations_iff_op_rightFibrations _).1 hfib
  have heq := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (F.map f) hp' hq' (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  apply (rlp_monomorphisms_op_iff f.left).1
  refine rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap
    (F.obj P).hom (F.obj Q).hom (F.map f).left (F.map f).w hfib' fun v ↦ ?_
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (F.obj Q).hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hq' v
  exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
    (rightFibrations.of_isPullback
      (isPullback_vertexFiberMap (F.obj P).hom (F.obj Q).hom (F.map f).left (F.map f).w v) hfib')
    (heq v)

/-- Pullback along a proper map preserves covariant equivalences. Replace the target
by a left fibration and factor the induced map into that replacement. Properness
preserves both left anodyne maps, and the left fibration between replacements
is a trivial Kan fibration, which is also preserved by pullback. -/
theorem covariantHEquivalences_pullback_of_isProper {T : SSet.{u}} (p : T ⟶ S)
    (hp : IsProper p) (f : P ⟶ Q) (hf : covariantHEquivalences S f) :
    covariantHEquivalences T ((Over.pullback p).map f) := by
  let G := factorizationData leftAnodyneExtensions leftFibrations Q.hom
  let Q' := Over.mk G.p
  let j : Q ⟶ Q' := Over.homMk G.i G.fac
  let F := factorizationData leftAnodyneExtensions leftFibrations (f.left ≫ j.left)
  let P' := Over.mk (F.p ≫ Q'.hom)
  let i : P ⟶ P' := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Q'.hom = P.hom
    rw [← Category.assoc, F.fac, Category.assoc, j.w, f.w])
  let g : P' ⟶ Q' := Over.homMk F.p rfl
  have fac : i ≫ g = f ≫ j := Over.OverMorphism.ext F.fac
  have hi : IsLeftAnodyne i.left := (isLeftAnodyne_iff_leftAnodyneExtensions _).2 F.hi
  have hj : IsLeftAnodyne j.left := (isLeftAnodyne_iff_leftAnodyneExtensions _).2 G.hi
  have hg : covariantHEquivalences S g := by
    apply covariantHEquivalences_of_precomp (covariantHEquivalences_of_isLeftAnodyne i hi)
    rw [fac]
    exact covariantHEquivalences_comp hf (covariantHEquivalences_of_isLeftAnodyne j hj)
  have hr := rlp_monomorphisms_of_covariantHEquivalences_of_leftFibrations g
    (leftFibrations.comp_mem _ _ F.hp G.hp) G.hp F.hp hg
  let B := Over.pullback p
  have hProper := (isProper_iff_preserves_isLeftAnodyne p).1 hp
  have hi' := covariantHEquivalences_of_isLeftAnodyne (B.map i) (hProper i hi)
  have hj' := covariantHEquivalences_of_isLeftAnodyne (B.map j) (hProper j hj)
  have hg' : covariantHEquivalences T (B.map g) := by
    apply covariantHEquivalences_of_rlp_monomorphisms
    exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_baseChangeMap g.w p) hr
  apply covariantHEquivalences_of_postcomp hj'
  rw [← B.map_comp, ← fac, B.map_comp]
  exact covariantHEquivalences_comp hi' hg'

/-- **HTT Lemma 4.1.2.17.** A covariant equivalence over a quasicategory `C`
induces a covariant equivalence between the pullbacks to `C_{/c}` along the
overcategory projection at any vertex `c`. -/
theorem covariantHEquivalences_pullback_overcategoryProjection {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) {X Y : Over C} (f : X ⟶ Y) (hf : covariantHEquivalences C f) :
    covariantHEquivalences (simplicialOvercategory (SSet.const c : Δ[0] ⟶ C))
      ((Over.pullback (simplicialOvercategoryProjection (SSet.const c : Δ[0] ⟶ C))).map f) :=
  covariantHEquivalences_pullback_of_isProper _
    (isProper_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection _)) f hf

end

end HigherToposTheory
