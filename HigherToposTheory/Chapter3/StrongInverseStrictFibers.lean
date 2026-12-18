module

public import HigherToposTheory.Chapter3.CoherentSliceBaseChange
public import HigherToposTheory.Chapter3.MarkedStrongHomotopy
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter3.MarkedSliceAdjunctions

/-!
# Strong homotopy inverses on strict fibers

The marked strong homotopies in clause (2) of
[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
supply coherent cylinders on the underlying slice maps. Restricting the cylinders
to the actual pullbacks proves clause (3).
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

private theorem exists_coherentCylinder_forgetOver {S : SSet.{u}} {X Y : MarkedSSetOver S}
    {f g : X ⟶ Y} (h : StronglyHomotopic f g) :
    ∃ H : ((forgetOver S).obj X).left ⊗ coherentIso.{u} ⟶ ((forgetOver S).obj Y).left,
      H ≫ ((forgetOver S).obj Y).hom = fst _ _ ≫ ((forgetOver S).obj X).hom ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = ((forgetOver S).map f).left ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = ((forgetOver S).map g).left := by
  obtain ⟨k, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso f g).1 h
  let F := flatMapOverEquiv coherentIso.{u} X Y k
  let H : coherentIso.{u} ⊗ X.left.obj ⟶ Y.left.obj := F.1.hom
  have endpoint (j : coherentIso.{u} _⦋0⦌) (a : X ⟶ Y)
      (ha : SSet.const j ≫ k = flatMapOverVertexEquiv X Y a) :
      lift (𝟙 X.left.obj) (SSet.const j) ≫ (β_ X.left.obj coherentIso.{u}).hom ≫ H =
        a.left.hom := by
    have hF := flatMapOverEquiv_comp_parameter X Y (SSet.const j : (Δ[0] : SSet.{u}) ⟶ _) k
    rw [ha, flatMapOverEquiv_vertex] at hF
    have hFamily : ((SSet.const j : (Δ[0] : SSet.{u}) ⟶ _) ▷ X.left.obj) ≫ H =
        snd _ _ ≫ a.left.hom := by
      have hUnderlying := (congrArg Hom.hom hF).symm
      simp only [comp_hom, whiskerRight_hom, snd_hom] at hUnderlying
      exact hUnderlying
    let point := stdSimplex.isTerminalObj₀.from X.left.obj
    have hLift : lift (𝟙 X.left.obj) (SSet.const j) ≫ (β_ X.left.obj coherentIso.{u}).hom =
        lift point (𝟙 X.left.obj) ≫ (SSet.const j ▷ X.left.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp
    rw [← Category.assoc, hLift, Category.assoc, hFamily,
      ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  refine ⟨(β_ X.left.obj coherentIso.{u}).hom ≫ H, ?_,
    endpoint coherentIso.x₀ f h₀, endpoint coherentIso.x₁ g h₁⟩
  change ((β_ X.left.obj coherentIso.{u}).hom ≫ H) ≫ Y.hom.hom =
      fst _ _ ≫ X.hom.hom
  have hBase : H ≫ Y.hom.hom = snd _ _ ≫ X.hom.hom := congrArg Hom.hom F.2
  rw [Category.assoc, hBase, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]

variable {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
variable {hp : IsCartesianFibration p} {hq : IsCartesianFibration q}

/-- A marked strong homotopy inverse induces a categorical equivalence on the actual
pullback over any quasicategory mapping to the base. -/
theorem isCategoricalEquivalence_baseChangeMap_of_strongInverse [T.Quasicategory] (t : T ⟶ S)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p)
    (hX : StronglyHomotopic (f ≫ r) (𝟙 _)) (hY : StronglyHomotopic (r ≫ f) (𝟙 _)) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) t) := by
  let F := forgetOver S
  obtain ⟨HX, hBX, hX₀, hX₁⟩ := exists_coherentCylinder_forgetOver hX
  obtain ⟨HY, hBY, hY₀, hY₁⟩ := exists_coherentCylinder_forgetOver hY
  have he := SimplicialSliceCylinder.isCategoricalEquivalence_pullback_of_coherentInverse
    t hp hq (F.map f) (F.map r) HX HY hBX hBY
    (by simpa only [Functor.map_comp] using hX₀)
    (hX₁.trans (congrArg Over.Hom.left (F.map_id _)))
    (by simpa only [Functor.map_comp] using hY₀)
    (hY₁.trans (congrArg Over.Hom.left (F.map_id _)))
  -- Both pullback maps are defined by the same lift of the two projections.
  exact he

/-- The implication (2) ⇒ (3) of HTT Proposition 3.1.3.5 for the naturally marked
Cartesian fibrations over an arbitrary simplicial set. -/
theorem isCategoricalEquivalence_vertexFiber_of_strongInverse
    (s : (Δ[0] : SSet.{u}) ⟶ S)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p)
    (hX : StronglyHomotopic (f ≫ r) (𝟙 _)) (hY : StronglyHomotopic (r ≫ f) (𝟙 _)) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact isCategoricalEquivalence_baseChangeMap_of_strongInverse s f r hX hY

/-- If the actual pullback of the comparison is a categorical equivalence,
then so is the actual pullback of its chosen strong left inverse. -/
theorem isCategoricalEquivalence_inverseBaseChange_of_strongLeftInverse [T.Quasicategory]
    (t : T ⟶ S)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p)
    (hX : StronglyHomotopic (f ≫ r) (𝟙 _))
    (hf : SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) t)) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := r.left.hom) (congrArg Hom.hom (Over.w r)) t) := by
  let F := forgetOver S
  obtain ⟨H, hBase, h₀, h₁⟩ := exists_coherentCylinder_forgetOver hX
  exact SimplicialSliceCylinder.isCategoricalEquivalence_pullback_inverse_of_coherentLeftInverse
    t hp (F.map f) (F.map r) H hBase
    (by simpa only [Functor.map_comp] using h₀)
    (h₁.trans (congrArg Over.Hom.left (F.map_id _))) hf

/-- The chosen strong left inverse induces categorical equivalences on the
strict vertex fibers where the original comparison does. -/
theorem isCategoricalEquivalence_inverseVertexFiber_of_strongLeftInverse
    (s : (Δ[0] : SSet.{u}) ⟶ S)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p)
    (hX : StronglyHomotopic (f ≫ r) (𝟙 _))
    (hf : SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s)) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := r.left.hom) (congrArg Hom.hom (Over.w r)) s) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact isCategoricalEquivalence_inverseBaseChange_of_strongLeftInverse s f r hX hf

end HigherToposTheory.MarkedSSet
