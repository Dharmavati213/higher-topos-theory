module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter3.CartesianEquivalences
public import HigherToposTheory.Chapter3.MarkedExteriorProductHomotopy
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure

/-!
# Flat marking and Cartesian equivalences over the point

The flat marking of a simplicial map over the point is a Cartesian equivalence
exactly when the original map is a categorical equivalence. This identifies
the terminal-base test used in
[HTT Remark 3.1.4.5, printed p. 162](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
The flat tensor over any base is the exterior product followed by transport
along the point-product isomorphism. At the marked tensor unit over the point,
the right unitor identifies this actual tensor with the minimally marked map.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The minimally marked simplicial set over the point. -/
abbrev flatOverPoint (K : SSet.{u}) : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (flat.obj K) (stdSimplex.isTerminalObj₀.from K)

/-- The minimally marked map over the point induced by a simplicial map. -/
def flatOverPointMap {A B : SSet.{u}} (f : A ⟶ B) : flatOverPoint A ⟶ flatOverPoint B :=
  Over.homMk (flat.map f) (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The functor sending a simplicial set to its minimal marking over the point. -/
def flatOverPointFunctor : SSet.{u} ⥤ MarkedSSetOver (Δ[0] : SSet.{u}) where
  obj := flatOverPoint
  map := flatOverPointMap
  map_id K := Over.OverMorphism.ext (flat.map_id K)
  map_comp f g := Over.OverMorphism.ext (flat.map_comp f g)

/-- The projection from the product with the point on the left is an isomorphism. -/
def pointProductIso (S : SSet.{u}) : (Δ[0] : SSet.{u}) ⊗ S ≅ S where
  hom := snd _ _
  inv := lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := lift_snd _ _

/-- The flat simplicial tensor with a fixed marked object over a base. -/
noncomputable def flatTensorOver {S : SSet.{u}} (X : MarkedSSetOver S) :
    SSet.{u} ⥤ MarkedSSetOver S :=
  flatOverPointFunctor ⋙ exteriorProduct X ⋙ Over.map (sharp.map (pointProductIso S).hom)

/-- The structure map of the flat tensor is the original structure map after the
second projection. -/
theorem flatTensorOver_obj_hom {S : SSet.{u}} (X : MarkedSSetOver S) (K : SSet.{u}) :
    ((flatTensorOver X).obj K).hom.hom = snd K X.left.obj ≫ X.hom.hom := by
  change (_ ⊗ₘ _) ≫ snd _ _ = _
  exact tensorHom_snd _ _

/-- The flat tensor acts on underlying maps by an actual product with the identity. -/
theorem flatTensorOver_map_hom {S : SSet.{u}} (X : MarkedSSetOver S)
    {K L : SSet.{u}} (f : K ⟶ L) :
    ((flatTensorOver X).map f).left.hom = f ▷ X.left.obj := rfl

/-- The marked tensor unit over the point. -/
abbrev tensorUnitOverPoint : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (𝟙_ MarkedSSet.{u}) (stdSimplex.isTerminalObj₀.from _)

/-- With the tensor unit as fixed factor, the right unitor identifies the flat tensor
with the functor giving the minimal marking over the point. -/
noncomputable def flatTensorOverUnitIso :
    flatTensorOver tensorUnitOverPoint.{u} ≅ flatOverPointFunctor.{u} :=
  NatIso.ofComponents
    (fun K ↦ Over.isoMk (ρ_ (flat.obj K)) (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    (fun {K L} f ↦ Over.OverMorphism.ext (by
      change (flat.map f ▷ 𝟙_ MarkedSSet.{u}) ≫ (ρ_ (flat.obj L)).hom =
        (ρ_ (flat.obj K)).hom ≫ flat.map f
      exact MonoidalCategory.rightUnitor_naturality (flat.map f)))

/-- Over the point, the flat mapping object from a minimally marked source
identifies with the ordinary simplicial exponential. -/
noncomputable def flatMapOverFlatPointIso (A : SSet.{u}) (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (flatMapOver (flatOverPoint A) Y : SSet.{u}) ≅ (ihom A).obj Y.left.obj :=
  (Subcomplex.eqToIso (flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀ _ _) ≪≫
    Subcomplex.topIso _) ≪≫
    (Subcomplex.eqToIso (ihomSubcomplex_flat_eq_top A Y.left) ≪≫ Subcomplex.topIso _)

private theorem flatMapOverFlatPointIso_hom (A : SSet.{u})
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (flatMapOverFlatPointIso A Y).hom =
      (flatMapOver (flatOverPoint A) Y).ι ≫ (ihomSubcomplex (flat.obj A) Y.left).ι := by
  simp only [flatMapOverFlatPointIso, Iso.trans_hom, Subcomplex.eqToIso_hom,
    Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]
  rfl

private theorem uncurry_comp_flatMapOverFlatPointIso {K A : SSet.{u}}
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) (g : K ⟶ (flatMapOver (flatOverPoint A) Y : SSet.{u})) :
    uncurry (g ≫ (flatMapOverFlatPointIso A Y).hom) =
      (β_ A K).hom ≫ (flatMapOverEquiv K (flatOverPoint A) Y g).1.hom := by
  have h := flatMapEquiv_symm_ι K (flat.obj A) Y.left
    (flatMapOverEquiv K (flatOverPoint A) Y g).1
  rw [flatMapOverEquiv_apply_coe] at h
  change (flatMapEquiv K (flat.obj A) Y.left).symm
    (flatMapEquiv K (flat.obj A) Y.left (g ≫ (flatMapOver (flatOverPoint A) Y).ι)) ≫
    (ihomSubcomplex (flat.obj A) Y.left).ι = _ at h
  rw [Equiv.symm_apply_apply] at h
  apply curry_injective
  rw [curry_uncurry, flatMapOverFlatPointIso_hom, ← Category.assoc, h]
  rfl

/-- The exponential comparison carries precomposition by a minimally marked
map to ordinary precomposition by its underlying simplicial map. -/
theorem flatMapOverFlatPointIso_precomp {A B : SSet.{u}} (f : A ⟶ B)
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    flatMapOverPrecomp (flatOverPointMap f) Y ≫ (flatMapOverFlatPointIso A Y).hom =
      (flatMapOverFlatPointIso B Y).hom ≫ (pre f).app Y.left.obj := by
  let K : SSet.{u} := flatMapOver (flatOverPoint B) Y
  have h := congrArg MarkedSSet.Hom.hom
    (flatMapOverEquiv_comp_precomp (flatOverPointMap f) Y (𝟙 K))
  simp only [Category.id_comp, comp_hom, whiskerLeft_hom] at h
  apply uncurry_injective
  rw [← Category.id_comp (flatMapOverPrecomp (flatOverPointMap f) Y), Category.assoc,
    ← Category.assoc, uncurry_comp_flatMapOverFlatPointIso, uncurry_pre_app,
    ← Category.id_comp (flatMapOverFlatPointIso B Y).hom, uncurry_comp_flatMapOverFlatPointIso]
  simp only [Category.id_comp]
  erw [h]
  let eval : K ⊗ B ⟶ Y.left.obj := (flatMapOverEquiv K (flatOverPoint B) Y (𝟙 K)).1.hom
  change (β_ A K).hom ≫ (K ◁ f) ≫ eval = (f ▷ K) ≫ (β_ B K).hom ≫ eval
  exact (BraidedCategory.braiding_naturality_left_assoc f K eval).symm

/-- A minimally marked map over the point is a Cartesian equivalence exactly
when the original simplicial map is a categorical equivalence. -/
theorem isCartesianEquivalence_flatOverPointMap_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsCartesianEquivalence (flatOverPointMap f) ↔ SimplicialMap.IsCategoricalEquivalence f := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    SSet.categoricalEquivalences_iff_pre]
  have compare (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
      SSet.categoricalEquivalences (flatMapOverPrecomp (flatOverPointMap f) Y) ↔
        SSet.categoricalEquivalences ((pre f).app Y.left.obj) :=
    SSet.categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk (flatMapOverFlatPointIso B Y) (flatMapOverFlatPointIso A Y)
        (flatMapOverFlatPointIso_precomp f Y))
  constructor
  · intro h Q _
    let p : Q ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from Q
    let hp : IsCartesianFibration p := isCartesianFibration_toPoint Q
    let Y := MarkedSSetOver.mk (natural p hp) p
    have hmap : SimplicialMap.IsCategoricalEquivalence (flatMapOverPrecomp (flatOverPointMap f) Y) :=
      h p hp
    exact (compare Y).1 ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hmap)
  · intro h Q p hp
    let : InnerFibration p := hp.innerFibration
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : Q.Quasicategory := quasicategory_of_innerFibration p
    let Y := MarkedSSetOver.mk (natural p hp) p
    have hmap := (compare Y).2 (h Q)
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hmap

/-- The actual flat tensor with the unit over the point detects categorical equivalences. -/
theorem isCartesianEquivalence_flatTensorOverUnit_map_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsCartesianEquivalence ((flatTensorOver tensorUnitOverPoint.{u}).map f) ↔
      SimplicialMap.IsCategoricalEquivalence f := by
  rw [← isCartesianEquivalence_flatOverPointMap_iff f]
  let e := flatTensorOverUnitIso.{u}
  let W := cartesianEquivalences (Δ[0] : SSet.{u})
  let : W.RespectsIso := respectsIso_of_isStableUnderComposition (by
    intro X Y g hg
    let : IsIso g := hg
    exact isCartesianEquivalence_of_isIso g)
  exact W.arrow_mk_iso_iff (Arrow.isoMk (e.app A) (e.app B) (e.hom.naturality f))

/-- The collapse of the standard interval is a weak homotopy equivalence whose flat
tensor with the marked unit over the point is not a Cartesian equivalence. -/
theorem intervalCollapse_flatTensorOverUnit_counterexample :
    let f := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
    simplicialGeometricWeakEquivalences f ∧
      ¬ IsCartesianEquivalence ((flatTensorOver tensorUnitOverPoint.{u}).map f) :=
  ⟨simplicialGeometricWeakEquivalences_stdSimplex _,
    fun h ↦ SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
      ((isCartesianEquivalence_flatTensorOverUnit_map_iff _).1 h)⟩

end HigherToposTheory.MarkedSSet
