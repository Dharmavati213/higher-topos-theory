module

public import HigherToposTheory.Chapter3.CartesianPushoutProducts
public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import all HigherToposTheory.Chapter3.CartesianEquivalenceSaturation
public import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
public import HigherToposTheory.Chapter3.SharpMarkingOverPoint

/-!
# Sharp simplicial compatibility of the Cartesian model

[HTT Corollary 3.1.4.4, printed p. 162](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
The simplicial parameter is maximally marked. Its exterior product over the point
with a marked object over `S` is transported along `Δ[0] × S ≅ S`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

/-- Maximal marking viewed over the simplicial point. -/
@[expose] def sharpOverPointFunctor : SSet.{u} ⥤ MarkedSSetOver (Δ[0] : SSet.{u}) where
  obj := sharpOverPoint
  map := sharpOverPointMap
  map_id K := Over.OverMorphism.ext (sharp.map_id K)
  map_comp a b := Over.OverMorphism.ext (sharp.map_comp a b)

/-- Postcomposition with the projection from the product with the point. -/
abbrev pointProductTransport (S : SSet.{u}) :=
  Over.map (sharp.map (pointProductIso S).hom)

/-- The actual sharp tensor, with the simplicial parameter on the left. -/
@[expose] def sharpTensorBifunctor (S : SSet.{u}) : SSet.{u} ⥤ MarkedSSetOver S ⥤ MarkedSSetOver S :=
  sharpOverPointFunctor ⋙ exteriorProductBifunctor _ S ⋙
    (Functor.whiskeringRight _ _ _).obj (pointProductTransport S)

/-- The underlying tensor projects to the original marked object and then to the base. -/
theorem sharpTensor_obj_hom (K : SSet.{u}) (X : MarkedSSetOver S) :
    (((sharpTensorBifunctor S).obj K).obj X).hom.hom = snd K X.left.obj ≫ X.hom.hom := by
  change (_ ⊗ₘ _) ≫ snd _ _ = _
  exact tensorHom_snd _ _

private theorem sharpTensor_obj_hom_marked (K : SSet.{u}) (X : MarkedSSetOver S) :
    (((sharpTensorBifunctor S).obj K).obj X).hom = snd (sharp.obj K) X.left ≫ X.hom :=
  MarkedSSet.hom_ext (sharpTensor_obj_hom K X)

private def sharpTensorHomFamilyEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (((sharpTensorBifunctor S).obj K).obj X ⟶ Y) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} where
  toFun f := ⟨f.left, (Over.w f).trans (sharpTensor_obj_hom_marked K X)⟩
  invFun φ := Over.homMk φ.1 (φ.2.trans (sharpTensor_obj_hom_marked K X).symm)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

/-- Maps out of the sharp tensor are simplicial families in the actual sharp mapping space. -/
def sharpTensorHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃ (((sharpTensorBifunctor S).obj K).obj X ⟶ Y) :=
  (sharpMapOverEquiv K X Y).trans (sharpTensorHomFamilyEquiv K X Y).symm

/-- The sharp cotensor imposes the constant-base condition on the marked exponential. -/
abbrev sharpCotensorOver (K : SSet.{u}) (Y : MarkedSSetOver S) : MarkedSSetOver S :=
  Over.mk (pullback.snd ((ihom (sharp.obj K)).map Y.hom)
    (MonoidalClosed.curry (snd (sharp.obj K) (sharp.obj S))))

/-- The same simplicial families are represented by the relative sharp cotensor. -/
def sharpCotensorOverHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃ (X ⟶ sharpCotensorOver K Y) :=
  (sharpMapOverEquiv K X Y).trans (cotensorHomEquiv (sharp.obj K) X Y).symm

/-- The two representing maps have the same transpose on the original marked tensor. -/
theorem sharpCotensorOverHomEquiv_uncurry (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    MonoidalClosed.uncurry ((sharpCotensorOverHomEquiv K X Y g).left ≫ pullback.fst _ _) =
      (sharpTensorHomEquiv K X Y g).left := by
  change (cotensorHomEquiv (sharp.obj K) X Y
    ((cotensorHomEquiv (sharp.obj K) X Y).symm (sharpMapOverEquiv K X Y g))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Restriction in the parameter is precomposition by the sharp tensor map. -/
theorem sharpTensorHomEquiv_comp_parameter {K L : SSet.{u}} (j : K ⟶ L)
    (X Y : MarkedSSetOver S) (g : L ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpTensorHomEquiv K X Y (j ≫ g) =
      ((sharpTensorBifunctor S).map j).app X ≫ sharpTensorHomEquiv L X Y g := by
  apply Over.OverMorphism.ext
  exact sharpFamilyEquiv_parameter j X Y g

private theorem sharpTensorHomEquiv_symm_comp_parameter {K L : SSet.{u}} (j : K ⟶ L)
    (X Y : MarkedSSetOver S) (f : ((sharpTensorBifunctor S).obj L).obj X ⟶ Y) :
    (sharpTensorHomEquiv K X Y).symm (((sharpTensorBifunctor S).map j).app X ≫ f) =
      j ≫ (sharpTensorHomEquiv L X Y).symm f := by
  have h := sharpTensorHomEquiv_comp_parameter j X Y ((sharpTensorHomEquiv L X Y).symm f)
  rw [Equiv.apply_symm_apply] at h
  exact (Equiv.symm_apply_eq _).2 h.symm

/-- Restriction in the object is precomposition by the sharp tensor of the slice map. -/
theorem sharpTensorHomEquiv_comp_precomp (K : SSet.{u}) {X Y : MarkedSSetOver S} (i : X ⟶ Y)
    (Z : MarkedSSetOver S) (g : K ⟶ (sharpMapOver Y Z : SSet.{u})) :
    sharpTensorHomEquiv K X Z (g ≫ sharpMapOverPrecomp i Z) =
      ((sharpTensorBifunctor S).obj K).map i ≫ sharpTensorHomEquiv K Y Z g := by
  apply Over.OverMorphism.ext
  exact sharpFamilyEquiv_precomp K i Z g

/-- Cotensor restriction along a map of simplicial parameters. -/
def sharpCotensorRestriction {K L : SSet.{u}} (j : K ⟶ L) (Y : MarkedSSetOver S) :
    sharpCotensorOver L Y ⟶ sharpCotensorOver K Y :=
  cotensorRestriction (sharp.map j) Y

/-- Restriction of a sharp family is postcomposition by cotensor restriction. -/
theorem sharpCotensorOverHomEquiv_comp_parameter {K L : SSet.{u}} (j : K ⟶ L)
    (X Y : MarkedSSetOver S) (g : L ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpCotensorOverHomEquiv K X Y (j ≫ g) =
      sharpCotensorOverHomEquiv L X Y g ≫ sharpCotensorRestriction j Y :=
  sharpCotensorHomEquiv_parameter j X Y g

/-- The sharp cotensor acts by postcomposition in the marked exponential and
keeps its projection to the base. -/
@[expose] def sharpCotensorFunctor (S K : SSet.{u}) : MarkedSSetOver S ⥤ MarkedSSetOver S where
  obj := sharpCotensorOver K
  map f := Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ (ihom (sharp.obj K)).map f.left)
      (pullback.snd _ _) (by
        rw [Category.assoc, ← Functor.map_comp, Over.w f, pullback.condition]))
    (pullback.lift_snd _ _ _)
  map_id Y := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [Functor.map_comp]

private def sharpTensorCotensorHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (((sharpTensorBifunctor S).obj K).obj X ⟶ Y) ≃ (X ⟶ sharpCotensorOver K Y) :=
  (sharpTensorHomFamilyEquiv K X Y).trans (cotensorHomEquiv (sharp.obj K) X Y).symm

private theorem sharpTensorCotensorHomEquiv_symm_natural (K : SSet.{u})
    {X X' Y : MarkedSSetOver S} (f : X' ⟶ X) (g : X ⟶ sharpCotensorOver K Y) :
    (sharpTensorCotensorHomEquiv K X' Y).symm (f ≫ g) =
      ((sharpTensorBifunctor S).obj K).map f ≫ (sharpTensorCotensorHomEquiv K X Y).symm g :=
  Over.OverMorphism.ext (cotensorHomEquiv_natural (sharp.obj K) f Y g)

/-- The ordinary adjunction of the original sharp tensor and relative sharp cotensor. -/
def sharpTensorCotensorAdjunction (S K : SSet.{u}) :
    (sharpTensorBifunctor S).obj K ⊣ sharpCotensorFunctor S K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sharpTensorCotensorHomEquiv K
      homEquiv_naturality_left_symm := sharpTensorCotensorHomEquiv_symm_natural K
      homEquiv_naturality_right := fun f g ↦ by
        apply (cotensorHomEquiv (sharp.obj K) _ _).injective
        apply Subtype.ext
        change (cotensorHomEquiv (sharp.obj K) _ _ ((cotensorHomEquiv (sharp.obj K) _ _).symm
          (sharpTensorHomFamilyEquiv K _ _ (f ≫ g)))).1 = _
        rw [Equiv.apply_symm_apply]
        change f.left ≫ g.left = uncurry ((_ ≫ _) ≫ pullback.fst _ _)
        rw [Category.assoc, show ((sharpCotensorFunctor S K).map g).left ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (ihom (sharp.obj K)).map g.left from pullback.lift_fst _ _ _,
          ← Category.assoc]
        let h := (cotensorHomEquiv (sharp.obj K) _ _).symm (sharpTensorHomFamilyEquiv K _ _ f)
        let k := h.left ≫ pullback.fst _ _
        change f.left ≫ g.left = MonoidalClosed.uncurry (k ≫ (ihom (sharp.obj K)).map g.left)
        rw [MonoidalClosed.uncurry_natural_right k g.left]
        have hk : MonoidalClosed.uncurry k = f.left :=
          congrArg Subtype.val (Equiv.apply_symm_apply (cotensorHomEquiv (sharp.obj K) _ _)
            (sharpTensorHomFamilyEquiv K _ _ f))
        rw [hk] }

/-- The tensor-cotensor adjunction identifies the two representations of the
same sharp family. -/
theorem sharpTensorCotensorAdjunction_homEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpTensorCotensorAdjunction S K).homEquiv X Y (sharpTensorHomEquiv K X Y g) =
      sharpCotensorOverHomEquiv K X Y g := by
  rw [sharpTensorCotensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (cotensorHomEquiv (sharp.obj K) X Y).symm
    ((sharpTensorHomFamilyEquiv K X Y) ((sharpTensorHomFamilyEquiv K X Y).symm _)) = _
  rw [Equiv.apply_symm_apply]
  rfl

private local instance : PreservesFiniteProducts sharp.{u} :=
  have := sharpAdjunction.{u}.rightAdjoint_preservesLimits
  inferInstance

attribute [local instance] Functor.OplaxMonoidal.ofChosenFiniteProducts in
private local instance : sharp.{u}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

/-- The sharp tensor of a slice object by a simplicial set. -/
abbrev sharpTensor (K : SSet.{u}) (X : MarkedSSetOver S) :=
  ((sharpTensorBifunctor S).obj K).obj X

/-- Tensoring with the simplicial point gives the original object by the
second projection of the marked product. -/
def sharpTensorPointIso (X : MarkedSSetOver S) : sharpTensor (Δ[0] : SSet.{u}) X ≅ X :=
  let e := (stdSimplex.isTerminalObj₀.isTerminalObj sharp).uniqueUpToIso
    (isTerminalTensorUnit (C := MarkedSSet.{u}))
  Over.isoMk (whiskerRightIso e X.left ≪≫ λ_ X.left) (by
    rw [sharpTensor_obj_hom_marked]
    change e.hom ▷ X.left ≫ (λ_ X.left).hom ≫ X.hom = _
    rw [leftUnitor_hom, whiskerRight_snd_assoc])

/-- The product comparison for maximal marking identifies an iterated sharp tensor
with tensoring by the product of the two parameters. -/
private def sharpTensorAssoc (K T : SSet.{u}) (X : MarkedSSetOver S) :
    sharpTensor (K ⊗ T) X ≅ sharpTensor K (sharpTensor T X) :=
  Over.isoMk (whiskerRightIso (Functor.Monoidal.μIso sharp K T).symm X.left ≪≫
    α_ (sharp.obj K) (sharp.obj T) X.left) (by
    rw [sharpTensor_obj_hom_marked, sharpTensor_obj_hom_marked, sharpTensor_obj_hom_marked]
    change ((Functor.Monoidal.μIso sharp K T).inv ▷ X.left) ≫ (α_ _ _ _).hom ≫
        snd (sharp.obj K) (sharp.obj T ⊗ X.left) ≫ snd (sharp.obj T) X.left ≫ X.hom =
      snd (sharp.obj (K ⊗ T)) X.left ≫ X.hom
    rw [associator_hom_snd_snd_assoc, whiskerRight_snd_assoc])

private theorem sharpTensorAssoc_naturality (K : SSet.{u}) {T U : SSet.{u}}
    (a : T ⟶ U) (X : MarkedSSetOver S) :
    ((sharpTensorBifunctor S).map (K ◁ a)).app X ≫ (sharpTensorAssoc K U X).hom =
      (sharpTensorAssoc K T X).hom ≫ ((sharpTensorBifunctor S).obj K).map
        (((sharpTensorBifunctor S).map a).app X) := by
  apply Over.OverMorphism.ext
  change (sharp.map (K ◁ a) ▷ X.left) ≫
      (Functor.OplaxMonoidal.δ sharp K U ▷ X.left) ≫ (α_ _ _ _).hom =
    ((Functor.OplaxMonoidal.δ sharp K T ▷ X.left) ≫ (α_ _ _ _).hom) ≫
      sharp.obj K ◁ (sharp.map a ▷ X.left)
  rw [Category.assoc, ← associator_naturality_middle, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Functor.OplaxMonoidal.δ_natural_right]

private def sharpTensorSwap (K T : SSet.{u}) (X : MarkedSSetOver S) :
    sharpTensor (K ⊗ T) X ≅ sharpTensor T (sharpTensor K X) :=
  ((sharpTensorBifunctor S).mapIso (β_ K T)).app X ≪≫ sharpTensorAssoc T K X

private theorem sharpTensorSwap_naturality (K : SSet.{u}) {T U : SSet.{u}}
    (a : T ⟶ U) (X : MarkedSSetOver S) :
    ((sharpTensorBifunctor S).map (K ◁ a)).app X ≫ (sharpTensorSwap K U X).hom =
      (sharpTensorSwap K T X).hom ≫ ((sharpTensorBifunctor S).map a).app (sharpTensor K X) := by
  apply Over.OverMorphism.ext
  change (sharp.map (K ◁ a) ▷ X.left) ≫
      (sharp.map (β_ K U).hom ▷ X.left) ≫
      (Functor.OplaxMonoidal.δ sharp U K ▷ X.left) ≫ (α_ _ _ _).hom =
    ((sharp.map (β_ K T).hom ▷ X.left) ≫
      (Functor.OplaxMonoidal.δ sharp T K ▷ X.left) ≫ (α_ _ _ _).hom) ≫
      sharp.map a ▷ (sharp.obj K ⊗ X.left)
  rw [Category.assoc, Category.assoc, ← associator_naturality_left]
  simp only [← comp_whiskerRight_assoc]
  have h : sharp.map (K ◁ a) ≫ sharp.map (β_ K U).hom ≫ Functor.OplaxMonoidal.δ sharp U K =
      sharp.map (β_ K T).hom ≫ Functor.OplaxMonoidal.δ sharp T K ≫ sharp.map a ▷ sharp.obj K := by
    rw [← Functor.map_comp_assoc, BraidedCategory.braiding_naturality_right,
      Functor.map_comp, Category.assoc, Functor.OplaxMonoidal.δ_natural_left]
  exact congrArg (fun f ↦ f ▷ X.left ≫ (α_ _ _ _).hom) h

private def sharpTensorMappingEquiv (K T : SSet.{u}) (X Y : MarkedSSetOver S) :
    (T ⟶ (sharpMapOver (sharpTensor K X) Y : SSet.{u})) ≃
      (T ⟶ (ihom K).obj (sharpMapOver X Y : SSet.{u})) :=
  (sharpTensorHomEquiv T (sharpTensor K X) Y).trans
    (((sharpTensorSwap K T X).symm.homCongr (Iso.refl Y)).trans
      ((sharpTensorHomEquiv (K ⊗ T) X Y).symm.trans ((ihom.adjunction K).homEquiv T _)))

private def sharpCotensorMappingEquiv (K T : SSet.{u}) (X Y : MarkedSSetOver S) :
    (T ⟶ (sharpMapOver X (sharpCotensorOver K Y) : SSet.{u})) ≃
      (T ⟶ (ihom K).obj (sharpMapOver X Y : SSet.{u})) :=
  (sharpTensorHomEquiv T X (sharpCotensorOver K Y)).trans
    (sharpTensorCotensorHomEquiv K (sharpTensor T X) Y).symm |>.trans
      (((sharpTensorAssoc K T X).symm.homCongr (Iso.refl Y)).trans
        ((sharpTensorHomEquiv (K ⊗ T) X Y).symm.trans ((ihom.adjunction K).homEquiv T _)))

private theorem sharpTensorMappingEquiv_natural (K : SSet.{u}) {T U : SSet.{u}}
    (a : T ⟶ U) (X Y : MarkedSSetOver S)
    (g : U ⟶ (sharpMapOver (sharpTensor K X) Y : SSet.{u})) :
    sharpTensorMappingEquiv K T X Y (a ≫ g) = a ≫ sharpTensorMappingEquiv K U X Y g := by
  let f := sharpTensorHomEquiv U (sharpTensor K X) Y g
  let l := (sharpTensorSwap K T X).hom ≫ sharpTensorHomEquiv T (sharpTensor K X) Y (a ≫ g)
  let r := (sharpTensorSwap K U X).hom ≫ f
  have w : l = ((sharpTensorBifunctor S).map (K ◁ a)).app X ≫ r := calc
    l = (sharpTensorSwap K T X).hom ≫ ((sharpTensorBifunctor S).map a).app (sharpTensor K X) ≫ f :=
      congrArg ((sharpTensorSwap K T X).hom ≫ ·) (sharpTensorHomEquiv_comp_parameter a _ Y g)
    _ = ((sharpTensorBifunctor S).map (K ◁ a)).app X ≫ r :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) (sharpTensorSwap_naturality K a X).symm).trans (Category.assoc _ _ _))
  have h := (congrArg (sharpTensorHomEquiv (K ⊗ T) X Y).symm w).trans
    (sharpTensorHomEquiv_symm_comp_parameter (K ◁ a) X Y r)
  change MonoidalClosed.curry ((sharpTensorHomEquiv (K ⊗ T) X Y).symm l) =
    a ≫ MonoidalClosed.curry ((sharpTensorHomEquiv (K ⊗ U) X Y).symm r)
  exact (congrArg (fun b : K ⊗ T ⟶ (sharpMapOver X Y : SSet.{u}) ↦ MonoidalClosed.curry b) h).trans
    (MonoidalClosed.curry_natural_left (A := K) a ((sharpTensorHomEquiv (K ⊗ U) X Y).symm r))

private theorem curry_eq_comp_curry_of_eq (K T U A : SSet.{u}) (a : T ⟶ U)
    (l : K ⊗ T ⟶ A) (r : K ⊗ U ⟶ A) (h : l = K ◁ a ≫ r) :
    MonoidalClosed.curry l = a ≫ MonoidalClosed.curry r := by
  rw [h]
  exact MonoidalClosed.curry_natural_left a r

private theorem sharpCotensorMappingEquiv_apply (K T : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : T ⟶ (sharpMapOver X (sharpCotensorOver K Y) : SSet.{u})) :
    sharpCotensorMappingEquiv K T X Y g = MonoidalClosed.curry
      ((sharpTensorHomEquiv (K ⊗ T) X Y).symm ((sharpTensorAssoc K T X).hom ≫
        (sharpTensorCotensorHomEquiv K (sharpTensor T X) Y).symm
          (sharpTensorHomEquiv T X (sharpCotensorOver K Y) g))) := by
  simp only [sharpCotensorMappingEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id]
  rfl

private theorem sharpCotensorMappingEquiv_natural (K : SSet.{u}) {T U : SSet.{u}}
    (a : T ⟶ U) (X Y : MarkedSSetOver S)
    (g : U ⟶ (sharpMapOver X (sharpCotensorOver K Y) : SSet.{u})) :
    sharpCotensorMappingEquiv K T X Y (a ≫ g) = a ≫ sharpCotensorMappingEquiv K U X Y g := by
  let Z := sharpCotensorOver K Y
  let transpose (V : SSet.{u}) (f : V ⟶ (sharpMapOver X Z : SSet.{u})) :=
    (sharpTensorCotensorHomEquiv K (sharpTensor V X) Y).symm (sharpTensorHomEquiv V X Z f)
  let p := ((sharpTensorBifunctor S).map a).app X
  let l := (sharpTensorAssoc K T X).hom ≫ transpose T (a ≫ g)
  let r := (sharpTensorAssoc K U X).hom ≫ transpose U g
  have ht : transpose T (a ≫ g) = ((sharpTensorBifunctor S).obj K).map p ≫ transpose U g :=
    (congrArg (sharpTensorCotensorHomEquiv K (sharpTensor T X) Y).symm
      (sharpTensorHomEquiv_comp_parameter a X Z g)).trans
        (sharpTensorCotensorHomEquiv_symm_natural K p (sharpTensorHomEquiv U X Z g))
  have w : l = ((sharpTensorBifunctor S).map (K ◁ a)).app X ≫ r := calc
    l = (sharpTensorAssoc K T X).hom ≫ ((sharpTensorBifunctor S).obj K).map p ≫ transpose U g :=
      congrArg ((sharpTensorAssoc K T X).hom ≫ ·) ht
    _ = ((sharpTensorBifunctor S).map (K ◁ a)).app X ≫ r :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ transpose U g) (sharpTensorAssoc_naturality K a X).symm).trans
          (Category.assoc _ _ _))
  have h : (sharpTensorHomEquiv (K ⊗ T) X Y).symm l =
      K ◁ a ≫ (sharpTensorHomEquiv (K ⊗ U) X Y).symm r :=
    (congrArg (sharpTensorHomEquiv (K ⊗ T) X Y).symm w).trans
      (sharpTensorHomEquiv_symm_comp_parameter (K ◁ a) X Y r)
  have hc := curry_eq_comp_curry_of_eq K T U (sharpMapOver X Y) a
    ((sharpTensorHomEquiv (K ⊗ T) X Y).symm l) ((sharpTensorHomEquiv (K ⊗ U) X Y).symm r) h
  rw [sharpCotensorMappingEquiv_apply, sharpCotensorMappingEquiv_apply]
  exact hc

private def mappingIsoOfHomEquiv {A B : SSet.{u}} (e : ∀ T : SSet.{u}, (T ⟶ A) ≃ (T ⟶ B))
    (h : ∀ {T U : SSet.{u}} (a : T ⟶ U) (g : U ⟶ A), e T (a ≫ g) = a ≫ e U g) :
    A ≅ B where
  hom := e A (𝟙 _)
  inv := (e B).symm (𝟙 _)
  hom_inv_id := by
    apply (e A).injective
    rw [h, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← h, Category.comp_id, Equiv.apply_symm_apply]

/-- The sharp mapping object out of a tensor is the simplicial exponential
of the original sharp mapping object. The isomorphism is induced by
transposition of the original families. -/
def sharpTensorMappingIso (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (sharpMapOver (sharpTensor K X) Y : SSet.{u}) ≅ (ihom K).obj (sharpMapOver X Y : SSet.{u}) :=
  mappingIsoOfHomEquiv (fun T ↦ sharpTensorMappingEquiv K T X Y)
    (fun a g ↦ sharpTensorMappingEquiv_natural K a X Y g)

/-- The sharp mapping object into a cotensor represents the same simplicial
exponential, via the original tensor-cotensor adjunction. -/
def sharpCotensorMappingIso (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (sharpMapOver X (sharpCotensorOver K Y) : SSet.{u}) ≅ (ihom K).obj (sharpMapOver X Y : SSet.{u}) :=
  mappingIsoOfHomEquiv (fun T ↦ sharpCotensorMappingEquiv K T X Y)
    (fun a g ↦ sharpCotensorMappingEquiv_natural K a X Y g)

/-- Transport of the original exterior pushout square, with the same coprojections
and comparison map on underlying marked simplicial sets. -/
@[expose] def sharpTensorPushoutProduct {K L : SSet.{u}} (j : K ⟶ L)
    {X Y : MarkedSSetOver S} (i : X ⟶ Y) : (sharpTensorBifunctor S).PushoutObjObj j i where
  pt := (pointProductTransport S).obj (exteriorPushoutProduct (sharpOverPointMap j) i).pt
  inl := (pointProductTransport S).map (exteriorPushoutProduct (sharpOverPointMap j) i).inl
  inr := (pointProductTransport S).map (exteriorPushoutProduct (sharpOverPointMap j) i).inr
  isPushout := by
    have : (pointProductTransport S).IsEquivalence :=
      (Over.mapIso (sharp.mapIso (pointProductIso S))).isEquivalence_functor
    exact (exteriorPushoutProduct (sharpOverPointMap j) i).isPushout.map (pointProductTransport S)
  ι := (pointProductTransport S).map (exteriorPushoutProduct (sharpOverPointMap j) i).ι
  inl_ι := by
    rw [← Functor.map_comp, Functor.PushoutObjObj.inl_ι]
    rfl
  inr_ι := by
    rw [← Functor.map_comp, Functor.PushoutObjObj.inr_ι]
    rfl

/-- The pushout-product assertion of HTT Corollary 3.1.4.4, using geometric weak
equivalences for the ordinary simplicial parameter. -/
theorem cartesian_sharpTensorPushoutProduct {K L : SSet.{u}} (j : K ⟶ L)
    {X Y : MarkedSSetOver S} (i : X ⟶ Y) (hi : cofibrations i.left) (hj : Mono j) :
    cofibrations (sharpTensorPushoutProduct j i).ι.left ∧
      (IsCartesianEquivalence i ∨ simplicialGeometricWeakEquivalences j →
        IsCartesianEquivalence (sharpTensorPushoutProduct j i).ι) := by
  obtain ⟨hc, hw⟩ := cartesian_pushoutProduct (sharpOverPointMap j) i
    ((cofibrations_iff _).2 hj) hi
  refine ⟨hc, fun h ↦ (isCartesianEquivalence_map_baseIso_iff (pointProductIso S) _).2 (hw ?_)⟩
  exact h.symm.imp (fun h ↦ isCartesianEquivalence_sharpOverPointMap_of_anodyneExtensions
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2 ⟨hj, h⟩)) id

open HomotopicalAlgebra in
/-- The Cartesian model on the original marked slice satisfies the sharp
pushout-product axiom with respect to the Kan model on simplicial sets. -/
theorem exists_sharpSimplicialCartesianModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      IsLeftProper (MarkedSSetOver S) ∧
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp ∧
      (∀ K : SSet.{u}, Nonempty ((sharpTensorBifunctor S).obj K ⊣ sharpCotensorFunctor S K)) ∧
      (∀ (K : SSet.{u}) (X Y : MarkedSSetOver S),
        Nonempty ((sharpMapOver (sharpTensor K X) Y : SSet.{u}) ≅
          (ihom K).obj (sharpMapOver X Y : SSet.{u})) ∧
        Nonempty ((sharpMapOver X (sharpCotensorOver K Y) : SSet.{u}) ≅
          (ihom K).obj (sharpMapOver X Y : SSet.{u}))) ∧
      ∀ ⦃K L : SSet.{u}⦄ ⦃X Y : MarkedSSetOver S⦄ (j : K ⟶ L) (i : X ⟶ Y),
        HomotopicalAlgebra.cofibrations (MarkedSSetOver S) i → Mono j →
          HomotopicalAlgebra.cofibrations (MarkedSSetOver S) (sharpTensorPushoutProduct j i).ι ∧
          ((trivialCofibrations (MarkedSSetOver S) i ∨ anodyneExtensions j) →
            trivialCofibrations (MarkedSSetOver S) (sharpTensorPushoutProduct j i).ι) := by
  obtain ⟨M, hproper, hC, hW, hF, _⟩ := exists_cartesianModelCategory S
  let := M
  refine ⟨M, hproper, hC, hW, hF, fun K ↦ ⟨sharpTensorCotensorAdjunction S K⟩,
    fun K X Y ↦ ⟨⟨sharpTensorMappingIso K X Y⟩, ⟨sharpCotensorMappingIso K X Y⟩⟩, ?_⟩
  intro K L X Y j i hi hj
  rw [hC] at hi ⊢
  rw [trivialCofibrations, hC, hW]
  obtain ⟨hc, hw⟩ := cartesian_sharpTensorPushoutProduct j i hi hj
  refine ⟨hc, ?_⟩
  rintro (h | h)
  · exact ⟨hc, hw (Or.inl h.2)⟩
  · exact ⟨hc, hw (Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 h).2)⟩

end

end HigherToposTheory.MarkedSSet
