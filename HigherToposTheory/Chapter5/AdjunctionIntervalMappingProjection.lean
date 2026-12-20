module

public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# The source coordinate of the right correspondence

The actual Cartesian interval model remembers its source coordinate
on the whole probe, and its target label only on the final-color
subcomplex. For mixed cylinders with prescribed endpoints, that label
is already prescribed by the target endpoint.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint stdSimplex_hom_ext_on_vertices)
open LeanFormalizations.Quasicategories
  (cylinderMappingFiber cylinderMappingFiberHomEquiv cylinderMappingFiberMap cylinderMappingFiberMap_homEquiv
   oppositeCylinderHom oppositeCylinderHom_comp oppositeCylinderHom_isIso oppositeCylinderTests_computation
   toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpaceToCylinderFiber
   rightMappingSpaceToCylinderFiber_naturality hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
   rightMappingSpace_kanComplex cylinderMappingFiber_kanComplex)
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

noncomputable section

local notation "I" => (Δ[1] : SSet)

/-- The original source coordinate of the canonical right correspondence. -/
def sourceCoordinate {C D : SSet.{u}} (g : D ⟶ C) :
    (correspondence g).total ⟶ C :=
  (probeEquiv g (totalOver g) (𝟙 _)).base

theorem probeEquiv_base_eq_comp_sourceCoordinate {C D : SSet.{u}} (g : D ⟶ C)
    {A : Over (I : SSet.{u})} (a : A ⟶ totalOver g) :
    (probeEquiv g A a).base = a.left ≫ sourceCoordinate g := by
  simpa only [Category.comp_id, sourceCoordinate] using
    probeEquiv_precomp_base g a (𝟙 (totalOver g))

private theorem sourceOver_left {C D : SSet.{u}} (g : D ⟶ C) :
    (sourceOver g).left = (correspondence g).sourceInclusion := rfl

private theorem targetOver_left {C D : SSet.{u}} (g : D ⟶ C) :
    (targetOver g).left = (correspondence g).targetInclusion := rfl

@[reassoc]
theorem sourceInclusion_sourceCoordinate {C D : SSet.{u}} (g : D ⟶ C) :
    (correspondence g).sourceInclusion ≫ sourceCoordinate g = 𝟙 C := by
  calc
    (correspondence g).sourceInclusion ≫ sourceCoordinate g =
        (probeEquiv g _ (sourceOver g)).base :=
      (probeEquiv_base_eq_comp_sourceCoordinate g (sourceOver g)).symm
    _ = 𝟙 C := by rw [probeEquiv_sourceOver]; rfl

@[reassoc]
theorem targetInclusion_sourceCoordinate {C D : SSet.{u}} (g : D ⟶ C) :
    (correspondence g).targetInclusion ≫ sourceCoordinate g = g := by
  calc
    (correspondence g).targetInclusion ≫ sourceCoordinate g =
        (probeEquiv g _ (targetOver g)).base :=
      (probeEquiv_base_eq_comp_sourceCoordinate g (targetOver g)).symm
    _ = g := by rw [probeEquiv_targetOver]; exact Category.id_comp g

@[reassoc]
theorem associatedRightCylinder_sourceCoordinate {C D : SSet.{u}} (g : D ⟶ C) :
    (associatedRightCylinder g).hom ≫ sourceCoordinate g = fst D I ≫ g := by
  change (cylinderOver g).left ≫ sourceCoordinate g = _
  rw [← probeEquiv_base_eq_comp_sourceCoordinate, cylinderOver_base]

private abbrev standardCylinderOver (T : SSet.{u}) : Over (I : SSet.{u}) :=
  Over.mk (fst (I : SSet.{u}) T)

/-- In the cylinder with its standard interval projection, the
final-color subcomplex is the actual final endpoint. -/
private def finalCylinderEndpointIso (T : SSet.{u}) :
    T ≅ (colored (standardCylinderOver T) : SSet.{u}) where
  hom := (colored (standardCylinderOver T)).lift (leftCylinderEndpoint 1 T) (by
    rw [← Subcomplex.image_top, Subcomplex.image_le_iff, ← Subcomplex.preimage_comp]
    change ⊤ ≤ final.preimage (leftCylinderEndpoint 1 T ≫ fst (I : SSet.{u}) T)
    rw [leftCylinderEndpoint, lift_fst]
    apply top_le_iff.2
    ext ⟨⟨n⟩⟩ x
    change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋n⦌) x ∈
      (stdSimplex.face {1}).obj (op ⦋n⦌) ↔ True
    simp only [stdSimplex.mem_face_iff, Finset.mem_singleton, iff_true]
    intro i
    rfl)
  inv := (colored (standardCylinderOver T)).ι ≫ snd (I : SSet.{u}) T
  hom_inv_id := by rw [Subcomplex.lift_ι_assoc, leftCylinderEndpoint, lift_snd]
  inv_hom_id := by
    apply (cancel_mono (colored (standardCylinderOver T)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const]
      apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro x
      apply stdSimplex.ext
      intro j
      have hx : x.val.1 ∈ (stdSimplex.face {1}).obj (op ⦋n⦌) := x.property
      exact (Finset.mem_singleton.mp ((stdSimplex.mem_face_iff {1} x.val.1).mp hx j)).symm
    · rw [Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id]

@[reassoc]
private theorem finalCylinderEndpointIso_hom_ι (T : SSet.{u}) :
    (finalCylinderEndpointIso T).hom ≫ (colored (standardCylinderOver T)).ι =
      leftCylinderEndpoint 1 T := by
  unfold finalCylinderEndpointIso
  rw [Subcomplex.lift_ι]

private theorem standardCylinderOver_of_endpoint_maps {T : SSet.{u}} (b : (I : SSet.{u}) ⊗ T ⟶ I)
    (h₀ : leftCylinderEndpoint 0 T ≫ b = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
    (h₁ : leftCylinderEndpoint 1 T ≫ b = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :
    b = fst I T := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨i, t⟩
  let k := stdSimplex.obj₀Equiv i
  have h (j : Fin 2) : leftCylinderEndpoint j T ≫ b =
      SSet.const (stdSimplex.obj₀Equiv.symm j) := by
    fin_cases j
    · exact h₀
    · exact h₁
  have hh := ConcreteCategory.congr_hom (NatTrans.congr_app (h k) (op ⦋0⦌)) t
  change b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k, t) = stdSimplex.obj₀Equiv.symm k at hh
  change b.app (op ⦋0⦌) (i, t) = i
  simpa only [k, Equiv.symm_apply_apply] using hh

private def cylinderEndpointOver (T : SSet.{u}) (i : Fin 2) :
    constantProbe T i ⟶ standardCylinderOver T :=
  Over.homMk (leftCylinderEndpoint i T) (lift_fst _ _)

private abbrev mixedCylinderTest {C D : SSet.{u}} (g : D ⟶ C)
    (x : C _⦋0⦌) (y : D _⦋0⦌) (T : SSet.{u}) :=
  { a : (I : SSet.{u}) ⊗ T ⟶ (correspondence g).total //
    leftCylinderEndpoint 0 T ≫ a = SSet.const x ≫ (correspondence g).sourceInclusion ∧
      leftCylinderEndpoint 1 T ≫ a = SSet.const y ≫ (correspondence g).targetInclusion }

private abbrev sourceCylinderTest {C D : SSet.{u}} (g : D ⟶ C)
    (x : C _⦋0⦌) (y : D _⦋0⦌) (T : SSet.{u}) :=
  { a : (I : SSet.{u}) ⊗ T ⟶ C // leftCylinderEndpoint 0 T ≫ a = SSet.const x ∧
    leftCylinderEndpoint 1 T ≫ a = SSet.const y ≫ g }

private def mixedCylinderTest.overMap {C D T : SSet.{u}} {g : D ⟶ C}
    {x : C _⦋0⦌} {y : D _⦋0⦌} (a : mixedCylinderTest g x y T) :
    standardCylinderOver T ⟶ totalOver g :=
  Over.homMk a.val (standardCylinderOver_of_endpoint_maps (a.val ≫ (totalOver g).hom) (by
    change leftCylinderEndpoint 0 T ≫ a.val ≫ (correspondence g).projection = _
    rw [← Category.assoc]
    exact (congrArg (· ≫ (correspondence g).projection) a.property.1).trans
      (by rw [Category.assoc, sourceInclusion_over, SSet.comp_const])) (by
    change leftCylinderEndpoint 1 T ≫ a.val ≫ (correspondence g).projection = _
    rw [← Category.assoc]
    exact (congrArg (· ≫ (correspondence g).projection) a.property.2).trans
      (by rw [Category.assoc, targetInclusion_over, SSet.comp_const])))

private theorem cylinderTarget_label {C D T : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (probeEquiv g _ (constantProbeMap (SSet.const y : T ⟶ D) 1 ≫ targetOver g)).label =
      SSet.const y := by
  rw [probeEquiv_precomp_label, probeEquiv_targetOver]
  change coloredMap _ ≫ (colored (constantProbe D 1)).ι ≫ 𝟙 D = _
  have hId : (colored (constantProbe D 1)).ι ≫ 𝟙 D =
      (colored (constantProbe D 1)).ι := Category.comp_id _
  rw [hId, coloredMap_ι (constantProbeMap (SSet.const y : T ⟶ D) 1)]
  exact SSet.comp_const _ _

private theorem mixedCylinderTest.label_eq_const {C D T : SSet.{u}} {g : D ⟶ C}
    {x : C _⦋0⦌} {y : D _⦋0⦌} (a : mixedCylinderTest g x y T) :
    (probeEquiv g _ a.overMap).label = SSet.const y := by
  let k := cylinderEndpointOver T 1
  have hk : k ≫ a.overMap =
      constantProbeMap (SSet.const y : T ⟶ D) 1 ≫ targetOver g := by
    apply Over.OverMorphism.ext
    exact a.property.2
  have hl := congrArg (fun z ↦ (probeEquiv g (constantProbe T 1) z).label) hk
  rw [probeEquiv_precomp_label, cylinderTarget_label] at hl
  have hi : (colored (constantProbe T 1)).ι ≫ (finalCylinderEndpointIso T).hom = coloredMap k := by
    apply (cancel_mono (colored (standardCylinderOver T)).ι).1
    calc
      _ = (colored (constantProbe T 1)).ι ≫ leftCylinderEndpoint 1 T :=
        (Category.assoc _ _ _).trans
          (congrArg ((colored (constantProbe T 1)).ι ≫ ·) (finalCylinderEndpointIso_hom_ι T))
      _ = _ := (coloredMap_ι k).symm
  rw [← hi, Category.assoc] at hl
  apply (cancel_epi (finalCylinderEndpointIso T).hom).1
  apply (cancel_epi (coloredTop (colored_one T)).hom).1
  rw [coloredTop_hom, hl]
  simp only [SSet.comp_const]

private def mixedCylinderTest.sourceMap {C D T : SSet.{u}} {g : D ⟶ C}
    {x : C _⦋0⦌} {y : D _⦋0⦌} (a : mixedCylinderTest g x y T) : sourceCylinderTest g x y T :=
  ⟨a.val ≫ sourceCoordinate g, by
    constructor
    · rw [← Category.assoc, a.property.1, Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
    · rw [← Category.assoc, a.property.2, Category.assoc, targetInclusion_sourceCoordinate]⟩

private theorem mixedCylinderTest.sourceMap_injective {C D T : SSet.{u}} {g : D ⟶ C}
    {x : C _⦋0⦌} {y : D _⦋0⦌} :
    Function.Injective (mixedCylinderTest.sourceMap (g := g) (x := x) (y := y) (T := T)) := by
  intro a b h
  apply Subtype.ext
  have he : a.overMap = b.overMap := by
    apply probeEquiv_ext g
    · rw [probeEquiv_base_eq_comp_sourceCoordinate, probeEquiv_base_eq_comp_sourceCoordinate]
      exact congrArg Subtype.val h
    · rw [a.label_eq_const, b.label_eq_const]
  exact congrArg Over.Hom.left he

private theorem mixedCylinderTest.sourceMap_surjective {C D T : SSet.{u}} {g : D ⟶ C}
    {x : C _⦋0⦌} {y : D _⦋0⦌} :
    Function.Surjective (mixedCylinderTest.sourceMap (g := g) (x := x) (y := y) (T := T)) := by
  intro a
  let P : Probe g (standardCylinderOver T) := {
    base := a.val
    label := SSet.const y
    comm := by
      apply (cancel_epi (finalCylinderEndpointIso T).hom).1
      rw [finalCylinderEndpointIso_hom_ι_assoc, a.property.2, ← Category.assoc, SSet.comp_const] }
  let b := (probeEquiv g _).symm P
  have hb : probeEquiv g _ b = P := Equiv.apply_symm_apply _ _
  have h₀ : cylinderEndpointOver T 0 ≫ b =
      constantProbeMap (SSet.const x : T ⟶ C) 0 ≫ sourceOver g := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, hb, probeEquiv_sourceOver]
      exact a.property.1.trans (Category.comp_id _).symm
    · exact ((colored_zero T).symm ▸ SSet.Subcomplex.isInitialBot (X := T)).hom_ext _ _
  have h₁ : cylinderEndpointOver T 1 ≫ b =
      constantProbeMap (SSet.const y : T ⟶ D) 1 ≫ targetOver g := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, hb, probeEquiv_targetOver]
      exact a.property.2.trans (congrArg ((SSet.const y : T ⟶ D) ≫ ·) (Category.id_comp g).symm)
    · rw [probeEquiv_precomp_label, cylinderTarget_label, hb]
      exact SSet.comp_const _ _
  refine ⟨⟨b.left, congrArg Over.Hom.left h₀, congrArg Over.Hom.left h₁⟩, ?_⟩
  apply Subtype.ext
  change b.left ≫ sourceCoordinate g = a.val
  rw [← probeEquiv_base_eq_comp_sourceCoordinate g b, hb]

private abbrev sourceImage {C D : SSet.{u}} (g : D ⟶ C) (x : C _⦋0⦌) :
    (correspondence g).total _⦋0⦌ :=
  (correspondence g).sourceInclusion.app (op ⦋0⦌) x

private abbrev targetImage {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (correspondence g).total _⦋0⦌ :=
  (correspondence g).targetInclusion.app (op ⦋0⦌) y

private theorem sourceCoordinate_app_sourceImage {C D : SSet.{u}} (g : D ⟶ C) (x : C _⦋0⦌) :
    (sourceCoordinate g).app (op ⦋0⦌) (sourceImage g x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sourceInclusion_sourceCoordinate g) _) x

private theorem sourceCoordinate_app_targetImage {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (sourceCoordinate g).app (op ⦋0⦌) (targetImage g y) = g.app (op ⦋0⦌) y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (targetInclusion_sourceCoordinate g) _) y

/-- On fixed-endpoint cylinders from the source color to the target
color, the source coordinate is an isomorphism of mapping fibers. -/
theorem isIso_cylinderMappingFiberMap_sourceCoordinate {C D : SSet.{u}} (g : D ⟶ C)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    IsIso (cylinderMappingFiberMap (sourceCoordinate g)
      ((correspondence g).sourceInclusion.app (op ⦋0⦌) x)
      ((correspondence g).targetInclusion.app (op ⦋0⦌) y)) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let x' := sourceImage g x
  let y' := targetImage g y
  let m := cylinderMappingFiberMap (sourceCoordinate g) x' y'
  let e₀ : (T ⟶ cylinderMappingFiber x' y') ≃ mixedCylinderTest g x y T :=
    (cylinderMappingFiberHomEquiv x' y').trans ((Equiv.refl _).subtypeEquiv (fun a ↦ by
      simp only [x', y', sourceImage, targetImage, SSet.const_comp, Equiv.refl_apply]))
  let e₁ : (T ⟶ _) ≃ sourceCylinderTest g x y T :=
    (cylinderMappingFiberHomEquiv
      ((sourceCoordinate g).app (op ⦋0⦌) x') ((sourceCoordinate g).app (op ⦋0⦌) y')).trans
      ((Equiv.refl _).subtypeEquiv (fun a ↦ by
        rw [sourceCoordinate_app_sourceImage, sourceCoordinate_app_targetImage, SSet.const_comp]
        rfl))
  have he (a : T ⟶ cylinderMappingFiber x' y') :
      e₁ (a ≫ m) = (e₀ a).sourceMap := by
    apply Subtype.ext
    exact cylinderMappingFiberMap_homEquiv (sourceCoordinate g) x' y' a
  change Function.Bijective (fun a : T ⟶ cylinderMappingFiber x' y' ↦ a ≫ m)
  refine ⟨fun a b h ↦ e₀.injective
    (mixedCylinderTest.sourceMap_injective ((he a).symm.trans ((congrArg e₁ h).trans (he b)))), ?_⟩
  intro b
  obtain ⟨a, ha⟩ := mixedCylinderTest.sourceMap_surjective (e₁ b)
  exact ⟨e₀.symm a, e₁.injective (by rw [he, Equiv.apply_symm_apply, ha])⟩

private theorem isIso_cylinderMappingFiberMap_op_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y)
    (x y : X _⦋0⦌) [IsIso (cylinderMappingFiberMap f x y)] :
    IsIso (cylinderMappingFiberMap (opFunctor.map f) (opObjEquiv.symm y) (opObjEquiv.symm x)) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let m := cylinderMappingFiberMap (opFunctor.map f) (opObjEquiv.symm y) (opObjEquiv.symm x)
  have h : opFunctor.map (cylinderMappingFiberMap f x y) ≫ oppositeCylinderHom x' y' =
      oppositeCylinderHom x y ≫ m := by
    rw [oppositeCylinderHom_comp]
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    rw [oppositeCylinderTests_computation]
    have hf := cylinderMappingFiberMap_homEquiv f x y (𝟙 (cylinderMappingFiber x y))
    rw [Category.id_comp] at hf
    have hm := cylinderMappingFiberMap_homEquiv (opFunctor.map f) (opObjEquiv.symm y)
      (opObjEquiv.symm x) (oppositeCylinderHom x y)
    calc
      _ = _ ≫ opFunctor.map
          ((cylinderMappingFiberHomEquiv x y (𝟙 (cylinderMappingFiber x y))).val ≫ f) :=
        congrArg (fun a ↦ (LeanFormalizations.Quasicategories.cylinderReverse _).hom ≫ opFunctor.map a) hf
      _ = (cylinderMappingFiberHomEquiv _ _ (oppositeCylinderHom x y)).val ≫ opFunctor.map f := by
        rw [opFunctor.map_comp, ← Category.assoc]
        exact congrArg (· ≫ opFunctor.map f)
          (oppositeCylinderTests_computation x y (𝟙 (cylinderMappingFiber x y))).symm
      _ = _ := hm.symm
  let : IsIso (oppositeCylinderHom x y) := oppositeCylinderHom_isIso x y
  let : IsIso (oppositeCylinderHom x' y') := oppositeCylinderHom_isIso x' y'
  have hc : IsIso (opFunctor.map (cylinderMappingFiberMap f x y) ≫ oppositeCylinderHom x' y') :=
    inferInstance
  have : IsIso (oppositeCylinderHom x y ≫ m) := h ▸ hc
  exact IsIso.of_isIso_comp_left (oppositeCylinderHom x y) m

private theorem isIso_map_rightMappingSpaceMap_of_cylinder
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (x y : X _⦋0⦌)
    [IsIso (cylinderMappingFiberMap f x y)] :
    IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x' y'
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  have i : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  have j : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x' y')) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x' y')
  have eq := congrArg (fun a ↦ toKanHomotopyCategory.map a)
    (rightMappingSpaceToCylinderFiber_naturality f x y)
  rw [Functor.map_comp, Functor.map_comp] at eq
  let m := toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)
  have : IsIso (m ≫ toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x' y')) :=
    eq ▸ inferInstance
  exact IsIso.of_isIso_comp_right m (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x' y'))

/-- The mixed mapping space of the opposite of the canonical right
correspondence is carried to the actual mapping space in the opposite
source by the source-coordinate map. -/
theorem isIso_map_rightMappingSpaceMap_op_sourceCoordinate
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (opFunctor.map (sourceCoordinate g))
      (opObjEquiv.symm ((correspondence g).targetInclusion.app (op ⦋0⦌) y))
      (opObjEquiv.symm ((correspondence g).sourceInclusion.app (op ⦋0⦌) x)))) := by
  let N := correspondence g
  let : InnerFibration N.projection := (isCartesianFibration_correspondence g).innerFibration
  let : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
  let : N.total.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : IsIso (cylinderMappingFiberMap (sourceCoordinate g) (sourceImage g x) (targetImage g y)) :=
    isIso_cylinderMappingFiberMap_sourceCoordinate g x y
  let := isIso_cylinderMappingFiberMap_op_of_isIso (sourceCoordinate g) (sourceImage g x) (targetImage g y)
  exact isIso_map_rightMappingSpaceMap_of_cylinder _ _ _

end

end HigherToposTheory.CartesianIntervalCorrespondence
