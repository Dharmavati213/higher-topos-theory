module

public import HigherToposTheory.Chapter3.CartesianEquivalences
public import HigherToposTheory.Chapter3.SharpRightAnodyne
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Equivalence tests on mapping cores

[HTT Lemma 3.1.3.2 and Proposition 3.1.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=173)
(April 9, 2017, printed pp. 154–155).

The equivalence cores of the simplicial functor spaces detect categorical
equivalences of quasicategories. For a map of marked simplicial sets over
a fixed base, the corresponding sharp mapping-space tests detect Cartesian
equivalences. The converse uses a cotensor over the base, defined by pulling
back the marked exponential along the constant-diagram map.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

/-- HTT Lemma 3.1.3.2. For a map between quasicategories, the Book categorical
equivalence predicate agrees with the corresponding test after exponentiating by
any simplicial set and with the simplicial homotopy-equivalence test on the actual
equivalence cores of all those functor spaces. -/
theorem categoricalEquivalence_functorSpaces_tfae
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    List.TFAE
      [SimplicialMap.IsCategoricalEquivalence f,
       ∀ K : SSet.{u}, SimplicialMap.IsCategoricalEquivalence ((ihom K).map f),
       ∀ K : SSet.{u}, HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom K).map f))] := by
  tfae_have 1 → 2
  | h, K => h.functorSimplicialSet_postcomp K
  tfae_have 2 → 3
  | h, K => hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h K))
  tfae_have 3 → 1
  | h => by
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2
    apply (categoricalEquivalences_iff_postcomposition f).2
    intro K
    let F := hoFunctor ⋙ isomorphismClasses
    let iC := (equivalenceCore ((ihom K).obj C)).ι
    let iD := (equivalenceCore ((ihom K).obj D)).ι
    let g := (ihom K).map f
    let gc := equivalenceCoreMap g
    let : IsIso (F.map iC) := (CategoryTheory.isIso_iff_bijective _).2
      (bijective_hoIsoClasses_equivalenceCore_inclusion _)
    let : IsIso (F.map iD) := (CategoryTheory.isIso_iff_bijective _).2
      (bijective_hoIsoClasses_equivalenceCore_inclusion _)
    let : (equivalenceCore ((ihom K).obj C) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom K).obj D) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    let : IsIso (F.map gc) := (CategoryTheory.isIso_iff_bijective _).2
      (bijective_hoIsoClasses_of_kanHomotopyInverse (h K))
    have : IsIso (F.map iC ≫ F.map g) := by
      rw [← F.map_comp, ← equivalenceCoreMap_ι, F.map_comp]
      infer_instance
    exact (CategoryTheory.isIso_iff_bijective _).1 (IsIso.of_isIso_comp_left (F.map iC) _)
  tfae_finish

namespace MarkedSSet

variable {S : SSet.{u}}

/-- The marked-map restriction induces precomposition on the actual sharp mapping spaces. -/
noncomputable def sharpMapOverPrecomp {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (Z : MarkedSSetOver S) : (sharpMapOver Y Z : SSet.{u}) ⟶ (sharpMapOver X Z : SSet.{u}) :=
  markedCoreMap (markedMapOverPrecomp f Z)

/-- Sharp restriction is the marked-core map of restriction on marked mapping objects. -/
theorem sharpMapOverPrecomp_eq_markedCoreMap {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (Z : MarkedSSetOver S) :
    sharpMapOverPrecomp f Z = markedCoreMap (markedMapOverPrecomp f Z) := by
  unfold sharpMapOverPrecomp
  rfl

@[reassoc]
theorem sharpMapOverPrecomp_ι {X Y : MarkedSSetOver S} (f : X ⟶ Y) (Z : MarkedSSetOver S) :
    sharpMapOverPrecomp f Z ≫ (sharpMapOver X Z).ι =
      (sharpMapOver Y Z).ι ≫ flatMapOverPrecomp f Z := by
  exact markedCoreMap_ι _

private noncomputable def sharpMapOverCoreIso (X : MarkedSSetOver S) {Z : MarkedSSetOver S}
    (hZ : markedAnodyne.rlp Z.hom) :
    (sharpMapOver X Z : SSet.{u}) ≅ (equivalenceCore (flatMapOver X Z : SSet.{u}) : SSet.{u}) :=
  SSet.Subcomplex.eqToIso (sharpMapOver_eq_equivalenceCore X hZ)

private theorem sharpMapOverCoreIso_ι (X Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    (sharpMapOverCoreIso X hZ).hom ≫ (equivalenceCore (flatMapOver X Z : SSet.{u})).ι =
      (sharpMapOver X Z).ι :=
  rfl

private theorem sharpMapOverPrecomp_core {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    sharpMapOverPrecomp f Z ≫ (sharpMapOverCoreIso X hZ).hom =
      (sharpMapOverCoreIso Y hZ).hom ≫ equivalenceCoreMap (flatMapOverPrecomp f Z) := by
  apply (cancel_mono (equivalenceCore (flatMapOver X Z : SSet.{u})).ι).1
  rw [Category.assoc, sharpMapOverCoreIso_ι, sharpMapOverPrecomp_ι,
    Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, sharpMapOverCoreIso_ι]

private noncomputable abbrev cotensorOver (K : SSet.{u}) (Z : MarkedSSetOver S) : MarkedSSetOver S :=
  Over.mk (pullback.snd ((ihom (flat.obj K)).map Z.hom)
    (curry (snd (flat.obj K) (sharp.obj S))))

private theorem rlp_cotensorOver (K : SSet.{u}) (Z : MarkedSSetOver S)
    (hZ : markedAnodyne.rlp Z.hom) : markedAnodyne.rlp (cotensorOver K Z).hom :=
  markedAnodyne.rlp.pullback_snd _ _ (rlp_markedAnodyne_ihom_map (flat.obj K) hZ)

private noncomputable def cotensorOverHomEquiv (K : SSet.{u}) (Z : MarkedSSetOver S)
    {W : MarkedSSet.{u}} (a : W ⟶ sharp.obj S) :
    {φ : W ⟶ (cotensorOver K Z).left // φ ≫ (cotensorOver K Z).hom = a} ≃
      {φ : flat.obj K ⊗ W ⟶ Z.left // φ ≫ Z.hom = snd _ _ ≫ a} where
  toFun φ := ⟨uncurry (φ.1 ≫ pullback.fst _ _), by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      show φ.1 ≫ pullback.snd _ _ = a from φ.2, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd]⟩
  invFun φ := ⟨pullback.lift (curry φ.1) a (by
    rw [← curry_natural_right, φ.2, ← curry_natural_left,
      whiskerLeft_snd]), by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    exact pullback.lift_snd _ _ _⟩
  left_inv φ := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · rw [pullback.lift_snd]
      exact φ.2.symm
  right_inv φ := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, uncurry_curry]

private theorem cotensorOverHomEquiv_natural (K : SSet.{u}) (Z : MarkedSSetOver S)
    {V W : MarkedSSet.{u}} (h : V ⟶ W) {a : W ⟶ sharp.obj S} {b : V ⟶ sharp.obj S}
    (φ : {φ : W ⟶ (cotensorOver K Z).left // φ ≫ (cotensorOver K Z).hom = a})
    (ψ : {ψ : V ⟶ (cotensorOver K Z).left // ψ ≫ (cotensorOver K Z).hom = b})
    (hψ : ψ.1 = h ≫ φ.1) :
    (cotensorOverHomEquiv K Z b ψ).1 =
      flat.obj K ◁ h ≫ (cotensorOverHomEquiv K Z a φ).1 := by
  change uncurry (ψ.1 ≫ _) = _
  rw [hψ, Category.assoc, uncurry_natural_left]
  rfl

private theorem flatMapOverEquiv_natural (X Y : MarkedSSetOver S)
    {T U : SSet.{u}} (g : T ⟶ U) (h : U ⟶ (flatMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv T X Y (g ≫ h)).1 = flat.map g ▷ X.left ≫ (flatMapOverEquiv U X Y h).1 := by
  have hg : (flatHomEquiv T (markedMapOver X Y)).symm (g ≫ h) =
      flat.map g ≫ (flatHomEquiv U (markedMapOver X Y)).symm h := rfl
  change (β_ X.left (flat.obj T)).inv ≫
      (markedMapOverEquiv X Y _ ((flatHomEquiv T _).symm (g ≫ h))).1 ≫ 𝟙 _ =
      flat.map g ▷ X.left ≫ ((β_ X.left (flat.obj U)).inv ≫
        (markedMapOverEquiv X Y _ ((flatHomEquiv U _).symm h)).1 ≫ 𝟙 _)
  rw [hg, markedMapOverEquiv_comp, Category.comp_id, Category.comp_id,
    ← BraidedCategory.braiding_inv_naturality_left_assoc]

private def flatTensorAssoc (K T : SSet.{u}) (M : MarkedSSet.{u}) :
    flat.obj (K ⊗ T) ⊗ M ≅ flat.obj K ⊗ (flat.obj T ⊗ M) :=
  whiskerRightIso (flatTensorIso K T) M ≪≫ α_ (flat.obj K) (flat.obj T) M

@[reassoc]
private theorem flatTensorAssoc_snd (K T : SSet.{u}) (M : MarkedSSet.{u}) :
    (flatTensorAssoc K T M).hom ≫ snd _ _ ≫ snd (flat.obj T) M = snd (flat.obj (K ⊗ T)) M := by
  simp only [flatTensorAssoc, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
    associator_hom_snd_snd, whiskerRight_snd]

private theorem flatTensorAssoc_parameter {T U : SSet.{u}} (K : SSet.{u}) (g : T ⟶ U)
    (M : MarkedSSet.{u}) :
    (flatTensorAssoc K T M).hom ≫ flat.obj K ◁ (flat.map g ▷ M) =
      flat.map (K ◁ g) ▷ M ≫ (flatTensorAssoc K U M).hom := by
  have h : (flatTensorIso K T).hom ≫ (flat.obj K ◁ flat.map g) =
      flat.map (K ◁ g) ≫ (flatTensorIso K U).hom := by
    apply hom_ext
    change 𝟙 _ ≫ (K ◁ g) = (K ◁ g) ≫ 𝟙 _
    simp
  simp only [flatTensorAssoc, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
    ← associator_naturality_middle, ← comp_whiskerRight_assoc, h]

private theorem flatTensorAssoc_source (K T : SSet.{u}) {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    (flatTensorAssoc K T M).hom ≫ flat.obj K ◁ (flat.obj T ◁ f) =
      (flat.obj (K ⊗ T) ◁ f) ≫ (flatTensorAssoc K T N).hom := by
  simp only [flatTensorAssoc, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
    ← associator_naturality_right, whisker_exchange_assoc]

private noncomputable def cotensorOverMappingEquiv
    (K T : SSet.{u}) (M Z : MarkedSSetOver S) :
    (T ⟶ (flatMapOver M (cotensorOver K Z) : SSet.{u})) ≃
      (T ⟶ (ihom K).obj (flatMapOver M Z : SSet.{u})) :=
  (flatMapOverEquiv T M (cotensorOver K Z)).trans
    ((cotensorOverHomEquiv K Z (snd (flat.obj T) M.left ≫ M.hom)).trans
      (((flatTensorAssoc K T M.left).symm.homCongr (Iso.refl Z.left)).subtypeEquiv
        (p := fun φ ↦ φ ≫ Z.hom = snd (flat.obj K) _ ≫ snd (flat.obj T) M.left ≫ M.hom)
        (q := fun φ ↦ φ ≫ Z.hom = snd (flat.obj (K ⊗ T)) M.left ≫ M.hom) fun φ ↦ by
        simp only [Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
        constructor
        · intro h
          rw [Category.assoc, h, flatTensorAssoc_snd_assoc]
        · intro h
          rw [← cancel_epi (flatTensorAssoc K T M.left).hom, ← Category.assoc, h,
            ← flatTensorAssoc_snd K T M.left, Category.assoc, Category.assoc]) |>.trans
        ((flatMapOverEquiv (K ⊗ T) M Z).symm.trans ((ihom.adjunction K).homEquiv T _)))

private theorem cotensorOverMappingEquiv_uncurry
    (K T : SSet.{u}) (M Z : MarkedSSetOver S)
    (g : T ⟶ (flatMapOver M (cotensorOver K Z) : SSet.{u})) :
    (flatMapOverEquiv (K ⊗ T) M Z (uncurry (cotensorOverMappingEquiv K T M Z g))).1 =
      (flatTensorAssoc K T M.left).hom ≫
        (cotensorOverHomEquiv K Z (snd (flat.obj T) M.left ≫ M.hom)
          (flatMapOverEquiv T M (cotensorOver K Z) g)).1 := by
  simp only [cotensorOverMappingEquiv, Equiv.trans_apply, ← MonoidalClosed.homEquiv_symm_apply_eq,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

private theorem cotensorOverMappingEquiv_parameter (K : SSet.{u}) {T U : SSet.{u}}
    (M Z : MarkedSSetOver S) (g : T ⟶ U)
    (h : U ⟶ (flatMapOver M (cotensorOver K Z) : SSet.{u})) :
    cotensorOverMappingEquiv K T M Z (g ≫ h) = g ≫ cotensorOverMappingEquiv K U M Z h := by
  apply ((ihom.adjunction K).homEquiv T _).symm.injective
  change uncurry _ = uncurry _
  rw [uncurry_natural_left]
  apply (flatMapOverEquiv (K ⊗ T) M Z).injective
  apply Subtype.ext
  rw [cotensorOverMappingEquiv_uncurry, flatMapOverEquiv_natural,
    cotensorOverMappingEquiv_uncurry,
    cotensorOverHomEquiv_natural K Z (flat.map g ▷ M.left) _ _
      (flatMapOverEquiv_natural M (cotensorOver K Z) g h),
    ← Category.assoc, flatTensorAssoc_parameter, Category.assoc]

private theorem cotensorOverMappingEquiv_precomp (K T : SSet.{u})
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (Z : MarkedSSetOver S)
    (g : T ⟶ (flatMapOver Y (cotensorOver K Z) : SSet.{u})) :
    cotensorOverMappingEquiv K T X Z (g ≫ flatMapOverPrecomp f (cotensorOver K Z)) =
      cotensorOverMappingEquiv K T Y Z g ≫ (ihom K).map (flatMapOverPrecomp f Z) := by
  apply ((ihom.adjunction K).homEquiv T _).symm.injective
  change uncurry _ = uncurry _
  rw [uncurry_natural_right]
  apply (flatMapOverEquiv (K ⊗ T) X Z).injective
  apply Subtype.ext
  rw [cotensorOverMappingEquiv_uncurry, flatMapOverEquiv_comp_precomp,
    cotensorOverMappingEquiv_uncurry,
    cotensorOverHomEquiv_natural K Z (flat.obj T ◁ f.left) _ _
      (flatMapOverEquiv_comp_precomp f (cotensorOver K Z) g),
    ← Category.assoc, flatTensorAssoc_source, Category.assoc]

private noncomputable def cotensorOverMappingIso (K : SSet.{u}) (M Z : MarkedSSetOver S) :
    (flatMapOver M (cotensorOver K Z) : SSet.{u}) ≅ (ihom K).obj (flatMapOver M Z : SSet.{u}) where
  hom := cotensorOverMappingEquiv K _ M Z (𝟙 _)
  inv := (cotensorOverMappingEquiv K _ M Z).symm (𝟙 _)
  hom_inv_id := by
    apply (cotensorOverMappingEquiv K _ M Z).injective
    rw [cotensorOverMappingEquiv_parameter, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using
      (cotensorOverMappingEquiv_parameter K M Z
        ((cotensorOverMappingEquiv K _ M Z).symm (𝟙 _)) (𝟙 _)).symm

private theorem cotensorOverMappingIso_precomp (K : SSet.{u}) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (Z : MarkedSSetOver S) :
    (cotensorOverMappingIso K Y Z).hom ≫ (ihom K).map (flatMapOverPrecomp f Z) =
      flatMapOverPrecomp f (cotensorOver K Z) ≫ (cotensorOverMappingIso K X Z).hom := by
  dsimp only [cotensorOverMappingIso]
  rw [← cotensorOverMappingEquiv_precomp, Category.id_comp, ← cotensorOverMappingEquiv_parameter,
    Category.comp_id]

private theorem sharpMapOverPrecomp_hasInverse_iff_core {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    HasSimplicialHomotopyInverse (sharpMapOverPrecomp f Z) ↔
      HasSimplicialHomotopyInverse (equivalenceCoreMap (flatMapOverPrecomp f Z)) := by
  let : (flatMapOver X Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hZ
  let : (flatMapOver Y Z : SSet.{u}).Quasicategory := quasicategory_flatMapOver Y hZ
  let : (sharpMapOver X Z : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver X hZ).1
  let : (sharpMapOver Y Z : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver Y hZ).1
  let : (equivalenceCore (flatMapOver X Z : SSet.{u}) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  let : (equivalenceCore (flatMapOver Y Z : SSet.{u}) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  let eX := sharpMapOverCoreIso X hZ
  let eY := sharpMapOverCoreIso Y hZ
  have h := sharpMapOverPrecomp_core f Z hZ
  constructor
  · exact hasSimplicialHomotopyInverse_of_iso_square _ _ eY.hom eX.hom h
  · apply hasSimplicialHomotopyInverse_of_iso_square _ _ eY.inv eX.inv
    apply (cancel_mono eX.hom).1
    rw [Category.assoc, eX.inv_hom_id, Category.comp_id, Category.assoc, h,
      eY.inv_hom_id_assoc]

private theorem sharpMapOverPrecomp_of_natural_test {X Y : MarkedSSetOver S}
    (f : X ⟶ Y)
    (h : ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
      HasSimplicialHomotopyInverse (sharpMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)))
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    HasSimplicialHomotopyInverse (sharpMapOverPrecomp f Z) := by
  let p := Z.hom.hom
  obtain ⟨hp, hW⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural Z.left p).1 hZ
  have aux (W : MarkedSSet.{u}) (e : W = natural p hp) :
      HasSimplicialHomotopyInverse (sharpMapOverPrecomp f
        (MarkedSSetOver.mk W (eqToHom (congrArg MarkedSSet.obj e) ≫ p))) := by
    subst W
    have he : eqToHom (rfl : (natural p hp).obj = (natural p hp).obj) ≫ p = p :=
      Category.id_comp p
    rw [he]
    exact h p hp
  have he : eqToHom (congrArg MarkedSSet.obj hW) ≫ p = p := Category.id_comp p
  have h' := aux Z.left hW
  rw [he] at h'
  exact h'

/-- HTT Proposition 3.1.3.3. The usual Cartesian-equivalence test on flat mapping
spaces is equivalent to the homotopy-equivalence test on the actual sharp mapping
spaces, for all Cartesian fibrations over the given simplicial set. -/
theorem isCartesianEquivalence_iff_sharpMapOverPrecomp {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔
      ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
        HasSimplicialHomotopyInverse (sharpMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) := by
  constructor
  · intro h Z p hp
    let E := MarkedSSetOver.mk (natural p hp) p
    have hE : markedAnodyne.rlp E.hom := rlp_markedAnodyne_naturalHom hp
    let : (flatMapOver X E : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hE
    let : (flatMapOver Y E : SSet.{u}).Quasicategory := quasicategory_flatMapOver Y hE
    exact (sharpMapOverPrecomp_hasInverse_iff_core f E hE).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h p hp)))
  · intro h Z p hp
    let E := MarkedSSetOver.mk (natural p hp) p
    have hE : markedAnodyne.rlp E.hom := rlp_markedAnodyne_naturalHom hp
    let : (flatMapOver X E : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hE
    let : (flatMapOver Y E : SSet.{u}).Quasicategory := quasicategory_flatMapOver Y hE
    apply (categoricalEquivalence_functorSpaces_tfae (flatMapOverPrecomp f E)).out 3 1 |>.1
    intro K
    let EK := cotensorOver K E
    have hEK : markedAnodyne.rlp EK.hom := rlp_cotensorOver K E hE
    let : (flatMapOver X EK : SSet.{u}).Quasicategory := quasicategory_flatMapOver X hEK
    let : (flatMapOver Y EK : SSet.{u}).Quasicategory := quasicategory_flatMapOver Y hEK
    let F := equivalenceCoreFunctor.{u}
    let IY := (ihom K).obj (flatMapOver Y E : SSet.{u})
    let IX := (ihom K).obj (flatMapOver X E : SSet.{u})
    let : (F.obj (flatMapOver X EK : SSet.{u})).KanComplex := kanComplex_equivalenceCore _
    let : (F.obj (flatMapOver Y EK : SSet.{u})).KanComplex := kanComplex_equivalenceCore _
    let : (F.obj IX).KanComplex := kanComplex_equivalenceCore IX
    let : (F.obj IY).KanComplex := kanComplex_equivalenceCore IY
    let g := (ihom K).map (flatMapOverPrecomp f E)
    change HasSimplicialHomotopyInverse (F.map g)
    have w := congrArg F.map (cotensorOverMappingIso_precomp K f E).symm
    rw [F.map_comp, F.map_comp] at w
    let eY : F.obj (flatMapOver Y EK : SSet.{u}) ≅ F.obj IY :=
      F.mapIso (cotensorOverMappingIso K Y E)
    let eX : F.obj (flatMapOver X EK : SSet.{u}) ≅ F.obj IX :=
      F.mapIso (cotensorOverMappingIso K X E)
    exact hasSimplicialHomotopyInverse_of_iso_square (F.map (flatMapOverPrecomp f EK))
      (F.map g) eY.hom eX.hom w
      ((sharpMapOverPrecomp_hasInverse_iff_core f EK hEK).1
        (sharpMapOverPrecomp_of_natural_test f h EK hEK))

end MarkedSSet

end HigherToposTheory
