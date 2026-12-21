module

public import HigherToposTheory.Chapter6.LeftExactAt
public import HigherToposTheory.Chapter7.PointedObjects

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Zero objects, pointed objects, and group objects

Formalization of [HTT Definition 7.2.2.7, Lemma 7.2.2.9, and Lemma 7.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743)
(April 9, 2017, PDF pp. 743–745, printed pp. 725–727).

* **Definition 7.2.2.7** (`IsZeroObject`): a zero object of an ∞-category `C` is a vertex that is
  simultaneously initial and final.
* **Lemma 7.2.2.9** (`isZeroObject_pointedZeroVertex`, `exists_isZeroObject_pointedObjects`,
  `isCategoricalEquivalence_pointedObjectsTarget_of_isZeroObject`): if `C` is an ∞-category with
  a final object `t`, then `pointedObjects C` (`C_*`) has a zero object (namely the image of
  `id_t` from `C_{t/}` via Lemma 7.2.2.8). If `C` already has a zero object, then the forgetful
  functor `pointedObjectsTarget C : C_* ⟶ C` is a categorical equivalence.
* **Group objects and Lemma 7.2.2.10** (`IsGroupObject`, `groupObjects`, `groupObjectsForget`,
  `groupObjectsSection`, `isCategoricalEquivalence_groupObjectsForget`): following Definition
  7.2.2.1, a group object of `C` is a groupoid object `U` with `U₀` final, and `groupObjects C`
  (`Grp(C) ⊆ C^{Δᵒᵖ}`) is the full subcategory spanned by the group objects. For any ∞-category
  `C` admitting finite limits, `pointedObjectsTarget C : C_* ⟶ C` preserves finite limits (in
  particular, `C_*` admits finite limits and `pointedObjectsTarget C` is left exact), so
  postcomposition induces `groupObjectsForget C : Grp(C_*) ⟶ Grp(C)`, and this functor is a
  categorical equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Zero objects (HTT Definition 7.2.2.7) and equivalence helpers -/

/-- **HTT Definition 7.2.2.7.** A zero object of an ∞-category `C` is a vertex that is
simultaneously initial and final. -/
@[expose] def IsZeroObject (C : SSet.{u}) (z : C _⦋0⦌) : Prop :=
  IsInitial C z ∧ IsFinal C z

/-- Defining unfolding of `IsZeroObject`. -/
theorem isZeroObject_iff (C : SSet.{u}) (z : C _⦋0⦌) :
    IsZeroObject C z ↔ IsInitial C z ∧ IsFinal C z :=
  Iff.rfl

/-- Bridge to the shared-library predicate `LeanFormalizations.Quasicategories.IsZero`. -/
theorem isZeroObject_iff_isZero (C : SSet.{u}) (z : C _⦋0⦌) :
    IsZeroObject C z ↔ LeanFormalizations.Quasicategories.IsZero C z :=
  Iff.rfl

/-- In a quasicategory, a vertex is a zero object iff it is both H-initial and H-final
(HTT Definition 1.2.12.1 and Remark 1.2.12.6). -/
theorem isZeroObject_iff_isHInitial_and_isHFinal {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌) :
    IsZeroObject C z ↔ SimplicialMap.IsHInitial z ∧ SimplicialMap.IsHFinal z :=
  and_congr (SimplicialMap.isHInitial_iff_isInitial z).symm
    (SimplicialMap.isHFinal_iff_isFinal z).symm

/-- A categorical equivalence between quasicategories preserves and reflects final objects. -/
theorem isFinal_iff_of_isCategoricalEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (x : C _⦋0⦌) :
    IsFinal D (f.app (op ⦋0⦌) x) ↔ IsFinal C x := by
  rw [← SimplicialMap.isHFinal_iff_isFinal, ← SimplicialMap.isHFinal_iff_isFinal]
  exact SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hf x

/-- A categorical equivalence between quasicategories preserves and reflects initial objects. -/
theorem isInitial_iff_of_isCategoricalEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (x : C _⦋0⦌) :
    IsInitial D (f.app (op ⦋0⦌) x) ↔ IsInitial C x := by
  rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
  exact SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hf x

/-- A categorical equivalence between quasicategories preserves and reflects zero objects. -/
theorem isZeroObject_iff_of_isCategoricalEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (z : C _⦋0⦌) :
    IsZeroObject D (f.app (op ⦋0⦌) z) ↔ IsZeroObject C z :=
  and_congr (isInitial_iff_of_isCategoricalEquivalence hf z)
    (isFinal_iff_of_isCategoricalEquivalence hf z)

/-- Split idempotent criterion: if `α ≫ β = 𝟙 X` and `β ≫ α` is an isomorphism, then `α` is an
isomorphism. -/
private theorem isIso_of_comp_eq_id_of_isIso_comp {V : Type*} [Category V] {X Y : V}
    (α : X ⟶ Y) (β : Y ⟶ X) (hαβ : α ≫ β = 𝟙 X) [IsIso (β ≫ α)] : IsIso α := by
  have hid : (β ≫ α) ≫ (β ≫ α) = β ≫ α := by
    rw [Category.assoc, ← Category.assoc α, hαβ, Category.id_comp]
  have hβα : β ≫ α = 𝟙 Y := (cancel_mono (β ≫ α)).1 (hid.trans (Category.id_comp _).symm)
  exact ⟨⟨β, hαβ, hβα⟩⟩

/-- Helper: equal enriched functors have equal action on enriched homs up to `eqToHom`. -/
private theorem enrichedFunctor_eq_map
    {V : Type*} [Category V] [MonoidalCategory V]
    {A B : Type*} [EnrichedCategory V A] [EnrichedCategory V B]
    {G₁ G₂ : EnrichedFunctor V A B} (h : G₁ = G₂) (x y : A) :
    G₁.map x y ≫ eqToHom (by rw [h]) = G₂.map x y := by
  subst h
  simp

/-- Enriched split retract-section lemma: if `S ⋙ F = 𝟙` and `F ⋙ S` is an enriched equivalence,
then `S` is an enriched equivalence. -/
private theorem isEquivalence_of_section_and_comp_enriched
    {V : Type*} [Category V] [MonoidalCategory V]
    {A B : Type*} [EnrichedCategory V A] [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) (S : EnrichedFunctor V B A)
    (hSF : S.comp V F = EnrichedFunctor.id V B)
    (hFS : EnrichedEquivalence.IsEquivalence (F.comp V S)) :
    EnrichedEquivalence.IsEquivalence S := by
  obtain ⟨ffFS, esFS⟩ := (EnrichedEquivalence.isEquivalence_iff _).1 hFS
  rw [EnrichedEquivalence.isEquivalence_iff]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have hobj : ∀ b : B, F.obj (S.obj b) = b := fun b ↦
      congrFun (congrArg EnrichedFunctor.obj hSF) b
    let α := S.map x y
    let β := F.map (S.obj x) (S.obj y) ≫ eqToHom (by rw [hobj x, hobj y])
    have hαβ : α ≫ β = 𝟙 (x ⟶[V] y) := by
      have h1 := enrichedFunctor_eq_map hSF x y
      change (S.map x y ≫ F.map (S.obj x) (S.obj y)) ≫ eqToHom _ = 𝟙 (x ⟶[V] y) at h1
      exact (Category.assoc _ _ _).symm.trans h1
    have hnat : ∀ (x' y' : B) (hx : x' = x) (hy : y' = y),
        eqToHom (by rw [hx, hy]) ≫ S.map x y = S.map x' y' ≫ eqToHom (by rw [hx, hy]) := by
      rintro _ _ rfl rfl
      simp
    have hβα : β ≫ α = (F.comp V S).map (S.obj x) (S.obj y) ≫
        eqToHom (by
          change (S.obj (F.obj (S.obj x)) ⟶[V] S.obj (F.obj (S.obj y))) = (S.obj x ⟶[V] S.obj y)
          rw [hobj x, hobj y]) := by
      dsimp only [α, β]
      rw [Category.assoc, hnat (F.obj (S.obj x)) (F.obj (S.obj y)) (hobj x) (hobj y)]
      exact (Category.assoc _ _ _).symm
    have : IsIso (β ≫ α) := by
      rw [hβα]
      have : IsIso ((F.comp V S).map (S.obj x) (S.obj y)) := ffFS (S.obj x) (S.obj y)
      infer_instance
    exact isIso_of_comp_eq_id_of_isIso_comp α β hαβ
  · refine ⟨fun a ↦ ?_⟩
    obtain ⟨a', ⟨e⟩⟩ := esFS.mem_essImage a
    exact ⟨F.forget.obj a', ⟨e⟩⟩

/-- If `s ≫ f = 𝟙 B` and `f ≫ s` is a categorical equivalence, then both `s` and `f` are
categorical equivalences (split retract-section case of 2-out-of-6). -/
private theorem isCategoricalEquivalence_of_section_and_comp {A B : SSet.{u}}
    (f : A ⟶ B) (s : B ⟶ A) (hsf : s ≫ f = 𝟙 B)
    (hfs : SimplicialMap.IsCategoricalEquivalence (f ≫ s)) :
    SimplicialMap.IsCategoricalEquivalence s ∧ SimplicialMap.IsCategoricalEquivalence f := by
  let F := simplicialGeometricHomotopyFunctor (coherentRealization.map f)
  let S := simplicialGeometricHomotopyFunctor (coherentRealization.map s)
  have hcomp_sf : EnrichedFunctor.comp SSet.{u}
      (coherentRealization.map s) (coherentRealization.map f) =
      coherentRealization.map (s ≫ f) :=
    (coherentRealization.map_comp s f).symm
  have hcomp_fs : EnrichedFunctor.comp SSet.{u}
      (coherentRealization.map f) (coherentRealization.map s) =
      coherentRealization.map (f ≫ s) :=
    (coherentRealization.map_comp f s).symm
  have hSF : S.comp _ F = EnrichedFunctor.id _ _ := by
    change (simplicialGeometricHomotopyFunctor (coherentRealization.map s)).comp _
        (simplicialGeometricHomotopyFunctor (coherentRealization.map f)) = _
    rw [← enrichedFunctorTransport_comp, hcomp_sf, hsf]
    have hid : coherentRealization.map (𝟙 B) =
        EnrichedFunctor.id SSet.{u} (coherentRealization.obj B) :=
      coherentRealization.map_id B
    rw [hid]
    dsimp only [enrichedFunctorTransport, EnrichedFunctor.id]
    congr 1
    funext x y
    exact CategoryTheory.Functor.map_id _ _
  have hFS : EnrichedEquivalence.IsEquivalence (F.comp _ S) := by
    have hcomp : F.comp _ S =
        simplicialGeometricHomotopyFunctor (coherentRealization.map (f ≫ s)) := by
      change (simplicialGeometricHomotopyFunctor (coherentRealization.map f)).comp _
          (simplicialGeometricHomotopyFunctor (coherentRealization.map s)) = _
      rw [← enrichedFunctorTransport_comp, hcomp_fs]
    rw [hcomp]
    exact hfs
  have hs : SimplicialMap.IsCategoricalEquivalence s :=
    isEquivalence_of_section_and_comp_enriched F S hSF hFS
  exact ⟨hs, hs.of_precomp (hsf.symm ▸ SimplicialMap.IsCategoricalEquivalence.id B)⟩

/-- Restriction of a categorical equivalence of quasicategories to full subcategories that match
under `f` (with the target property closed under isomorphism in the homotopy category) is a
categorical equivalence. -/
private theorem isCategoricalEquivalence_fullSubcategoryMap
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory}
    (hQiso : ∀ {x y : B.HomotopyCategory}, Nonempty (x ≅ y) → (Q x ↔ Q y))
    {f : A ⟶ B} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hPQ : ∀ a : A _⦋0⦌, P (HomotopyCategory.mk a) ↔ Q (HomotopyCategory.mk (f.app (op ⦋0⦌) a)))
    (g : (fullSubcategory A P : SSet.{u}) ⟶ (fullSubcategory B Q : SSet.{u}))
    (hg : g ≫ (fullSubcategory B Q).ι = (fullSubcategory A P).ι ≫ f) :
    SimplicialMap.IsCategoricalEquivalence g := by
  let iA := (fullSubcategory A P).ι
  let iB := (fullSubcategory B Q).ι
  have hff_g : SimplicialMap.IsFullyFaithful g := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    have hff_f : SimplicialMap.IsFullyFaithful f :=
      ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1
    have hf_hi :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        f).1 hff_f (iA.app (op ⦋0⦌) x) (iA.app (op ⦋0⦌) y)
    have hMap1 : LeanFormalizations.Quasicategories.rightMappingSpaceMap (g ≫ iB) x y =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap iB
            (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y) :=
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp g iB x y
    have hMap2 : LeanFormalizations.Quasicategories.rightMappingSpaceMap (iA ≫ f) x y =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap iA x y ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap f
            (iA.app (op ⦋0⦌) x) (iA.app (op ⦋0⦌) y) :=
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp iA f x y
    let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap iA x y) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
    let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap iB
        (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι Q (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)
    let : KanComplex (LeanFormalizations.Quasicategories.rightMappingSpace x y) :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : KanComplex (LeanFormalizations.Quasicategories.rightMappingSpace
        (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)) :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : KanComplex (LeanFormalizations.Quasicategories.rightMappingSpace
        (iA.app (op ⦋0⦌) x) (iA.app (op ⦋0⦌) y)) :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : KanComplex (LeanFormalizations.Quasicategories.rightMappingSpace
        (f.app (op ⦋0⦌) (iA.app (op ⦋0⦌) x)) (f.app (op ⦋0⦌) (iA.app (op ⦋0⦌) y))) :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : KanComplex (LeanFormalizations.Quasicategories.rightMappingSpace
        ((g ≫ iB).app (op ⦋0⦌) x) ((g ≫ iB).app (op ⦋0⦌) y)) :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hf_hi ⊢
    have hcomp1 : categoricalEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (iA ≫ f) x y) := by
      rw [hMap2]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf_hi
    have hcomp2 : categoricalEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (g ≫ iB) x y) := by
      have : g ≫ iB = iA ≫ f := hg
      exact this ▸ hcomp1
    rw [hMap1] at hcomp2
    exact (categoricalEquivalences.cancel_right_of_respectsIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap iB
        (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y))).1 hcomp2
  have hes_g : SimplicialMap.IsEssentiallySurjective g := by
    have hes_f : (SSet.mapHomotopyCategory f).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).2
    obtain ⟨hff_iB⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
    refine ⟨fun y ↦ ?_⟩
    induction y using SSet.HomotopyCategory.rec with
    | mk b =>
      obtain ⟨a₀, ⟨e⟩⟩ := hes_f.mem_essImage (HomotopyCategory.mk (iB.app (op ⦋0⦌) b))
      induction a₀ using SSet.HomotopyCategory.rec with
      | mk a =>
        have hQb : Q (HomotopyCategory.mk (iB.app (op ⦋0⦌) b)) :=
          (mem_fullSubcategory_obj_zero Q _).1 b.property
        have hQfa : Q (HomotopyCategory.mk (f.app (op ⦋0⦌) a)) :=
          (hQiso ⟨e⟩).2 hQb
        have hPa : P (HomotopyCategory.mk a) := (hPQ a).2 hQfa
        let a' : (fullSubcategory A P : SSet.{u}) _⦋0⦌ := ⟨a, (mem_fullSubcategory_obj_zero P a).2 hPa⟩
        have hga : iB.app (op ⦋0⦌) (g.app (op ⦋0⦌) a') = f.app (op ⦋0⦌) a :=
          ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) a'
        let e' : (SSet.mapHomotopyCategory iB).obj (HomotopyCategory.mk (g.app (op ⦋0⦌) a')) ≅
            (SSet.mapHomotopyCategory iB).obj (HomotopyCategory.mk b) :=
          eqToIso (congrArg HomotopyCategory.mk hga) ≪≫ e
        exact ⟨HomotopyCategory.mk a', ⟨hff_iB.preimageIso e'⟩⟩
  exact (SimplicialMap.isGeometricEquivalence_iff g).2 ⟨hff_g, hes_g⟩

/-- Every vertex of `pointedObjects C` has final source in `C`. -/
private theorem isFinal_pointedObjects_source {C : SSet.{u}}
    (x : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsFinal C (((pointedObjects C).ι ≫ arrowEndpoint C 0).app (op ⦋0⦌) x) := by
  let P : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory :=
    fun y ↦ stronglyFinal C ((mapHomotopyCategory (arrowEndpoint C 0)).obj y)
  have hx : x.val ∈ (fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) P).obj (op ⦋0⦌) := by
    rw [← pointedObjects_eq_fullSubcategory C]
    exact x.property
  exact (stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero P x.val).1 hx)

/-- A map into `Fun(Δ¹, C)` lands in `pointedObjects C` whenever every vertex has final source. -/
private theorem range_le_pointedObjects_of_vertices {X C : SSet.{u}}
    (f : X ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : ∀ x : X _⦋0⦌, IsFinal C ((f ≫ arrowEndpoint C 0).app (op ⦋0⦌) x)) :
    Subcomplex.range f ≤ pointedObjects C := by
  rw [pointedObjects_eq_fullSubcategory C]
  exact range_le_fullSubcategory_of_vertices _ f fun x ↦ (stronglyFinal_iff_isFinal _).2 (h x)

/-! ### Section 2: HTT Lemma 7.2.2.9 -/

/-- The full subcategory of pointed objects of a quasicategory is a quasicategory. -/
instance pointedObjects_quasicategory (C : SSet.{u}) [C.Quasicategory] :
    (pointedObjects C : SSet.{u}).Quasicategory := by
  rw [pointedObjects_eq_fullSubcategory C]
  exact fullSubcategory_quasicategory _

/-- Dual of the `K = ∅` case of HTT Proposition 1.2.13.8 (2): a vertex of an undercategory `Y_{r/}`
lying over a final vertex of `Y` is final in `Y_{r/}`. -/
theorem isFinal_simplicialUndercategory_of_isFinal_projection {T Y : SSet.{u}}
    (r : T ⟶ Y) (c : (simplicialUndercategory r) _⦋0⦌)
    (hc : IsFinal Y ((simplicialUndercategoryProjection r).app (op ⦋0⦌) c)) :
    IsFinal (simplicialUndercategory r) c := by
  let e := simplicialUndercategoryOpIso r
  let c' : (simplicialOvercategory (opFunctor.map r)) _⦋0⦌ :=
    e.hom.app (op ⦋0⦌) (opObjEquiv.symm c)
  have hproj : (simplicialOvercategoryProjection (opFunctor.map r)).app (op ⦋0⦌) c' =
      opObjEquiv.symm ((simplicialUndercategoryProjection r).app (op ⦋0⦌) c) := by
    have hcone := simplicialUndercategoryOpIso_coneDiagram r c
    have h1 : SSet.const c' ≫ simplicialOvercategoryProjection (opFunctor.map r) =
        simplicialJoinInl (Δ[0] : SSet.{u}) T.op ≫
          (simplicialOvercategoryVertexEquiv (opFunctor.map r) c').val := by
      have h0 := simplicialOvercategoryProjection_homEquiv (opFunctor.map r) (SSet.yonedaEquiv.symm c')
      have hc' : SSet.yonedaEquiv.symm c' = SSet.const c' := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rw [← hc', h0, simplicialOvercategoryVertexEquiv_apply_val]
    have h2 : SSet.const c ≫ simplicialUndercategoryProjection r =
        simplicialJoinInr T (Δ[0] : SSet.{u}) ≫
          (simplicialUndercategoryVertexEquiv r c).val := by
      have h0 := simplicialUndercategoryProjection_homEquiv r (SSet.yonedaEquiv.symm c)
      have hc0 : SSet.yonedaEquiv.symm c = SSet.const c := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rw [← hc0, h0, simplicialUndercategoryVertexEquiv_apply_val]
    have h3 : simplicialJoinInl (Δ[0] : SSet.{u}) T.op ≫
        oppositeCoconeDiagram (simplicialUndercategoryVertexEquiv r c).val =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u}) ≫
            (simplicialUndercategoryVertexEquiv r c).val) := by
      have hfree := congrArg (· ≫ (oppositeUnderJoinSimplexIso T ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free T ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hfree
      have hfree' := congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) hfree
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at hfree'
      have hstep : simplicialJoinInl (Δ[0] : SSet.{u}) T.op ≫
          (oppositeUnderJoinSimplexIso T ⦋0⦌).inv =
          (stdSimplex.opIso ⦋0⦌).inv ≫
            opFunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u})) := hfree'.symm
      let f0 : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ Y :=
        (simplicialUndercategoryVertexEquiv r c).val
      calc
        simplicialJoinInl (Δ[0] : SSet.{u}) T.op ≫ oppositeCoconeDiagram f0
          = (simplicialJoinInl (Δ[0] : SSet.{u}) T.op ≫
              (oppositeUnderJoinSimplexIso T ⦋0⦌).inv) ≫ opFunctor.map f0 :=
            (Category.assoc _ _ _).symm
        _ = ((stdSimplex.opIso ⦋0⦌).inv ≫
              opFunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u}))) ≫ opFunctor.map f0 :=
            congrArg (· ≫ opFunctor.map f0) hstep
        _ = (stdSimplex.opIso ⦋0⦌).inv ≫
              (opFunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u})) ≫ opFunctor.map f0) :=
            Category.assoc _ _ _
        _ = (stdSimplex.opIso ⦋0⦌).inv ≫
              opFunctor.map (simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ f0) :=
            congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) (opFunctor.map_comp _ _).symm
    have h4 : (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (opFunctor.map r)) ≫
        simplicialOvercategoryProjection (opFunctor.map r) =
        (SSet.const (opObjEquiv.symm ((simplicialUndercategoryProjection r).app (op ⦋0⦌) c)) :
          (Δ[0] : SSet.{u}) ⟶ Y.op) := by
      rw [h1, hcone, h3, ← h2, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, yonedaEquiv_map_op]
      exact congrArg opObjEquiv.symm (SSet.yonedaEquiv_const _)
    have h5 := congrArg SSet.yonedaEquiv h4
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using h5
  have hInit_Yop : IsInitial Y.op ((simplicialOvercategoryProjection (opFunctor.map r)).app
      (op ⦋0⦌) c') := by
    rw [hproj]
    let he2 := (opFunctorCompOpFunctorIso.app Y).symm
    have h : he2.hom.app (op ⦋0⦌) ((simplicialUndercategoryProjection r).app (op ⦋0⦌) c) =
        opObjEquiv.symm (opObjEquiv.symm ((simplicialUndercategoryProjection r).app (op ⦋0⦌) c)) :=
      rfl
    change IsFinal Y.op.op (opObjEquiv.symm (opObjEquiv.symm _))
    rw [← h]
    exact hc.map_iso he2
  have hColim : IsColimitDiagram
      (SSet.const c' : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶
        simplicialOvercategory (opFunctor.map r)) := by
    apply isColimitDiagram_of_isColimitDiagram_comp_projection (opFunctor.map r)
    rw [SSet.const_comp]
    exact (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).2
      (by simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using hInit_Yop)
  have hInit_over : IsInitial (simplicialOvercategory (opFunctor.map r)) c' := by
    have h := (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).1
      hColim
    simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using h
  have hInit_op : IsInitial (simplicialUndercategory r).op (opObjEquiv.symm c) := by
    have h := hInit_over.map_iso (opFunctor.mapIso e.symm)
    change IsInitial (simplicialUndercategory r).op (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) _)) at h
    rwa [Iso.hom_inv_id_app_apply] at h
  let he3 := opFunctorCompOpFunctorIso.app (simplicialUndercategory r)
  have h3 : he3.hom.app (op ⦋0⦌) (opObjEquiv.symm (opObjEquiv.symm c)) = c := rfl
  rw [← h3]
  exact hInit_op.map_iso he3

/-- The identity vertex `id_t` in the undercategory `C_{t/}` of a final object `t` is a zero
object of `C_{t/}`. -/
private theorem isZeroObject_simplicialUndercategoryIdVertex {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) :
    IsZeroObject (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C))
      (simplicialUndercategoryIdVertex t) :=
  ⟨isInitial_simplicialUndercategoryIdVertex t,
    isFinal_simplicialUndercategory_of_isFinal_projection _ _
      (by rw [simplicialUndercategoryProjection_app_idVertex]; exact ht)⟩

/-- The canonical zero object `id_t` of `pointedObjects C` induced by a final vertex `t` of `C`
via `finalUndercategoryToPointed ht`. -/
def pointedZeroVertex {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    (pointedObjects C : SSet.{u}) _⦋0⦌ :=
  (finalUndercategoryToPointed ht).app (op ⦋0⦌) (simplicialUndercategoryIdVertex t)

/-- The forgetful map `pointedObjectsTarget C` sends `pointedZeroVertex ht` to `t`. -/
@[simp]
theorem pointedObjectsTarget_pointedZeroVertex {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    (pointedObjectsTarget C).app (op ⦋0⦌) (pointedZeroVertex ht) = t := by
  have h := ConcreteCategory.congr_hom
    (congr_app (finalUndercategoryToPointed_target ht) (op ⦋0⦌))
    (simplicialUndercategoryIdVertex t)
  exact h.trans (simplicialUndercategoryProjection_app_idVertex t)

/-- **HTT Lemma 7.2.2.9 (part 1, explicit witness).** For any final object `t` of an ∞-category
`C`, the vertex `pointedZeroVertex ht` (`id_t`) is a zero object of `pointedObjects C`. -/
theorem isZeroObject_pointedZeroVertex {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) :
    IsZeroObject (pointedObjects C) (pointedZeroVertex ht) := by
  let : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  exact (isZeroObject_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_finalUndercategoryToPointed ht)
    (simplicialUndercategoryIdVertex t)).2 (isZeroObject_simplicialUndercategoryIdVertex ht)

/-- **HTT Lemma 7.2.2.9 (part 1).** If an ∞-category `C` has a final object, then
`pointedObjects C` has a zero object. -/
theorem exists_isZeroObject_pointedObjects {C : SSet.{u}} [C.Quasicategory]
    (h : ∃ t : C _⦋0⦌, IsFinal C t) :
    ∃ z : (pointedObjects C : SSet.{u}) _⦋0⦌, IsZeroObject (pointedObjects C) z := by
  obtain ⟨t, ht⟩ := h
  exact ⟨pointedZeroVertex ht, isZeroObject_pointedZeroVertex ht⟩

/-- **HTT Lemma 7.2.2.9 (part 2).** If an ∞-category `C` has a zero object, then the forgetful
functor `pointedObjectsTarget C : C_* ⟶ C` is a categorical equivalence. -/
theorem isCategoricalEquivalence_pointedObjectsTarget_of_isZeroObject {C : SSet.{u}}
    [C.Quasicategory] {z : C _⦋0⦌} (hz : IsZeroObject C z) :
    SimplicialMap.IsCategoricalEquivalence (pointedObjectsTarget C) := by
  have hproj : SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection z).1 hz.1
  exact (isCategoricalEquivalence_finalUndercategoryToPointed hz.2).of_precomp
    (by rw [finalUndercategoryToPointed_target hz.2]; exact hproj)

/-- A pointed object `1 → X` is final in `C_*` if and only if its underlying object `X` is final
in `C`. -/
theorem isFinal_pointedObjects_iff {C : SSet.{u}} [C.Quasicategory]
    (x : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsFinal (pointedObjects C) x ↔ IsFinal C ((pointedObjectsTarget C).app (op ⦋0⦌) x) := by
  have hsrc : IsFinal C (((pointedObjects C).ι ≫ arrowEndpoint C 0).app (op ⦋0⦌) x) :=
    isFinal_pointedObjects_source x
  let z := pointedZeroVertex hsrc
  have hz : IsFinal (pointedObjects C) z := (isZeroObject_pointedZeroVertex hsrc).2
  constructor
  · intro hx
    obtain ⟨hTx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
    obtain ⟨hTz⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz).isTerminal_homotopyCategory
    let e : HomotopyCategory.mk x ≅ HomotopyCategory.mk z := hTx.uniqueUpToIso hTz
    let e' : HomotopyCategory.mk ((pointedObjectsTarget C).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk ((pointedObjectsTarget C).app (op ⦋0⦌) z) :=
      (SSet.mapHomotopyCategory (pointedObjectsTarget C)).mapIso e
    rw [← SimplicialMap.isHFinal_iff_isFinal]
    refine (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e').2 ?_
    rw [pointedObjectsTarget_pointedZeroVertex]
    exact (SimplicialMap.isHFinal_iff_isFinal _).2 hsrc
  · intro htx
    let : (simplicialUndercategory
        (SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialUndercategory _
    let f := finalUndercategoryToPointed htx
    have hf : SimplicialMap.IsCategoricalEquivalence f :=
      isCategoricalEquivalence_finalUndercategoryToPointed htx
    have hes : (SSet.mapHomotopyCategory f).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).2
    obtain ⟨y₀, ⟨e⟩⟩ := hes.mem_essImage (HomotopyCategory.mk x)
    induction y₀ using SSet.HomotopyCategory.rec with
    | mk y =>
      let efy : HomotopyCategory.mk (f.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x := e
      have hy_target_iso :
          HomotopyCategory.mk ((simplicialUndercategoryProjection
              (SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ C)).app
              (op ⦋0⦌) y) ≅
            HomotopyCategory.mk ((pointedObjectsTarget C).app (op ⦋0⦌) x) := by
        have hcomp := ConcreteCategory.congr_hom
          (congr_app (finalUndercategoryToPointed_target htx) (op ⦋0⦌)) y
        exact eqToIso (congrArg HomotopyCategory.mk hcomp.symm) ≪≫
          (SSet.mapHomotopyCategory (pointedObjectsTarget C)).mapIso efy
      have hy_proj_final : IsFinal C
          ((simplicialUndercategoryProjection
            (SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ C)).app
            (op ⦋0⦌) y) := by
        rw [← SimplicialMap.isHFinal_iff_isFinal]
        exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso hy_target_iso).2
          ((SimplicialMap.isHFinal_iff_isFinal _).2 htx)
      have hy_final : IsFinal _ y :=
        isFinal_simplicialUndercategory_of_isFinal_projection _ y hy_proj_final
      have hfy_final : IsFinal (pointedObjects C) (f.app (op ⦋0⦌) y) :=
        (isFinal_iff_of_isCategoricalEquivalence hf y).2 hy_final
      rw [← SimplicialMap.isHFinal_iff_isFinal]
      exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso efy).1
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hfy_final)

/-! ### Section 3: Limits in `pointedObjects C` and exactness of `pointedObjectsTarget C` -/

/-- If `C` admits `K`-shaped limits, then every `K`-shaped diagram in `pointedObjects C` admits a
limit diagram whose target evaluation is a limit diagram in `C`. -/
theorem exists_isLimitDiagram_pointedObjects {K C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c)
    (p : K ⟶ (pointedObjects C : SSet.{u})) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (pointedObjects C : SSet.{u}),
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p ∧
      IsLimitDiagram q ∧
      IsLimitDiagram (q ≫ pointedObjectsTarget C) := by
  obtain ⟨q0, hq0_inr, h0_lim, h1_lim, _⟩ :=
    Chapter5.ArrowLimits.exists_pointwiseLimitDiagram_arrow hLim (p ≫ (pointedObjects C).ι)
  let q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C := q0
  have hq'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q' = p ≫ (pointedObjects C).ι := hq0_inr
  have h0_lim' : IsLimitDiagram (q' ≫ arrowEndpoint C 0) := h0_lim
  have h1_lim' : IsLimitDiagram (q' ≫ arrowEndpoint C 1) := h1_lim
  have h0_verts : ∀ v : K _⦋0⦌,
      IsTruncatedObject (-2)
        ((simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ (q' ≫ arrowEndpoint C 0)).app (op ⦋0⦌) v) := by
    intro v
    rw [isTruncatedObject_neg_two_iff_isFinal]
    have hv : (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ (q' ≫ arrowEndpoint C 0)).app (op ⦋0⦌) v =
        (((pointedObjects C).ι ≫ arrowEndpoint C 0).app (op ⦋0⦌)) (p.app (op ⦋0⦌) v) := by
      have hcomp : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ (q' ≫ arrowEndpoint C 0) =
          p ≫ ((pointedObjects C).ι ≫ arrowEndpoint C 0) := by
        rw [← Category.assoc, hq'_inr, Category.assoc]
      exact ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) v
    rw [hv]
    exact isFinal_pointedObjects_source (p.app (op ⦋0⦌) v)
  have h0_cone : IsFinal C (SSet.yonedaEquiv
      (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ (q' ≫ arrowEndpoint C 0))) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1 (h0_lim'.isTruncatedObject h0_verts)
  have hRange : Subcomplex.range q' ≤ pointedObjects C := by
    rw [pointedObjects_eq_fullSubcategory C]
    refine simplicialJoin_range_le_fullSubcategory _ q' ?_ ?_
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hv
      exact (stronglyFinal_iff_isFinal _).2 h0_cone
    · apply range_le_fullSubcategory_of_vertices
      intro v
      exact (stronglyFinal_iff_isFinal _).2
        ((isTruncatedObject_neg_two_iff_isFinal _).1 (h0_verts v))
  let q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.lift q' hRange
  have hq_ι : q ≫ (pointedObjects C).ι = q' := Subcomplex.lift_ι q' hRange
  have hq_inr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p := by
    apply (cancel_mono (pointedObjects C).ι).1
    rw [Category.assoc, hq_ι, hq'_inr]
  have hq_lim : IsLimitDiagram q := by
    have hff : SimplicialMap.IsFullyFaithful (pointedObjects C).ι := by
      rw [pointedObjects_eq_fullSubcategory C]
      exact isFullyFaithful_fullSubcategory_ι _
    apply isLimitDiagram_of_fullyFaithful hff
    rw [hq_ι]
    exact Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval q' h0_lim' h1_lim'
  have hq_target : IsLimitDiagram (q ≫ pointedObjectsTarget C) := by
    rw [pointedObjectsTarget, ← Category.assoc, hq_ι]
    exact h1_lim'
  exact ⟨q, hq_inr, hq_lim, hq_target⟩

/-- If `C` admits `K`-shaped limits, then `pointedObjectsTarget C` preserves every `K`-shaped
limit diagram. -/
theorem isLimitDiagram_pointedObjectsTarget {K C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (r : K ⟶ C), ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (pointedObjects C : SSet.{u}))
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ pointedObjectsTarget C) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  obtain ⟨q', hq'_inr, hq'_lim, hq'_target⟩ := exists_isLimitDiagram_pointedObjects hLim p
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let c' : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨q', hq'_inr⟩
  have hc : IsInfinityLimit p c := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hq
  have hc' : IsInfinityLimit p c' := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hq'_lim
  obtain ⟨hTc⟩ := ((isInfinityLimit_iff_isHFinal p c).1 hc).isTerminal_homotopyCategory
  obtain ⟨hTc'⟩ := ((isInfinityLimit_iff_isHFinal p c').1 hc').isTerminal_homotopyCategory
  let e : HomotopyCategory.mk c ≅ HomotopyCategory.mk c' := hTc.uniqueUpToIso hTc'
  let post := simplicialOvercategoryPostcomp p (pointedObjectsTarget C)
  let e' : HomotopyCategory.mk (post.app (op ⦋0⦌) c) ≅
      HomotopyCategory.mk (post.app (op ⦋0⦌) c') :=
    (SSet.mapHomotopyCategory post).mapIso e
  have hval (x : (simplicialOvercategory p) _⦋0⦌) :
      (simplicialOvercategoryVertexEquiv (p ≫ pointedObjectsTarget C)
        (post.app (op ⦋0⦌) x)).val =
      (simplicialOvercategoryVertexEquiv p x).val ≫ pointedObjectsTarget C := by
    have hy : SSet.yonedaEquiv.symm (post.app (op ⦋0⦌) x) =
        SSet.yonedaEquiv.symm x ≫ post := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, hy, simplicialOvercategoryHomEquiv_postcomp,
      ← simplicialOvercategoryVertexEquiv_apply_val]
  have hpost_c' : IsInfinityLimit (p ≫ pointedObjectsTarget C) (post.app (op ⦋0⦌) c') := by
    rw [isInfinityLimit_iff_isLimitDiagram, hval c']
    have hq'val : (simplicialOvercategoryVertexEquiv p c').val = q' := by
      dsimp only [c']
      rw [Equiv.apply_symm_apply]
    rw [hq'val]
    exact hq'_target
  have hpost_c : IsInfinityLimit (p ≫ pointedObjectsTarget C) (post.app (op ⦋0⦌) c) := by
    rw [isInfinityLimit_iff_isHFinal]
    exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e').2
      ((isInfinityLimit_iff_isHFinal _ _).1 hpost_c')
  have hres := (isInfinityLimit_iff_isLimitDiagram _ _).1 hpost_c
  rw [hval c] at hres
  have hqval : (simplicialOvercategoryVertexEquiv p c).val = q := by
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  rwa [hqval] at hres

/-- Helper unpacking `AdmitsFiniteColimits C.op` into existence of limit diagrams for finite
shapes `K`. -/
private theorem exists_isLimitDiagram_of_admitsFiniteColimits_op {C : SSet.{u}}
    (hC : AdmitsFiniteColimits C.op) (K : SSet.{u}) [K.Finite] (r : K ⟶ C) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧ IsLimitDiagram c := by
  obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) K r
  exact ⟨(simplicialOvercategoryVertexEquiv r v).val,
    (simplicialOvercategoryVertexEquiv r v).property,
    (isInfinityLimit_iff_isLimitDiagram r v).1 hv⟩

/-- If an ∞-category `C` admits finite limits, then `pointedObjects C` also admits finite
limits. -/
theorem admitsFiniteColimits_op_pointedObjects {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    AdmitsFiniteColimits (pointedObjects C : SSet.{u}).op := by
  rw [admitsFiniteColimits_op_iff_exists_isInfinityLimit]
  intro K _ p
  obtain ⟨q, hq_inr, hq_lim, _⟩ := exists_isLimitDiagram_pointedObjects
    (exists_isLimitDiagram_of_admitsFiniteColimits_op hC K) p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq_inr⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact hq_lim

/-- If an ∞-category `C` admits finite limits, then `pointedObjectsTarget C : C_* ⟶ C` is left
exact (preserves all finite limits). -/
theorem isLeftExact_pointedObjectsTarget {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    IsLeftExact (pointedObjectsTarget C) := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_pointedObjects hC)]
  intro K _ q hq
  exact isLimitDiagram_pointedObjectsTarget
    (exists_isLimitDiagram_of_admitsFiniteColimits_op hC K) q hq

/-- If an ∞-category `C` admits finite limits, then `pointedObjectsTarget C` is left exact at
every object. -/
theorem isLeftExactAt_pointedObjectsTarget {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (z : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsLeftExactAt (pointedObjectsTarget C) z :=
  (isLeftExact_pointedObjectsTarget hC).isLeftExactAt z

/-- Any ∞-category admitting finite limits has a final object (limit of the empty diagram). -/
private theorem exists_isFinal_of_admitsFiniteColimits_op {C : SSet.{u}}
    (hC : AdmitsFiniteColimits C.op) : ∃ t : C _⦋0⦌, IsFinal C t := by
  let E : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (PEmpty.{u + 1})
  have : (⊥_ SSet.{u}).Finite := by
    have : IsEmpty (⊥_ SSet.{u}).N :=
      ⟨fun x ↦ ((initial.to E).app (op ⦋x.dim⦌) x.simplex).elim⟩
    exact ⟨inferInstance⟩
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit C.op).1 hC
    (⊥_ SSet.{u}) (initial.to C.op)
  have hinit : IsInitial C.op (SSet.yonedaEquiv
      (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialUndercategoryVertexEquiv (initial.to C.op) c).val)) := by
    have hcolim := (isInfinityColimit_iff_isColimitDiagram _ c).1 hc
    exact (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).1
      hcolim
  let v := SSet.yonedaEquiv
      (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialUndercategoryVertexEquiv (initial.to C.op) c).val)
  let t : C _⦋0⦌ := opObjEquiv v
  let he := opFunctorCompOpFunctorIso.app C
  have ht : he.hom.app (op ⦋0⦌) (opObjEquiv.symm v) = t := by
    change opObjEquiv (opObjEquiv.symm (opObjEquiv (opObjEquiv.symm (opObjEquiv v)))) = t
    simp [t]
  refine ⟨t, ?_⟩
  rw [← ht]
  exact hinit.map_iso he

/-! ### Section 4: Group objects and HTT Lemma 7.2.2.10 -/

/-- **HTT Definition 7.2.2.1 (group objects).** A group object of an ∞-category `C` is a groupoid
object `U : N(Δ)ᵒᵖ ⟶ C` for which `U₀` is a final object of `C`. -/
@[expose] def IsGroupObject {C : SSet.{u}} (U : SimplicialObjectIn C) : Prop :=
  IsGroupoidObject U ∧ IsFinal C (SSet.yonedaEquiv (U.degree 0))

/-- Defining unfolding of `IsGroupObject`. -/
theorem isGroupObject_iff {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsGroupObject U ↔ IsGroupoidObject U ∧ IsFinal C (SSet.yonedaEquiv (U.degree 0)) :=
  Iff.rfl

/-- The object property on `h(C^{Δᵒᵖ})` selecting group objects of `C`. -/
@[expose] def groupObjectProperty (C : SSet.{u}) :
    ObjectProperty (simplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsGroupObject (simplicialObjectVertexEquiv C (SSet.HomotopyCategory.objEquiv X))

/-- **HTT Definition 7.2.2.1.** The full subcategory `Grp(C) ⊆ C^{Δᵒᵖ}` spanned by the group
objects of `C`. -/
@[expose] def groupObjects (C : SSet.{u}) : (simplicialObjectCategory C).Subcomplex :=
  fullSubcategory (simplicialObjectCategory C) (groupObjectProperty C)

/-- The full subcategory `Grp(C)` of a quasicategory `C` is a quasicategory. -/
instance groupObjects_quasicategory (C : SSet.{u}) [C.Quasicategory] :
    (groupObjects C : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory (groupObjectProperty C)

/-- A vertex of `C^{Δᵒᵖ}` belongs to `groupObjects C` if and only if the corresponding simplicial
object is a group object. -/
theorem mem_groupObjects_obj_zero_iff {C : SSet.{u}}
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    x ∈ (groupObjects C).obj (op ⦋0⦌) ↔
      IsGroupObject (simplicialObjectVertexEquiv C x) := by
  rw [groupObjects, mem_fullSubcategory_obj_zero]
  rfl

/-- Postcomposition with a functor `f : C ⟶ D` commutes with `simplicialObjectVertexEquiv`. -/
private theorem simplicialObjectVertexEquiv_postcomp {C D : SSet.{u}} (f : C ⟶ D)
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    simplicialObjectVertexEquiv D
        (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x) =
      simplicialObjectVertexEquiv C x ≫ f := by
  have hy : SSet.yonedaEquiv.symm (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm x ≫ (ihom (simplexCategoryNerve.{u}).op).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
  rw [hy, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- Postcomposition commutes with taking the degree-`n` object of a simplicial object. -/
private theorem simplicialObjectIn_degree_comp {C D : SSet.{u}} (U : SimplicialObjectIn C)
    (f : C ⟶ D) (n : ℕ) :
    SSet.yonedaEquiv (SimplicialObjectIn.degree (U ≫ f) n) =
      f.app (op ⦋0⦌) (SSet.yonedaEquiv (U.degree n)) := by
  rw [SimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- A functor that is left exact at `U₀` and carries `U₀` to a final object carries the group
object `U` to a group object. -/
theorem IsGroupObject.comp_of_isLeftExactAt {C D : SSet.{u}} {U : SimplicialObjectIn C}
    (hU : IsGroupObject U) {f : C ⟶ D}
    (hLex : IsLeftExactAt f (SSet.yonedaEquiv (U.degree 0)))
    (hFin : IsFinal D (f.app (op ⦋0⦌) (SSet.yonedaEquiv (U.degree 0)))) :
    IsGroupObject (U ≫ f) :=
  ⟨hU.1.comp_of_isLeftExactAt hLex, by
    rwa [simplicialObjectIn_degree_comp]⟩

/-- A categorical equivalence between quasicategories preserves and reflects group objects. -/
theorem isGroupObject_comp_iff_of_isCategoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (U : SimplicialObjectIn C) :
    IsGroupObject (U ≫ f) ↔ IsGroupObject U := by
  constructor
  · rintro ⟨hGpd, hFin⟩
    refine ⟨fun n S T s hST h ↦ ?_, ?_⟩
    · have hsq := hGpd n S T s hST h
      rw [SimplicialObjectRestriction.faceSquareDiagram_comp] at hsq
      exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hf _).1 hsq
    · rw [simplicialObjectIn_degree_comp] at hFin
      exact (isFinal_iff_of_isCategoricalEquivalence hf _).1 hFin
  · rintro ⟨hGpd, hFin⟩
    refine ⟨fun n S T s hST h ↦ ?_, ?_⟩
    · rw [SimplicialObjectRestriction.faceSquareDiagram_comp]
      exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hf _).2 (hGpd n S T s hST h)
    · rw [simplicialObjectIn_degree_comp]
      exact (isFinal_iff_of_isCategoricalEquivalence hf _).2 hFin

/-- The vertex of `N(Δ)ᵒᵖ` corresponding to `[0]`. -/
private def simplexZeroVertex : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))

/-- Evaluating a simplicial object at degree `0` via `simplexZeroVertex`. -/
private theorem simplicialObjectIn_degree_zero_eq {C : SSet.{u}} (U : SimplicialObjectIn C) :
    SSet.yonedaEquiv (U.degree 0) = U.app (op ⦋0⦌) simplexZeroVertex :=
  SimplicialObjectIn.yonedaEquiv_degree U 0

/-- A vertex `x` of `C` is final iff the constant left cone `Δ⁰ ⋆ ⊥ ⟶ C` at `x` is a limit
diagram. -/
private theorem isFinal_iff_isLimitDiagram_empty {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔
      IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ C) := by
  let q : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C := SSet.const x
  change IsFinal C x ↔ IsLimitDiagram q
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
  have hI : Limits.IsInitial (⊥_ SSet.{u}).op := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact initialIsInitial.isInitialObj SSet.opFunctor
  let q' : simplicialJoin (⊥_ SSet.{u}).op (Δ[0] : SSet.{u}) ⟶ C.op := oppositeLimitConeDiagram q
  change IsFinal C x ↔ IsColimitDiagram q'
  rw [isColimitDiagram_iff_isInitial_of_isInitial hI]
  have hcone : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}).op (Δ[0] : SSet.{u}) ≫
      q') = opObjEquiv.symm x := by
    have hop : opFunctor.map (SSet.const x : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C) =
        SSet.const (opObjEquiv.symm x) := by
      ext n s
      rfl
    have hq' : q' = SSet.const (opObjEquiv.symm x) := by
      change (simplicialLeftConeOpIso (⊥_ SSet.{u})).inv ≫
          opFunctor.map (SSet.const x : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C) = _
      rw [hop, SSet.comp_const]
      rfl
    have hcomp : simplicialJoinInr (⊥_ SSet.{u}).op (Δ[0] : SSet.{u}) ≫ q' =
        SSet.const (opObjEquiv.symm x) := by
      rw [hq', SSet.comp_const]
    exact (congrArg SSet.yonedaEquiv hcomp).trans (SSet.yonedaEquiv_const _)
  rw [hcone]
  constructor
  · intro hx
    let he := (opFunctorCompOpFunctorIso.app C).symm
    have h : he.hom.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x) := rfl
    change IsFinal C.op.op (opObjEquiv.symm (opObjEquiv.symm x))
    rw [← h]
    exact hx.map_iso he
  · intro hx
    let he := opFunctorCompOpFunctorIso.app C
    have h : he.hom.app (op ⦋0⦌) (opObjEquiv.symm (opObjEquiv.symm x)) = x := rfl
    rw [← h]
    exact hx.map_iso he

/-- `groupObjectProperty C` is closed under isomorphism in `h(C^{Δᵒᵖ})`. -/
private theorem groupObjectProperty_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {x y : (simplicialObjectCategory C).HomotopyCategory} (e : Nonempty (x ≅ y)) :
    groupObjectProperty C x ↔ groupObjectProperty C y := by
  obtain ⟨e⟩ := e
  induction x using SSet.HomotopyCategory.rec with
  | mk u =>
    induction y using SSet.HomotopyCategory.rec with
    | mk v =>
      let U := simplicialObjectVertexEquiv C u
      let V := simplicialObjectVertexEquiv C v
      have hClass : functionSpaceIsoClass U = functionSpaceIsoClass V := by
        have hIso : HomotopyCategory.mk (SSet.yonedaEquiv (curry (fst _ _ ≫ U))) ≅
            HomotopyCategory.mk (SSet.yonedaEquiv (curry (fst _ _ ≫ V))) := by
          have hu : SSet.yonedaEquiv (curry (fst _ _ ≫ U)) = u :=
            (simplicialObjectVertexEquiv C).left_inv u
          have hv : SSet.yonedaEquiv (curry (fst _ _ ≫ V)) = v :=
            (simplicialObjectVertexEquiv C).left_inv v
          rw [hu, hv]
          exact e
        exact Quotient.sound ⟨hIso⟩
      have hHom : AreHomotopic U V := (areHomotopic_iff_functionSpaceIsoClass_eq U V).2 hClass
      have hGpd : IsGroupoidObject U ↔ IsGroupoidObject V := by
        refine forall_congr' fun n ↦ forall_congr' fun S ↦ forall_congr' fun T ↦
          forall_congr' fun s ↦ forall_congr' fun hST ↦ forall_congr' fun h ↦ ?_
        have hEqU : SimplicialObjectRestriction.faceSquareDiagram U S T s h =
            SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{u}).op) S T s h ≫ U := by
          rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
        have hEqV : SimplicialObjectRestriction.faceSquareDiagram V S T s h =
            SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{u}).op) S T s h ≫ V := by
          rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
        rw [hEqU, hEqV]
        exact isLimitDiagram_iff_of_areHomotopic (hHom.comp_left _)
      have hFin : IsFinal C (SSet.yonedaEquiv (U.degree 0)) ↔
          IsFinal C (SSet.yonedaEquiv (V.degree 0)) := by
        rw [isFinal_iff_isLimitDiagram_empty, isFinal_iff_isLimitDiagram_empty,
          simplicialObjectIn_degree_zero_eq, simplicialObjectIn_degree_zero_eq]
        have hU0 : (SSet.const (U.app (op ⦋0⦌) simplexZeroVertex) :
            simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ C) =
            (SSet.const simplexZeroVertex.{u} :
              simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op) ≫ U :=
          (SSet.const_comp _ _).symm
        have hV0 : (SSet.const (V.app (op ⦋0⦌) simplexZeroVertex) :
            simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ C) =
            (SSet.const simplexZeroVertex.{u} :
              simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op) ≫ V :=
          (SSet.const_comp _ _).symm
        rw [hU0, hV0]
        exact isLimitDiagram_iff_of_areHomotopic (hHom.comp_left _)
      exact and_congr hGpd hFin

/-- The functor `Grp(C) ⟶ Grp(D)` induced by a functor `f : C ⟶ D` that preserves group
objects. -/
def groupObjectsMap {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ f)) :
    (groupObjects C : SSet.{u}) ⟶ (groupObjects D : SSet.{u}) :=
  Subcomplex.lift ((groupObjects C).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change IsGroupObject (simplicialObjectVertexEquiv D
      (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x.val))
    rw [simplicialObjectVertexEquiv_postcomp]
    exact hf _ ((mem_groupObjects_obj_zero_iff x.val).1 x.property))

@[reassoc (attr := simp)]
theorem groupObjectsMap_ι {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ f)) :
    groupObjectsMap f hf ≫ (groupObjects D).ι =
      (groupObjects C).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f :=
  Subcomplex.lift_ι _ _

/-- A categorical equivalence of quasicategories induces a categorical equivalence on `Grp(-)`. -/
theorem isCategoricalEquivalence_groupObjectsMap {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hGrp : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ f)) :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsMap f hGrp) := by
  refine isCategoricalEquivalence_fullSubcategoryMap
    (fun h ↦ groupObjectProperty_iff_of_iso h)
    (hf.functorSimplicialSet_postcomp (simplexCategoryNerve.{u}).op)
    (fun a ↦ ?_) (groupObjectsMap f hGrp) (groupObjectsMap_ι f hGrp)
  change IsGroupObject (simplicialObjectVertexEquiv C a) ↔
    IsGroupObject (simplicialObjectVertexEquiv D
      (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) a))
  rw [simplicialObjectVertexEquiv_postcomp]
  exact (isGroupObject_comp_iff_of_isCategoricalEquivalence hf _).symm

/-- For an ∞-category `C` admitting finite limits, `pointedObjectsTarget C` preserves group
objects. -/
theorem IsGroupObject.comp_pointedObjectsTarget {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {U : SimplicialObjectIn (pointedObjects C)}
    (hU : IsGroupObject U) :
    IsGroupObject (U ≫ pointedObjectsTarget C) :=
  hU.comp_of_isLeftExactAt (isLeftExactAt_pointedObjectsTarget hC _)
    ((isFinal_pointedObjects_iff _).1 hU.2)

/-- The forgetful functor `Grp(C_*) ⟶ Grp(C)` induced by `pointedObjectsTarget C` (for `C`
admitting finite limits). -/
def groupObjectsForget (C : SSet.{u}) [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) :
    (groupObjects (pointedObjects C) : SSet.{u}) ⟶ (groupObjects C : SSet.{u}) :=
  groupObjectsMap (pointedObjectsTarget C) (fun _ hU ↦ hU.comp_pointedObjectsTarget hC)

@[reassoc (attr := simp)]
theorem groupObjectsForget_ι (C : SSet.{u}) [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) :
    groupObjectsForget C hC ≫ (groupObjects C).ι =
      (groupObjects (pointedObjects C)).ι ≫
        (ihom (simplexCategoryNerve.{u}).op).map (pointedObjectsTarget C) :=
  groupObjectsMap_ι _ _

/-! #### Natural transformation `T : Δ¹ × N(Δ)ᵒᵖ ⟶ N(Δ)ᵒᵖ` and the section `s : Grp(C) ⟶ Grp(C_*)` -/

/-- The unique morphism `[n] ⟶ [0]` in `SimplexCategory`. -/
private def simplexToZero (n : SimplexCategory) : n ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk (OrderHom.const _ 0)

private theorem simplexToZero_unique {n : SimplexCategory} (f : n ⟶ ⦋0⦌) :
    f = simplexToZero n := by
  ext i
  exact congrArg Fin.val (Fin.eq_zero _)

/-- The ordinary functor `[1] × Δᵒᵖ ⟶ Δᵒᵖ` representing the natural transformation from the
constant functor `[0]` to the identity functor on `Δᵒᵖ`. -/
private def simplexInitialNatFunctor :
    ULift.{u} (Fin 2) × (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ where
  obj p :=
    match p.1.down with
    | ⟨0, _⟩ => op (AsSmall.up.obj ⦋0⦌)
    | ⟨1, _⟩ => p.2
  map {p q} f := by
    rcases p with ⟨⟨⟨p1, hp1⟩⟩, p2⟩
    rcases q with ⟨⟨⟨q1, hq1⟩⟩, q2⟩
    have hle : p1 ≤ q1 := f.1.down.down
    match p1, hp1, q1, hq1 with
    | 0, _, 0, _ => exact 𝟙 _
    | 0, _, 1, _ => exact op (AsSmall.up.map (simplexToZero (AsSmall.down.obj q2.unop)))
    | 1, _, 0, _ => exact absurd hle (by decide)
    | 1, _, 1, _ => exact f.2
  map_id p := by
    rcases p with ⟨⟨⟨p1, hp1⟩⟩, p2⟩
    match p1, hp1 with
    | 0, _ => rfl
    | 1, _ => rfl
  map_comp {p q r} f g := by
    rcases p with ⟨⟨⟨p1, hp1⟩⟩, p2⟩
    rcases q with ⟨⟨⟨q1, hq1⟩⟩, q2⟩
    rcases r with ⟨⟨⟨r1, hr1⟩⟩, r2⟩
    have h1 : p1 ≤ q1 := f.1.down.down
    have h2 : q1 ≤ r1 := g.1.down.down
    match p1, hp1, q1, hq1, r1, hr1 with
    | 0, _, 0, _, 0, _ => simp
    | 0, _, 0, _, 1, _ => simp
    | 0, _, 1, _, 1, _ =>
      apply Quiver.Hom.unop_inj
      apply AsSmall.equiv.inverse.map_injective
      exact (simplexToZero_unique _).trans (simplexToZero_unique _).symm
    | 1, _, 1, _, 1, _ => rfl
    | 0, _, 1, _, 0, _ => exact absurd h2 (by decide)
    | 1, _, 0, _, 0, _ => exact absurd h1 (by decide)
    | 1, _, 0, _, 1, _ => exact absurd h1 (by decide)
    | 1, _, 1, _, 0, _ => exact absurd h2 (by decide)

private def endpointSliceFunctor (i : Fin 2) :
    (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤
      ULift.{u} (Fin 2) × (AsSmall.{u} SimplexCategory)ᵒᵖ where
  obj n := (ULift.up i, n)
  map f := (𝟙 (ULift.up i), f)

private def simplexOpIso :
    (simplexCategoryNerve.{u}).op ≅ nerve (AsSmall.{u} SimplexCategory)ᵒᵖ :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).symm

private theorem leftCylinderEndpoint_nerveProd (i : Fin 2) :
    leftCylinderEndpoint i (simplexCategoryNerve.{u}).op ≫
      ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
      nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ =
      simplexOpIso.{u}.hom ≫ nerveMap (endpointSliceFunctor i) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  have hL : ((leftCylinderEndpoint i (simplexCategoryNerve.{u}).op ≫
        ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
        nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ).app n x) =
      (((stdSimplex.isoNerve.{u} 1).hom.app n
          ((SSet.const (stdSimplex.obj₀Equiv.symm i)).app n x)).prod'
        (simplexOpIso.{u}.hom.app n x)) := by
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  rw [hL]
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl)
    (fun _ _ _ ↦ heq_of_eq (Prod.ext (Subsingleton.elim _ _) rfl))

/-- The simplicial natural transformation `T : Δ¹ ⊗ N(Δ)ᵒᵖ ⟶ N(Δ)ᵒᵖ` from the constant functor
taking value `[0]` to the identity functor (HTT Lemma 7.2.2.10). -/
private def simplexInitialNatMap :
    (Δ[1] : SSet.{u}) ⊗ (simplexCategoryNerve.{u}).op ⟶ (simplexCategoryNerve.{u}).op :=
  ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
    nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ ≫
    nerveMap simplexInitialNatFunctor ≫
    simplexOpIso.{u}.inv

/-- Evaluating `simplexInitialNatMap` at endpoint `0` gives the constant map at `[0]`. -/
private theorem leftCylinderEndpoint_zero_simplexInitialNatMap :
    leftCylinderEndpoint 0 (simplexCategoryNerve.{u}).op ≫ simplexInitialNatMap.{u} =
      SSet.const simplexZeroVertex.{u} := by
  unfold simplexInitialNatMap
  have h1 : leftCylinderEndpoint 0 (simplexCategoryNerve.{u}).op ≫
      (((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
        nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ) ≫
      nerveMap simplexInitialNatFunctor ≫ simplexOpIso.{u}.inv =
      (simplexOpIso.{u}.hom ≫ nerveMap (endpointSliceFunctor 0)) ≫
      nerveMap simplexInitialNatFunctor ≫ simplexOpIso.{u}.inv := by
    rw [← Category.assoc, leftCylinderEndpoint_nerveProd 0]
  have h0 : leftCylinderEndpoint 0 (simplexCategoryNerve.{u}).op ≫
      ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
      nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ ≫
      nerveMap simplexInitialNatFunctor ≫ simplexOpIso.{u}.inv =
      simplexOpIso.{u}.hom ≫
      (nerveMap (endpointSliceFunctor 0) ≫ nerveMap simplexInitialNatFunctor) ≫
      simplexOpIso.{u}.inv := by
    simpa only [Category.assoc] using h1
  have hcomp : nerveMap (endpointSliceFunctor.{u} 0) ≫ nerveMap simplexInitialNatFunctor.{u} =
      nerveMap (endpointSliceFunctor.{u} 0 ⋙ simplexInitialNatFunctor.{u}) :=
    (nerveFunctor.map_comp (endpointSliceFunctor.{u} 0).toCatHom
      simplexInitialNatFunctor.{u}.toCatHom).symm
  have hF : endpointSliceFunctor.{u} 0 ⋙ simplexInitialNatFunctor.{u} =
      (Functor.const ((AsSmall.{u} SimplexCategory)ᵒᵖ)).obj (op (AsSmall.up.obj ⦋0⦌)) :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  have hconst : nerveMap ((Functor.const ((AsSmall.{u} SimplexCategory)ᵒᵖ)).obj
        (op (AsSmall.up.obj ⦋0⦌))) =
      SSet.const (nerveVertex (op (AsSmall.up.obj ⦋0⦌))) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  rw [h0, hcomp, hF, hconst, ← Category.assoc, SSet.comp_const, SSet.const_comp]
  congr 1
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

/-- Evaluating `simplexInitialNatMap` at endpoint `1` gives the identity on `N(Δ)ᵒᵖ`. -/
private theorem leftCylinderEndpoint_one_simplexInitialNatMap :
    leftCylinderEndpoint 1 (simplexCategoryNerve.{u}).op ≫ simplexInitialNatMap.{u} =
      𝟙 (simplexCategoryNerve.{u}).op := by
  unfold simplexInitialNatMap
  have h1 : leftCylinderEndpoint 1 (simplexCategoryNerve.{u}).op ≫
      (((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
        nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ) ≫
      nerveMap simplexInitialNatFunctor ≫ simplexOpIso.{u}.inv =
      (simplexOpIso.{u}.hom ≫ nerveMap (endpointSliceFunctor 1)) ≫
      nerveMap simplexInitialNatFunctor ≫ simplexOpIso.{u}.inv := by
    rw [← Category.assoc, leftCylinderEndpoint_nerveProd 1]
  have h0 : leftCylinderEndpoint 1 (simplexCategoryNerve.{u}).op ≫
      ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ simplexOpIso.{u}.hom) ≫
      nerveProdComparison (ULift.{u} (Fin 2)) (AsSmall.{u} SimplexCategory)ᵒᵖ ≫
      nerveMap simplexInitialNatFunctor ≫ simplexOpIso.{u}.inv =
      simplexOpIso.{u}.hom ≫
      (nerveMap (endpointSliceFunctor 1) ≫ nerveMap simplexInitialNatFunctor) ≫
      simplexOpIso.{u}.inv := by
    simpa only [Category.assoc] using h1
  have hcomp : nerveMap (endpointSliceFunctor.{u} 1) ≫ nerveMap simplexInitialNatFunctor.{u} =
      nerveMap (endpointSliceFunctor.{u} 1 ⋙ simplexInitialNatFunctor.{u}) :=
    (nerveFunctor.map_comp (endpointSliceFunctor.{u} 1).toCatHom
      simplexInitialNatFunctor.{u}.toCatHom).symm
  have hF : endpointSliceFunctor.{u} 1 ⋙ simplexInitialNatFunctor.{u} =
      𝟭 ((AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  rw [h0, hcomp, hF]
  have hid : nerveMap (𝟭 ((AsSmall.{u} SimplexCategory)ᵒᵖ)) = 𝟙 _ :=
    nerveFunctor.map_id (Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ)
  rw [hid, Category.id_comp, Iso.hom_inv_id]

/-- The natural transformation `C^{Δᵒᵖ} ⟶ (Fun(Δ¹, C))^{Δᵒᵖ}` induced by `T : Δ¹ × N(Δ)ᵒᵖ ⟶ N(Δ)ᵒᵖ`,
carrying a simplicial object `U` to the simplicial arrow `U₀ → U•`. -/
private def simplicialObjectArrowSection (C : SSet.{u}) :
    simplicialObjectCategory C ⟶ simplicialObjectCategory ((ihom (Δ[1] : SSet.{u})).obj C) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ (Δ[1] : SSet.{u}) (simplexCategoryNerve.{u}).op (simplicialObjectCategory C)).inv ≫
      (simplexInitialNatMap.{u} ▷ simplicialObjectCategory C) ≫
      MonoidalClosed.uncurry (𝟙 (simplicialObjectCategory C))))

/-- `simplicialObjectArrowSection` is strictly natural in `C`. -/
private theorem simplicialObjectArrowSection_natural {C D : SSet.{u}} (f : C ⟶ D) :
    simplicialObjectArrowSection C ≫
        (ihom (simplexCategoryNerve.{u}).op).map ((ihom (Δ[1] : SSet.{u})).map f) =
      (ihom (simplexCategoryNerve.{u}).op).map f ≫ simplicialObjectArrowSection D := by
  let K := (simplexCategoryNerve.{u}).op
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  unfold simplicialObjectArrowSection
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have hswap : ((Δ[1] : SSet.{u}) ◁ K ◁ (ihom K).map f) ≫
      (α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory D)).inv ≫
      (simplexInitialNatMap.{u} ▷ simplicialObjectCategory D) =
      (α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory C)).inv ≫
      (simplexInitialNatMap.{u} ▷ simplicialObjectCategory C) ≫
      (K ◁ (ihom K).map f) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b, c⟩
    rfl
  calc
    ((α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory C)).inv ≫
        simplexInitialNatMap.{u} ▷ simplicialObjectCategory C ≫
        uncurry (𝟙 (simplicialObjectCategory C))) ≫ f
      = (α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory C)).inv ≫
        (simplexInitialNatMap.{u} ▷ simplicialObjectCategory C) ≫
        (uncurry (𝟙 (simplicialObjectCategory C)) ≫ f) := by
        simp only [Category.assoc]
    _ = (α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory C)).inv ≫
        (simplexInitialNatMap.{u} ▷ simplicialObjectCategory C) ≫
        (K ◁ (ihom K).map f) ≫ uncurry (𝟙 (simplicialObjectCategory D)) := by
        rw [← MonoidalClosed.uncurry_natural_left, Category.comp_id,
          ← MonoidalClosed.uncurry_natural_right, Category.id_comp]
    _ = ((Δ[1] : SSet.{u}) ◁ K ◁ (ihom K).map f) ≫
        (α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory D)).inv ≫
        (simplexInitialNatMap.{u} ▷ simplicialObjectCategory D) ≫
        uncurry (𝟙 (simplicialObjectCategory D)) := by
        have h := congrArg (· ≫ uncurry (𝟙 (simplicialObjectCategory D))) hswap.symm
        simpa only [Category.assoc] using h

/-- Target evaluation `ev₁` on `simplicialObjectArrowSection C` is strictly the identity. -/
private theorem simplicialObjectArrowSection_target (C : SSet.{u}) :
    simplicialObjectArrowSection C ≫
        (ihom (simplexCategoryNerve.{u}).op).map (arrowEndpoint C 1) =
      𝟙 (simplicialObjectCategory C) := by
  apply MonoidalClosed.uncurry_injective
  unfold simplicialObjectArrowSection
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, curry_arrowEndpoint]
  have h1 : leftCylinderEndpoint 1 ((simplexCategoryNerve.{u}).op ⊗ simplicialObjectCategory C) ≫
      (α_ (Δ[1] : SSet.{u}) (simplexCategoryNerve.{u}).op (simplicialObjectCategory C)).inv =
      leftCylinderEndpoint 1 (simplexCategoryNerve.{u}).op ▷ simplicialObjectCategory C := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl
  rw [← Category.assoc, h1, ← comp_whiskerRight_assoc,
    leftCylinderEndpoint_one_simplexInitialNatMap, id_whiskerRight, Category.id_comp]

/-- Source evaluation `ev₀` of `simplicialObjectArrowSection C` at a vertex `x` is the constant
simplicial object at `U₀`. -/
private theorem simplicialObjectArrowSection_source_vertex {C : SSet.{u}}
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    simplicialObjectVertexEquiv ((ihom (Δ[1] : SSet.{u})).obj C)
        ((simplicialObjectArrowSection C).app (op ⦋0⦌) x) ≫ arrowEndpoint C 0 =
      SSet.const (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x).degree 0)) := by
  let K := (simplexCategoryNerve.{u}).op
  have hy : SSet.yonedaEquiv.symm ((simplicialObjectArrowSection C).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm x ≫ simplicialObjectArrowSection C := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
  rw [hy, Category.assoc, ← MonoidalClosed.uncurry_natural_right]
  have h0 : simplicialObjectArrowSection C ≫ (ihom K).map (arrowEndpoint C 0) =
      MonoidalClosed.curry
        ((SSet.const simplexZeroVertex.{u} ▷ simplicialObjectCategory C) ≫
          MonoidalClosed.uncurry (𝟙 (simplicialObjectCategory C))) := by
    apply MonoidalClosed.uncurry_injective
    unfold simplicialObjectArrowSection
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, curry_arrowEndpoint]
    have h1 : leftCylinderEndpoint 0 (K ⊗ simplicialObjectCategory C) ≫
        (α_ (Δ[1] : SSet.{u}) K (simplicialObjectCategory C)).inv =
        leftCylinderEndpoint 0 K ▷ simplicialObjectCategory C := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b⟩
      rfl
    rw [← Category.assoc, h1, ← comp_whiskerRight_assoc,
      leftCylinderEndpoint_zero_simplexInitialNatMap]
  rw [Category.assoc, h0, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hfac : CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      (K ◁ SSet.yonedaEquiv.symm x) ≫
      (SSet.const simplexZeroVertex.{u} ▷ simplicialObjectCategory C) =
      SSet.const simplexZeroVertex.{u} ≫
        CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
          (K ◁ SSet.yonedaEquiv.symm x) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    apply Prod.ext
    · rfl
    · congr 1
  have hstep : (CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      (K ◁ SSet.yonedaEquiv.symm x)) ≫
      (SSet.const simplexZeroVertex.{u} ▷ simplicialObjectCategory C) ≫
      MonoidalClosed.uncurry (𝟙 (simplicialObjectCategory C)) =
      SSet.const simplexZeroVertex.{u} ≫
      (CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      (K ◁ SSet.yonedaEquiv.symm x) ≫
      MonoidalClosed.uncurry (𝟙 (simplicialObjectCategory C))) := by
    have h := congrArg (· ≫ MonoidalClosed.uncurry (𝟙 (simplicialObjectCategory C))) hfac
    simpa only [Category.assoc] using h
  change (CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      (K ◁ SSet.yonedaEquiv.symm x)) ≫
      (SSet.const simplexZeroVertex.{u} ▷ simplicialObjectCategory C) ≫
      MonoidalClosed.uncurry (𝟙 (simplicialObjectCategory C)) = _
  rw [hstep, ← MonoidalClosed.uncurry_natural_left, Category.comp_id]
  change SSet.const simplexZeroVertex.{u} ≫ simplicialObjectVertexEquiv C x = _
  rw [SSet.const_comp, simplicialObjectIn_degree_zero_eq]
  rfl

/-- Target evaluation `ev₁` of `simplicialObjectArrowSection C` at a vertex `x` is the original
simplicial object `U`. -/
private theorem simplicialObjectArrowSection_target_vertex {C : SSet.{u}}
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    simplicialObjectVertexEquiv ((ihom (Δ[1] : SSet.{u})).obj C)
        ((simplicialObjectArrowSection C).app (op ⦋0⦌) x) ≫ arrowEndpoint C 1 =
      simplicialObjectVertexEquiv C x := by
  rw [← simplicialObjectVertexEquiv_postcomp]
  have h := ConcreteCategory.congr_hom
    (congr_app (simplicialObjectArrowSection_target C) (op ⦋0⦌)) x
  exact congrArg (simplicialObjectVertexEquiv C) h

/-- The nerve of `FaceCospan` (`WalkingCospan`) is weakly contractible because `WalkingCospan.one`
is terminal. -/
private theorem isWeaklyContractible_nerve_faceCospan :
    IsWeaklyContractible (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
  let t : SimplicialObjectRestriction.FaceCospan.{u} := AsSmall.up.obj WalkingCospan.one
  refine isWeaklyContractible_nerve_of_isTerminal (c := t) (IsTerminal.ofUniqueHom
    (fun x ↦ by
      rcases x with ⟨x⟩
      cases x with
      | none => exact AsSmall.up.map (𝟙 WalkingCospan.one)
      | some p =>
        cases p with
        | left => exact AsSmall.up.map WalkingCospan.Hom.inl
        | right => exact AsSmall.up.map WalkingCospan.Hom.inr)
    (fun x f ↦ by
      rcases x with ⟨x⟩
      rcases f with ⟨f⟩
      change WidePullbackShape.Hom x WalkingCospan.one at f
      cases f with
      | id _ => rfl
      | term p => cases p <;> rfl))

/-- Over `nerve FaceCospan`, the constant left cone at any vertex `x` of a quasicategory `C` is a
limit diagram. -/
private theorem isLimitDiagram_const_faceCospan {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsLimitDiagram
      (SSet.const x : simplicialJoin (Δ[0] : SSet.{u})
        (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶ C) := by
  let K : SSet.{u} := nerve SimplicialObjectRestriction.FaceCospan.{u}
  let q : simplicialLeftCone K ⟶ C := SSet.const x
  change IsLimitDiagram q
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
  have hop : oppositeLimitConeDiagram q =
      (SSet.const (opObjEquiv.symm x) : simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ C.op) := by
    unfold oppositeLimitConeDiagram q
    have h1 : opFunctor.map (SSet.const x : simplicialLeftCone K ⟶ C) =
        SSet.const (opObjEquiv.symm x) := by
      ext n s
      rfl
    rw [h1, SSet.comp_const]
    rfl
  rw [hop]
  let : C.op.Quasicategory := quasicategory_op
  have hKop : IsWeaklyContractible K.op :=
    (isWeaklyContractible_op_iff K).2 isWeaklyContractible_nerve_faceCospan.{u}
  exact isColimitDiagram_const_of_isWeaklyContractible hKop (opObjEquiv.symm x)

private theorem groupObjectsSection_uncurry_range (C : SSet.{u}) [C.Quasicategory] :
    Subcomplex.range
      (MonoidalClosed.uncurry ((groupObjects C).ι ≫ simplicialObjectArrowSection C)) ≤
      pointedObjects C := by
  let K := (simplexCategoryNerve.{u}).op
  rw [pointedObjects_eq_fullSubcategory C]
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨k, x⟩
  change stronglyFinal C (HomotopyCategory.mk
    ((MonoidalClosed.uncurry ((groupObjects C).ι ≫ simplicialObjectArrowSection C) ≫
      arrowEndpoint C 0).app (op ⦋0⦌) (k, x)))
  have hx : IsGroupObject (simplicialObjectVertexEquiv C x.val) :=
    (mem_groupObjects_obj_zero_iff x.val).1 x.property
  have hsrc : (MonoidalClosed.uncurry ((groupObjects C).ι ≫ simplicialObjectArrowSection C) ≫
      arrowEndpoint C 0).app (op ⦋0⦌) (k, x) =
      SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x.val).degree 0) := by
    let kx : (K ⊗ (groupObjects C : SSet.{u})) _⦋0⦌ := (k, x)
    have hcomp : (SSet.const kx : (Δ[0] : SSet.{u}) ⟶ K ⊗ (groupObjects C : SSet.{u})) ≫
        MonoidalClosed.uncurry ((groupObjects C).ι ≫ simplicialObjectArrowSection C) ≫
          arrowEndpoint C 0 =
        (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫
          simplicialObjectVertexEquiv ((ihom (Δ[1] : SSet.{u})).obj C)
            ((simplicialObjectArrowSection C).app (op ⦋0⦌) x.val) ≫ arrowEndpoint C 0 := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [simplicialObjectArrowSection_source_vertex] at hcomp
    have hval := congrArg SSet.yonedaEquiv hcomp
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.comp_const, SSet.yonedaEquiv_const] at hval
    exact hval
  rw [hsrc]
  exact (stronglyFinal_iff_isFinal _).2 hx.2

/-- On group objects, `simplicialObjectArrowSection C` factors through `groupObjects (pointedObjects C)`.
This is the section `s : Grp(C) ⟶ Grp(C_*)` in the proof of HTT Lemma 7.2.2.10. -/
def groupObjectsSection (C : SSet.{u}) [C.Quasicategory] :
    (groupObjects C : SSet.{u}) ⟶ (groupObjects (pointedObjects C) : SSet.{u}) := by
  let K := (simplexCategoryNerve.{u}).op
  let lifted : (groupObjects C : SSet.{u}) ⟶ simplicialObjectCategory (pointedObjects C) :=
    MonoidalClosed.curry (Subcomplex.lift _ (groupObjectsSection_uncurry_range C))
  have hlifted : lifted ≫ (ihom K).map (pointedObjects C).ι =
      (groupObjects C).ι ≫ simplicialObjectArrowSection C := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
  refine Subcomplex.lift lifted (range_le_fullSubcategory_of_vertices _ lifted fun x ↦ ?_)
  have hx : IsGroupObject (simplicialObjectVertexEquiv C x.val) :=
    (mem_groupObjects_obj_zero_iff x.val).1 x.property
  let U' : SimplicialObjectIn (pointedObjects C) :=
    simplicialObjectVertexEquiv (pointedObjects C) (lifted.app (op ⦋0⦌) x)
  have hU'_ι : U' ≫ (pointedObjects C).ι =
      simplicialObjectVertexEquiv ((ihom (Δ[1] : SSet.{u})).obj C)
        ((simplicialObjectArrowSection C).app (op ⦋0⦌) x.val) := by
    rw [← simplicialObjectVertexEquiv_postcomp]
    have h := ConcreteCategory.congr_hom (congr_app hlifted (op ⦋0⦌)) x
    exact congrArg (simplicialObjectVertexEquiv _) h
  have hU'_0 : U' ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 =
      SSet.const (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x.val).degree 0)) := by
    rw [← Category.assoc, hU'_ι, simplicialObjectArrowSection_source_vertex]
  have hU'_1 : U' ≫ pointedObjectsTarget C = simplicialObjectVertexEquiv C x.val := by
    rw [pointedObjectsTarget, ← Category.assoc, hU'_ι, simplicialObjectArrowSection_target_vertex]
  change IsGroupObject U'
  refine ⟨fun n S T s hST h ↦ ?_, ?_⟩
  · have hff : SimplicialMap.IsFullyFaithful (pointedObjects C).ι := by
      rw [pointedObjects_eq_fullSubcategory C]
      exact isFullyFaithful_fullSubcategory_ι _
    apply isLimitDiagram_of_fullyFaithful hff
    apply Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval
    · have h0 : (SimplicialObjectRestriction.faceSquareDiagram U' S T s h ≫
          (pointedObjects C).ι) ≫ arrowEndpoint C 0 =
          SSet.const (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x.val).degree 0)) := by
        rw [Category.assoc, ← SimplicialObjectRestriction.faceSquareDiagram_comp, hU'_0]
        have h1 : SimplicialObjectRestriction.faceSquareDiagram
            (SSet.const (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x.val).degree 0)) :
              SimplicialObjectIn C) S T s h =
            SimplicialObjectRestriction.faceSquareDiagram (𝟙 K) S T s h ≫
              SSet.const (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x.val).degree 0)) := by
          rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
        rw [h1, SSet.comp_const]
      exact h0.symm ▸ isLimitDiagram_const_faceCospan _
    · have h1 : (SimplicialObjectRestriction.faceSquareDiagram U' S T s h ≫
          (pointedObjects C).ι) ≫ arrowEndpoint C 1 =
          SimplicialObjectRestriction.faceSquareDiagram
            (simplicialObjectVertexEquiv C x.val) S T s h := by
        rw [Category.assoc, ← pointedObjectsTarget,
          ← SimplicialObjectRestriction.faceSquareDiagram_comp, hU'_1]
      exact h1.symm ▸ hx.1 n S T s hST h
  · rw [isFinal_pointedObjects_iff, ← simplicialObjectIn_degree_comp, hU'_1]
    exact hx.2

/-- Underlying arrow-section identity for `groupObjectsSection C`. -/
@[reassoc]
private theorem groupObjectsSection_ι_comp_map_ι (C : SSet.{u}) [C.Quasicategory] :
    groupObjectsSection C ≫ (groupObjects (pointedObjects C)).ι ≫
        (ihom (simplexCategoryNerve.{u}).op).map (pointedObjects C).ι =
      (groupObjects C).ι ≫ simplicialObjectArrowSection C := by
  have h1 : groupObjectsSection C ≫ (groupObjects (pointedObjects C)).ι =
      MonoidalClosed.curry (Subcomplex.lift
        (MonoidalClosed.uncurry ((groupObjects C).ι ≫ simplicialObjectArrowSection C))
        (groupObjectsSection_uncurry_range C)) := by
    unfold groupObjectsSection
    exact Subcomplex.lift_ι _ _
  rw [← Category.assoc, h1]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]

/-- `groupObjectsSection C` is a strict right inverse to `groupObjectsForget C hC`. -/
@[reassoc (attr := simp)]
theorem groupObjectsSection_comp_forget (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    groupObjectsSection C ≫ groupObjectsForget C hC = 𝟙 (groupObjects C : SSet.{u}) := by
  apply (cancel_mono (groupObjects C).ι).1
  rw [Category.assoc, groupObjectsForget_ι, pointedObjectsTarget, Functor.map_comp,
    ← Category.assoc, ← Category.assoc, Category.assoc (groupObjectsSection C),
    groupObjectsSection_ι_comp_map_ι, Category.assoc, simplicialObjectArrowSection_target,
    Category.comp_id, Category.id_comp]

/-! #### Coordinate-swap involution on `(C_*)_*` and HTT Lemma 7.2.2.10 -/

/-- Naturality of `arrowEndpoint` for any morphism `f : C ⟶ D`. -/
private theorem ihom_map_arrowEndpoint {C D : SSet.{u}} (f : C ⟶ D) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowEndpoint D i = arrowEndpoint C i ≫ f := by
  have h1 := curry_arrowEndpoint i (MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map f))
  rw [MonoidalClosed.curry_uncurry, ← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f),
    MonoidalClosed.uncurry_natural_right, ← Category.assoc] at h1
  rw [Category.id_comp] at h1
  have h2 := curry_arrowEndpoint i (MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj C)))
  rw [MonoidalClosed.curry_uncurry, Category.id_comp] at h2
  rw [h1, ← h2]

/-- Functorial action of a final-object-preserving functor `f : C ⟶ D` on `pointedObjects`. -/
private def pointedObjectsMap {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ x : C _⦋0⦌, IsFinal C x → IsFinal D (f.app (op ⦋0⦌) x)) :
    (pointedObjects C : SSet.{u}) ⟶ (pointedObjects D : SSet.{u}) :=
  Subcomplex.lift ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map f) (by
    rw [pointedObjects_eq_fullSubcategory D]
    apply range_le_fullSubcategory_of_vertices
    intro x
    change stronglyFinal D (HomotopyCategory.mk
      ((((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map f) ≫ arrowEndpoint D 0).app
        (op ⦋0⦌) x))
    have h1 : (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map f) ≫ arrowEndpoint D 0).app
        (op ⦋0⦌) x = f.app (op ⦋0⦌) (((pointedObjects C).ι ≫ arrowEndpoint C 0).app (op ⦋0⦌) x) := by
      rw [Category.assoc, ihom_map_arrowEndpoint, ← Category.assoc]
      rfl
    rw [h1]
    exact (stronglyFinal_iff_isFinal _).2 (hf _ (isFinal_pointedObjects_source x)))

@[reassoc (attr := simp)]
private theorem pointedObjectsMap_ι {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ x : C _⦋0⦌, IsFinal C x → IsFinal D (f.app (op ⦋0⦌) x)) :
    pointedObjectsMap f hf ≫ (pointedObjects D).ι =
      (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map f :=
  Subcomplex.lift_ι _ _

/-- Coordinate swap on `Fun(Δ¹, Fun(Δ¹, C))` exchanging the two `Δ¹` factors. -/
private def swapArrowArrow (C : SSet.{u}) :
    (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj C) ⟶
      (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj C) :=
  let I : SSet.{u} := Δ[1]
  let X := (ihom I).obj ((ihom I).obj C)
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ I I X).inv ≫ ((β_ I I).hom ▷ X) ≫ (α_ I I X).hom ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X))))

private theorem swapArrowArrow_invol (C : SSet.{u}) :
    swapArrowArrow C ≫ swapArrowArrow C = 𝟙 _ := by
  let I : SSet.{u} := Δ[1]
  let X := (ihom I).obj ((ihom I).obj C)
  let σ : I ⊗ (I ⊗ X) ⟶ I ⊗ (I ⊗ X) :=
    (α_ I I X).inv ≫ ((β_ I I).hom ▷ X) ≫ (α_ I I X).hom
  have hσ_nat : (I ◁ (I ◁ swapArrowArrow C)) ≫ σ = σ ≫ (I ◁ (I ◁ swapArrowArrow C)) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, b, x⟩; rfl
  have hσ_invol : σ ≫ σ = 𝟙 (I ⊗ (I ⊗ X)) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, b, x⟩; rfl
  have hdef : MonoidalClosed.uncurry (MonoidalClosed.uncurry (swapArrowArrow C)) =
      σ ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
    unfold swapArrowArrow
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rfl
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, hdef,
    ← Category.assoc, hσ_nat, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id, hdef, ← Category.assoc, hσ_invol, Category.id_comp]

private theorem swapArrowArrow_endpoint (C : SSet.{u}) (i : Fin 2) :
    swapArrowArrow C ≫ arrowEndpoint ((ihom (Δ[1] : SSet.{u})).obj C) i =
      (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint C i) := by
  let I : SSet.{u} := Δ[1]
  let X := (ihom I).obj ((ihom I).obj C)
  let σ : I ⊗ (I ⊗ X) ⟶ I ⊗ (I ⊗ X) :=
    (α_ I I X).inv ≫ ((β_ I I).hom ▷ X) ≫ (α_ I I X).hom
  have h1 : (I ◁ leftCylinderEndpoint i X) ≫ σ = leftCylinderEndpoint i (I ⊗ X) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, x⟩; rfl
  apply MonoidalClosed.uncurry_injective
  have hL : MonoidalClosed.uncurry
      (swapArrowArrow C ≫ arrowEndpoint ((ihom I).obj C) i) =
      (I ◁ leftCylinderEndpoint i X) ≫ σ ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
    rw [← MonoidalClosed.curry_uncurry (swapArrowArrow C), curry_arrowEndpoint,
      MonoidalClosed.uncurry_natural_left]
    congr 1
    unfold swapArrowArrow
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rfl
  have hR : MonoidalClosed.uncurry ((ihom I).map (arrowEndpoint C i)) =
      leftCylinderEndpoint i (I ⊗ X) ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
    rw [← Category.id_comp ((ihom I).map (arrowEndpoint C i)),
      MonoidalClosed.uncurry_natural_right,
      ← MonoidalClosed.curry_uncurry (MonoidalClosed.uncurry (𝟙 X)), curry_arrowEndpoint,
      MonoidalClosed.uncurry_curry]
  rw [hL, hR, ← Category.assoc, h1]

private theorem swapArrowArrow_map_endpoint (C : SSet.{u}) (i : Fin 2) :
    swapArrowArrow C ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint C i) =
      arrowEndpoint ((ihom (Δ[1] : SSet.{u})).obj C) i := by
  rw [← swapArrowArrow_endpoint C i, ← Category.assoc, swapArrowArrow_invol, Category.id_comp]

/-- The coordinate-swap involution `σ : (C_*)_* ≅ (C_*)_*` conjugating
`pointedObjectsMap (pointedObjectsTarget C)` to `pointedObjectsTarget (pointedObjects C)`. -/
private def pointedPointedSwap (C : SSet.{u}) [C.Quasicategory] :
    (pointedObjects (pointedObjects C) : SSet.{u}) ⟶
      (pointedObjects (pointedObjects C) : SSet.{u}) := by
  let I : SSet.{u} := Δ[1]
  let i₁ := (pointedObjects C).ι
  let i₂ := (pointedObjects (pointedObjects C)).ι
  let j : (pointedObjects (pointedObjects C) : SSet.{u}) ⟶
      (ihom I).obj ((ihom I).obj C) := i₂ ≫ (ihom I).map i₁
  have h1 : Subcomplex.range (MonoidalClosed.uncurry (j ≫ swapArrowArrow C)) ≤
      pointedObjects C := by
    apply range_le_pointedObjects_of_vertices
    rintro ⟨t, x⟩
    have hcomp : MonoidalClosed.uncurry (j ≫ swapArrowArrow C) ≫ arrowEndpoint C 0 =
        MonoidalClosed.uncurry (j ≫ swapArrowArrow C ≫ (ihom I).map (arrowEndpoint C 0)) := by
      rw [← Category.assoc, MonoidalClosed.uncurry_natural_right]
    rw [hcomp, swapArrowArrow_map_endpoint C 0]
    have h0 : j ≫ arrowEndpoint ((ihom I).obj C) 0 =
        i₂ ≫ arrowEndpoint (pointedObjects C) 0 ≫ i₁ := by
      dsimp only [j]
      rw [Category.assoc, ihom_map_arrowEndpoint]
    rw [h0]
    have hx_src_final : IsFinal (pointedObjects C)
        ((i₂ ≫ arrowEndpoint (pointedObjects C) 0).app (op ⦋0⦌) x) :=
      isFinal_pointedObjects_source x
    have hfin_src : IsFinal C
        (((i₂ ≫ arrowEndpoint (pointedObjects C) 0) ≫ i₁ ≫ arrowEndpoint C 0).app (op ⦋0⦌) x) :=
      isFinal_pointedObjects_source ((i₂ ≫ arrowEndpoint (pointedObjects C) 0).app (op ⦋0⦌) x)
    have hfin_tgt : IsFinal C
        (((i₂ ≫ arrowEndpoint (pointedObjects C) 0) ≫ i₁ ≫ arrowEndpoint C 1).app (op ⦋0⦌) x) := by
      rw [← pointedObjectsTarget]
      exact (isFinal_pointedObjects_iff _).1 hx_src_final
    have ht : t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
      match h : stdSimplex.obj₀Equiv t with
      | ⟨0, _⟩ =>
        exact Or.inl (stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ 0).symm))
      | ⟨1, _⟩ =>
        exact Or.inr (stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ 1).symm))
    rcases ht with rfl | rfl
    · have hev : (MonoidalClosed.uncurry (i₂ ≫ arrowEndpoint (pointedObjects C) 0 ≫ i₁)).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, x) =
          ((i₂ ≫ arrowEndpoint (pointedObjects C) 0) ≫ i₁ ≫ arrowEndpoint C 0).app (op ⦋0⦌) x := by
        have h := congrArg (fun g ↦ g.app (op ⦋0⦌) x)
          (curry_arrowEndpoint 0 (MonoidalClosed.uncurry
            (i₂ ≫ arrowEndpoint (pointedObjects C) 0 ≫ i₁)))
        rw [MonoidalClosed.curry_uncurry] at h
        exact h.symm
      rw [hev]
      exact hfin_src
    · have hev : (MonoidalClosed.uncurry (i₂ ≫ arrowEndpoint (pointedObjects C) 0 ≫ i₁)).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, x) =
          ((i₂ ≫ arrowEndpoint (pointedObjects C) 0) ≫ i₁ ≫ arrowEndpoint C 1).app (op ⦋0⦌) x := by
        have h := congrArg (fun g ↦ g.app (op ⦋0⦌) x)
          (curry_arrowEndpoint 1 (MonoidalClosed.uncurry
            (i₂ ≫ arrowEndpoint (pointedObjects C) 0 ≫ i₁)))
        rw [MonoidalClosed.curry_uncurry] at h
        exact h.symm
      rw [hev]
      exact hfin_tgt
  let lifted : (pointedObjects (pointedObjects C) : SSet.{u}) ⟶
      (ihom I).obj (pointedObjects C) :=
    MonoidalClosed.curry (Subcomplex.lift _ h1)
  have hlifted : lifted ≫ (ihom I).map i₁ = j ≫ swapArrowArrow C := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
  refine Subcomplex.lift lifted ?_
  apply range_le_pointedObjects_of_vertices
  intro x
  rw [isFinal_pointedObjects_iff]
  have hval : (pointedObjectsTarget C).app (op ⦋0⦌)
      ((lifted ≫ arrowEndpoint (pointedObjects C) 0).app (op ⦋0⦌) x) =
      ((i₂ ≫ arrowEndpoint (pointedObjects C) 1) ≫ i₁ ≫ arrowEndpoint C 0).app (op ⦋0⦌) x := by
    have hcomp : lifted ≫ arrowEndpoint (pointedObjects C) 0 ≫ pointedObjectsTarget C =
        i₂ ≫ arrowEndpoint (pointedObjects C) 1 ≫ i₁ ≫ arrowEndpoint C 0 := by
      calc
        lifted ≫ arrowEndpoint (pointedObjects C) 0 ≫ pointedObjectsTarget C
          = (lifted ≫ (ihom I).map i₁) ≫ arrowEndpoint ((ihom I).obj C) 0 ≫ arrowEndpoint C 1 := by
            rw [pointedObjectsTarget, ← Category.assoc (arrowEndpoint (pointedObjects C) 0),
              ← ihom_map_arrowEndpoint i₁ 0]
            simp only [Category.assoc]
            rfl
        _ = j ≫ (swapArrowArrow C ≫ arrowEndpoint ((ihom I).obj C) 0) ≫ arrowEndpoint C 1 := by
            rw [hlifted]
            simp only [Category.assoc]
        _ = j ≫ (ihom I).map (arrowEndpoint C 0) ≫ arrowEndpoint C 1 := by
            rw [swapArrowArrow_endpoint C 0]
        _ = j ≫ arrowEndpoint ((ihom I).obj C) 1 ≫ arrowEndpoint C 0 := by
            rw [ihom_map_arrowEndpoint (arrowEndpoint C 0) 1]
        _ = i₂ ≫ arrowEndpoint (pointedObjects C) 1 ≫ i₁ ≫ arrowEndpoint C 0 := by
            dsimp only [j]
            rw [Category.assoc]
            congr 1
    have hx' := ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) x
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using hx'
  rw [hval]
  exact isFinal_pointedObjects_source ((i₂ ≫ arrowEndpoint (pointedObjects C) 1).app (op ⦋0⦌) x)

private theorem pointedPointedSwap_comp_j (C : SSet.{u}) [C.Quasicategory] :
    pointedPointedSwap C ≫ (pointedObjects (pointedObjects C)).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι =
      (pointedObjects (pointedObjects C)).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι ≫ swapArrowArrow C := by
  unfold pointedPointedSwap
  simp only [Subcomplex.lift_ι_assoc]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι,
    Category.assoc]

private theorem pointedPointedSwap_invol (C : SSet.{u}) [C.Quasicategory] :
    pointedPointedSwap C ≫ pointedPointedSwap C = 𝟙 _ := by
  have : Mono ((ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι) :=
    Functor.map_mono _ _
  apply (cancel_mono ((pointedObjects (pointedObjects C)).ι ≫
    (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι)).1
  rw [Category.assoc, pointedPointedSwap_comp_j, ← Category.assoc, ← Category.assoc,
    Category.assoc (pointedPointedSwap C), pointedPointedSwap_comp_j,
    Category.assoc, Category.assoc, swapArrowArrow_invol, Category.comp_id, Category.id_comp]

private theorem pointedPointedSwap_comp_target (C : SSet.{u}) [C.Quasicategory] :
    pointedPointedSwap C ≫ pointedObjectsTarget (pointedObjects C) =
      pointedObjectsMap (pointedObjectsTarget C) (fun _ h ↦ (isFinal_pointedObjects_iff _).1 h) := by
  apply (cancel_mono (pointedObjects C).ι).1
  rw [pointedObjectsMap_ι, Category.assoc, pointedObjectsTarget, Category.assoc,
    ← ihom_map_arrowEndpoint (pointedObjects C).ι 1, ← Category.assoc, ← Category.assoc,
    Category.assoc (pointedPointedSwap C), pointedPointedSwap_comp_j,
    Category.assoc, Category.assoc, swapArrowArrow_endpoint C 1,
    ← Functor.map_comp, ← pointedObjectsTarget]

/-- **HTT Lemma 7.2.2.10.** For any ∞-category `C` admitting finite limits, the forgetful functor
`pointedObjectsTarget C : C_* ⟶ C` induces a categorical equivalence
`groupObjectsForget C hC : Grp(C_*) ⟶ Grp(C)`. -/
theorem isCategoricalEquivalence_groupObjectsForget (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsForget C hC) := by
  let Y : SSet.{u} := pointedObjects C
  have hY_fin : AdmitsFiniteColimits Y.op := admitsFiniteColimits_op_pointedObjects hC
  obtain ⟨zY, hzY⟩ := exists_isZeroObject_pointedObjects (exists_isFinal_of_admitsFiniteColimits_op hC)
  have hTargetY : SimplicialMap.IsCategoricalEquivalence (pointedObjectsTarget Y) :=
    isCategoricalEquivalence_pointedObjectsTarget_of_isZeroObject hzY
  have hSwapIso : IsIso (pointedPointedSwap C) :=
    ⟨pointedPointedSwap C, pointedPointedSwap_invol C, pointedPointedSwap_invol C⟩
  let fStar : (pointedObjects Y : SSet.{u}) ⟶ Y :=
    pointedObjectsMap (pointedObjectsTarget C) (fun _ h ↦ (isFinal_pointedObjects_iff _).1 h)
  have hfStar_eq : fStar = pointedPointedSwap C ≫ pointedObjectsTarget Y :=
    (pointedPointedSwap_comp_target C).symm
  have hfStar : SimplicialMap.IsCategoricalEquivalence fStar := by
    rw [hfStar_eq]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso (pointedPointedSwap C)).comp hTargetY
  have hfStar_grp : ∀ U : SimplicialObjectIn (pointedObjects Y),
      IsGroupObject U → IsGroupObject (U ≫ fStar) :=
    fun U hU ↦ (isGroupObject_comp_iff_of_isCategoricalEquivalence hfStar U).2 hU
  let F := groupObjectsForget C hC
  let s := groupObjectsSection C
  let F' : (groupObjects (pointedObjects Y) : SSet.{u}) ⟶ (groupObjects Y : SSet.{u}) :=
    groupObjectsMap fStar hfStar_grp
  let s' := groupObjectsSection Y
  have hFY : SimplicialMap.IsCategoricalEquivalence (groupObjectsForget Y hY_fin) :=
    isCategoricalEquivalence_groupObjectsMap hTargetY _
  have hs' : SimplicialMap.IsCategoricalEquivalence s' :=
    hFY.of_postcomp (by rw [groupObjectsSection_comp_forget Y hY_fin]; exact .id _)
  have hF' : SimplicialMap.IsCategoricalEquivalence F' :=
    isCategoricalEquivalence_groupObjectsMap hfStar hfStar_grp
  have hSq : F ≫ s = s' ≫ F' := by
    have : Mono ((ihom (simplexCategoryNerve.{u}).op).map (pointedObjects C).ι) :=
      Functor.map_mono _ _
    apply (cancel_mono ((groupObjects Y).ι ≫
      (ihom (simplexCategoryNerve.{u}).op).map (pointedObjects C).ι)).1
    calc
      (F ≫ s) ≫ (groupObjects Y).ι ≫
          (ihom (simplexCategoryNerve.{u}).op).map (pointedObjects C).ι
        = F ≫ (groupObjects C).ι ≫ simplicialObjectArrowSection C := by
          rw [Category.assoc, groupObjectsSection_ι_comp_map_ι]
      _ = (groupObjects Y).ι ≫
          (ihom (simplexCategoryNerve.{u}).op).map (pointedObjectsTarget C) ≫
          simplicialObjectArrowSection C := by
          rw [← Category.assoc, groupObjectsForget_ι, Category.assoc]
      _ = (groupObjects Y).ι ≫ simplicialObjectArrowSection Y ≫
          (ihom (simplexCategoryNerve.{u}).op).map
            ((ihom (Δ[1] : SSet.{u})).map (pointedObjectsTarget C)) := by
          rw [← simplicialObjectArrowSection_natural (pointedObjectsTarget C)]
      _ = s' ≫ (groupObjects (pointedObjects Y)).ι ≫
          (ihom (simplexCategoryNerve.{u}).op).map (pointedObjects Y).ι ≫
          (ihom (simplexCategoryNerve.{u}).op).map
            ((ihom (Δ[1] : SSet.{u})).map (pointedObjectsTarget C)) := by
          dsimp only [s']
          rw [← Category.assoc, ← Category.assoc, ← groupObjectsSection_ι_comp_map_ι Y,
            Category.assoc, Category.assoc, Category.assoc]
      _ = s' ≫ (groupObjects (pointedObjects Y)).ι ≫
          (ihom (simplexCategoryNerve.{u}).op).map (fStar ≫ (pointedObjects C).ι) := by
          rw [← Functor.map_comp, ← pointedObjectsMap_ι]
      _ = (s' ≫ F') ≫ (groupObjects Y).ι ≫
          (ihom (simplexCategoryNerve.{u}).op).map (pointedObjects C).ι := by
          rw [Functor.map_comp, Category.assoc, ← Category.assoc F', groupObjectsMap_ι]
          simp only [Category.assoc]
  have hFs : SimplicialMap.IsCategoricalEquivalence (F ≫ s) := by
    rw [hSq]
    exact hs'.comp hF'
  exact (isCategoricalEquivalence_of_section_and_comp F s
    (groupObjectsSection_comp_forget C hC) hFs).2

/-- The canonical section `groupObjectsSection C : Grp(C) ⟶ Grp(C_*)` is also a categorical
equivalence whenever `C` admits finite limits. -/
theorem isCategoricalEquivalence_groupObjectsSection (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsSection C) :=
  (isCategoricalEquivalence_groupObjectsForget C hC).of_postcomp
    (by rw [groupObjectsSection_comp_forget C hC]; exact .id _)

end

end HigherToposTheory
