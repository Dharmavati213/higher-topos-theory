module

public import HigherToposTheory.Chapter5.RightExact
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.CategoricalInverses
public import LeanFormalizations.Quasicategories.Isofibrations
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Invariance of κ-right exactness

HTT Proposition 5.3.2.4 (April 9, 2017, printed pp. 389–390,
[PDF pp. 407–408](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=407)).
Assertion (1) is `IsKappaRightExact.comp` in `HigherToposTheory.Chapter5.RightExact`.

The printed proof derives (2) and (3) from one statement: precomposing with a
categorical equivalence `F : A ⟶ B` neither creates nor destroys `κ`-right exactness of
`G : B ⟶ C` (`isKappaRightExact_comp_iff_of_categoricalEquivalence`). For a right fibration
`C' ⟶ C`, the comparison `A ×_C C' ⟶ B ×_C C'` is a categorical equivalence, and
`κ`-filteredness is invariant under categorical equivalences of quasicategories.
The printed argument gets the comparison from Proposition 3.3.1.3. Here a right fibration
over a quasicategory is an isofibration (`quasicategoryIsofibrations_of_isRightFibration`),
and the comparison of pullbacks along isofibrations
(`HigherToposTheory.Chapter2.PullbackCategoricalEquivalence`) applies.

Assertion (2) follows by taking `G` to be the identity. Assertion (3) applies the
general statement twice to a homotopy `A × J ⟶ B` between the two functors, where `J`
is the nerve of the free-living isomorphism, a contractible Kan complex. Both end
inclusions `A ⟶ A × J` are categorical equivalences.

## Which equivalences

Categorical equivalences here are the shared restriction test `SSet.categoricalEquivalences`.
Every such map is a categorical equivalence in the sense of HTT Definition 1.1.5.14
(`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`); the converse is open
(see the ledger row for 2.2.5.8). So (2) is proved here for the shared test only. HTT calls
two functors homotopic when they are equivalent as objects of `Fun(A, B)` (paragraph before
Proposition 2.2.5.7). This is equality of `SSet.functionSpaceIsoClass`, and (3) is proved
in that form without any comparison of equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

open LeanFormalizations.Quasicategories

/-- A right fibration over an ∞-category is an isofibration of quasicategories: it is an
inner fibration and lifts against the source inclusion of the free-living isomorphism.
Pulled back to the free-living isomorphism, which is a Kan complex, it is a Kan
fibration, and the source inclusion is anodyne. -/
theorem quasicategoryIsofibrations_of_isRightFibration {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : IsRightFibration p) : SSet.quasicategoryIsofibrations p := by
  rw [isRightFibration_iff_rightFibrations] at hp
  rw [SSet.quasicategoryIsofibrations_iff]
  refine ⟨(SSet.innerFibration_iff p).2 (rightFibrations_le_innerFibrations _ hp),
    ⟨fun {a b} sq ↦ ?_⟩⟩
  let : (SSet.coherentIso.{u}).KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hq : rightFibrations (pullback.snd p b) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback p b) hp
  have : HomotopicalAlgebra.Fibration (pullback.snd p b) :=
    fibration_of_rightFibrations_of_kanComplex _ hq
  have han : SSet.anodyneExtensions SSet.coherentIso.sourceInclusion.{u} :=
    leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_coherentSource
  have sq' : CommSq (pullback.lift a SSet.coherentIso.sourceInclusion sq.w)
      SSet.coherentIso.sourceInclusion (pullback.snd p b) (𝟙 _) := ⟨by simp⟩
  have := han _ (HomotopicalAlgebra.mem_fibrations (pullback.snd p b))
  refine ⟨⟨{ l := sq'.lift ≫ pullback.fst p b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [sq'.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp]

/-- The general step in the proof of HTT Proposition 5.3.2.4. Let `F : A ⟶ B` be a map of
∞-categories in the shared categorical-equivalence test and `G : B ⟶ C` any map. Then
`F ≫ G` is `κ`-right exact if and only if `G` is. -/
theorem isKappaRightExact_comp_iff_of_categoricalEquivalence {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}} {F : A ⟶ B}
    (hF : SSet.categoricalEquivalences F) (G : B ⟶ C) :
    IsKappaRightExact (F ≫ G) κ ↔ IsKappaRightExact G κ := by
  -- Both sides say that `C` is an ∞-category and `κ` is regular.
  suffices key : ∀ (_ : C.Quasicategory) ⦃E : SSet.{u}⦄ (p : E ⟶ C), IsRightFibration p →
      (IsKappaFiltered (pullback (F ≫ G) p) κ ↔ IsKappaFiltered (pullback G p) κ) by
    constructor
    · rintro ⟨-, hC, hκ, h⟩
      exact ⟨inferInstance, hC, hκ, fun E p hp hE ↦ (key hC p hp).1 (h p hp hE)⟩
    · rintro ⟨-, hC, hκ, h⟩
      exact ⟨inferInstance, hC, hκ, fun E p hp hE ↦ (key hC p hp).2 (h p hp hE)⟩
  intro _ E p hp
  have hiso := quasicategoryIsofibrations_of_isRightFibration hp
  have sq := IsPullback.of_hasPullback (F ≫ G) p
  have sq' := IsPullback.of_hasPullback G p
  have : (pullback (F ≫ G) p).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback sq.flip hiso).1
  have : (pullback G p).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback sq'.flip hiso).1
  -- The comparison `A ×_C E ⟶ B ×_C E` covers `F` and the identities of `C` and `E`.
  let m : pullback (F ≫ G) p ⟶ pullback G p :=
    pullback.map _ _ _ _ F (𝟙 E) (𝟙 C) (by simp) (by simp)
  have hm : SSet.categoricalEquivalences m :=
    categoricalEquivalences_of_pullbackMap sq sq' hiso hiso (by simp) (by simp) hF
      (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
      (pullback.lift_fst _ _ _) (by simp [m])
  exact isKappaFiltered_iff_of_categoricalEquivalence hm

/-- HTT Proposition 5.3.2.4(2) for the shared categorical-equivalence test: a map of
∞-categories in `SSet.categoricalEquivalences` is `κ`-right exact. The printed statement
for equivalences in the sense of Definition 1.1.5.14 also needs the converse of
Proposition 2.2.5.8. -/
theorem isKappaRightExact_of_categoricalEquivalence {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) {F : A ⟶ B}
    (hF : SSet.categoricalEquivalences F) : IsKappaRightExact F κ := by
  rw [← Category.comp_id F]
  exact (isKappaRightExact_comp_iff_of_categoricalEquivalence hF (𝟙 B)).2
    (isKappaRightExact_of_isIso hκ (𝟙 B))

/-- A product of ∞-categories is an ∞-category. -/
private theorem quasicategory_tensor (S T : SSet.{u}) [S.Quasicategory] [T.Quasicategory] :
    (S ⊗ T).Quasicategory :=
  SSet.quasicategory_of_innerFibration (snd S T)

/-- The inclusion of `A` at the source end of the coherent cylinder `A × J` is a
categorical equivalence. -/
private theorem categoricalEquivalences_cylinderSource (A : SSet.{u}) :
    SSet.categoricalEquivalences (lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) := by
  let j : A ⟶ A ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have : IsIso j := ⟨fst _ _, by simp [j], by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h : j ≫ (A ◁ SSet.coherentIso.sourceInclusion) =
      lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j]
    · simp [j, SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  rw [← h]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
    (SSet.coherentIso.categoricalEquivalence_sourceInclusion.whiskerLeft A)

/-- The inclusion of `A` at the target end of the coherent cylinder `A × J` is a
categorical equivalence, by two-out-of-three through the projection to `A`. -/
private theorem categoricalEquivalences_cylinderTarget (A : SSet.{u}) :
    SSet.categoricalEquivalences (lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) := by
  have hfst : SSet.categoricalEquivalences (fst A SSet.coherentIso.{u}) :=
    MorphismProperty.of_precomp _ _ _ (categoricalEquivalences_cylinderSource A)
      (by rw [lift_fst]; exact MorphismProperty.id_mem _ _)
  exact MorphismProperty.of_postcomp _ _ _ hfst
    (by rw [lift_fst]; exact MorphismProperty.id_mem _ _)

/-- HTT Proposition 5.3.2.4(3). Let `F : A ⟶ B` be `κ`-right exact and let `F'` be
homotopic to `F`, that is, equivalent to it as an object of the ∞-category `Fun(A, B)`.
Then `F'` is `κ`-right exact. -/
theorem IsKappaRightExact.of_functionSpaceIsoClass_eq {A B : SSet.{u}} {κ : Cardinal.{v}}
    {F F' : A ⟶ B} (hF : IsKappaRightExact F κ)
    (h : SSet.functionSpaceIsoClass F = SSet.functionSpaceIsoClass F') :
    IsKappaRightExact F' κ := by
  have : A.Quasicategory := hF.1
  have : B.Quasicategory := hF.2.1
  have : (A ⊗ SSet.coherentIso.{u}).Quasicategory := quasicategory_tensor _ _
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  rw [← h₀] at hF
  rw [← h₁]
  exact (isKappaRightExact_comp_iff_of_categoricalEquivalence
    (categoricalEquivalences_cylinderTarget A) H).2
    ((isKappaRightExact_comp_iff_of_categoricalEquivalence
      (categoricalEquivalences_cylinderSource A) H).1 hF)

/-- HTT Proposition 5.3.2.4(3) as an equivalence: homotopic functors are `κ`-right exact
together. -/
theorem isKappaRightExact_iff_of_functionSpaceIsoClass_eq {A B : SSet.{u}} {κ : Cardinal.{v}}
    {F F' : A ⟶ B} (h : SSet.functionSpaceIsoClass F = SSet.functionSpaceIsoClass F') :
    IsKappaRightExact F κ ↔ IsKappaRightExact F' κ :=
  ⟨fun hF ↦ hF.of_functionSpaceIsoClass_eq h, fun hF' ↦ hF'.of_functionSpaceIsoClass_eq h.symm⟩

end HigherToposTheory
