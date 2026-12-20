module

public import HigherToposTheory.Chapter3.MarkedModelTransport

import all HigherToposTheory.Chapter3.MarkedRelativeNerveMapping
public import HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve
import all HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve
import all HigherToposTheory.Chapter3.MarkedRelativeNerveModelCriterion
public import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality

/-!
# The marked relative nerve Quillen equivalence

HTT Proposition 3.2.5.18(2) uses the coCartesian model over the indexing
nerve and the projective model on marked diagrams. Evaluation of the
original left adjoint has a right adjoint given by the relative nerve of
the cofree diagram. This right adjoint supplies coCartesian fibrant
mapping tests for the absolute tests at each index. The strict-fiber
comparison of the original marked mate gives the derived equivalence.

[April 9, 2017 source, PDF p. 221](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=221)
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {C : Type u} [SmallCategory C]

local notation "L" => markedLeftAdjointFunctor (C := C)

private theorem markedMapOver_precomp_postcomp {S : SSet.{u}}
    {X X' Y Y' : MarkedSSetOver S} (f : X ⟶ X') (g : Y ⟶ Y') :
    markedMapOverPrecomp f Y ≫ markedMapOverPostcomp X g =
      markedMapOverPostcomp X' g ≫ markedMapOverPrecomp f Y' := by
  apply (markedMapOverEquiv X Y' _).injective
  apply Subtype.ext
  have hpre := markedMapOverEquiv_comp_precomp f Y (𝟙 (markedMapOver X' Y))
  have hpost := markedMapOverEquiv_comp_postcomp X' g (𝟙 (markedMapOver X' Y))
  rw [Category.id_comp] at hpre hpost
  rw [markedMapOverEquiv_comp_postcomp, hpre, markedMapOverEquiv_comp_precomp, hpost,
    Category.assoc]

private def postcomposeFlatMapOverIso {S : SSet.{u}}
    (X : MarkedSSetOver S) {Y Y' : MarkedSSetOver S} (e : Y ≅ Y') :
    (flatMapOver X Y : SSet.{u}) ≅ (flatMapOver X Y' : SSet.{u}) where
  hom := (markedMapOverPostcomp X e.hom).hom
  inv := (markedMapOverPostcomp X e.inv).hom
  hom_inv_id := by
    have h : markedMapOverPostcomp X e.hom ≫ markedMapOverPostcomp X e.inv = 𝟙 _ := by
      rw [← markedMapOverPostcomp_comp, Iso.hom_inv_id, markedMapOverPostcomp_id]
    exact congrArg (fun f ↦ f.hom) h
  inv_hom_id := by
    have h : markedMapOverPostcomp X e.inv ≫ markedMapOverPostcomp X e.hom = 𝟙 _ := by
      rw [← markedMapOverPostcomp_comp, Iso.inv_hom_id, markedMapOverPostcomp_id]
    exact congrArg (fun f ↦ f.hom) h

private theorem categoricalEquivalences_flatMapOverPrecomp_of_cartesian
    {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : IsCartesianEquivalence f)
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp Z.hom) :
    categoricalEquivalences (flatMapOverPrecomp f Z) := by
  obtain ⟨hp, hm⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hZ
  let N := MarkedSSetOver.mk (natural Z.hom.hom hp) Z.hom.hom
  let e : Z ≅ N := Over.isoMk (eqToIso hm) (by
    apply MarkedSSet.hom_ext
    have hu : (eqToHom hm).hom = 𝟙 Z.left.obj := by
      change forget.map (eqToHom hm) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
    exact (congrArg (· ≫ Z.hom.hom) hu).trans (Category.id_comp _))
  let eX := postcomposeFlatMapOverIso X e
  let eY := postcomposeFlatMapOverIso Y e
  have hw : flatMapOverPrecomp f Z ≫ eX.hom = eY.hom ≫ flatMapOverPrecomp f N := by
    change (markedMapOverPrecomp f Z ≫ markedMapOverPostcomp X e.hom).hom =
      (markedMapOverPostcomp Y e.hom ≫ markedMapOverPrecomp f N).hom
    exact congrArg Hom.hom (markedMapOver_precomp_postcomp f e.hom)
  apply categoricalEquivalences.of_postcomp _ eX.hom (categoricalEquivalences.of_isIso _)
  rw [hw]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (hf _ hp))

private theorem categoricalEquivalences_flatMapOverPrecomp_of_cocartesian
    {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : cocartesianEquivalences S f)
    (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp (oppositeFunctor.map Z.hom)) :
    categoricalEquivalences (flatMapOverPrecomp f Z) := by
  let O := oppositeOver S
  have hZO : markedAnodyne.rlp (O.obj Z).hom :=
    (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2 hZ
  have hMap := categoricalEquivalences_flatMapOverPrecomp_of_cartesian (O.map f) hf (O.obj Z) hZO
  apply (categoricalEquivalences_op_iff _).1
  let eX := flatMapOverOppositeIso X Z
  let eY := flatMapOverOppositeIso Y Z
  apply categoricalEquivalences.of_postcomp _ eX.hom (categoricalEquivalences.of_isIso _)
  rw [flatMapOverOppositeIso_precomp f Z]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hMap

private theorem isFibrant_pi [ModelCategory MarkedSSet.{u}]
    (hF : fibrations MarkedSSet.{u} =
      (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp)
    {ι : Type u} (Z : ι → MarkedSSet.{u}) (hZ : ∀ i, IsFibrant (Z i)) :
    IsFibrant (∏ᶜ Z) := by
  rw [isFibrant_iff, fibration_iff, hF]
  have hFZ (i : ι) : (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp
      (terminal.from (Z i)) := by
    have h := hZ i
    rwa [isFibrant_iff, fibration_iff, hF] at h
  intro A B f hf
  constructor
  intro a b _
  let sq (i : ι) : CommSq (a ≫ Pi.π Z i) f (terminal.from (Z i)) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  have hLift (i : ι) : (sq i).HasLift := (hFZ i f hf).sq_hasLift (sq i)
  refine ⟨⟨Pi.lift (fun i ↦ (sq i).lift), ?_, terminal.hom_ext _ _⟩⟩
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Pi.lift_comp_π]
  exact (sq i).fac_left

private theorem cofreeRelativeNerve_isCocartesianFibrant (c : C)
    {U : SSet.{u}} (p : U ⟶ (Δ[0] : SSet.{u})) (hp : IsCartesianFibration p) :
    markedAnodyne.rlp (oppositeFunctor.map (cofreeRelativeNerve c (natural p hp)).hom) := by
  let Z := natural p hp
  obtain ⟨M, _, _, hF, hA, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  have hp' : markedAnodyne.rlp (overPointFunctor.obj Z).hom := by
    rw [show (overPointFunctor.obj Z).hom = naturalHom p hp from isTerminalSharpPoint.hom_ext _ _]
    exact rlp_markedAnodyne_naturalHom hp
  have hZ : IsFibrant Z := (hA Z).2 ((rlp_overPointFunctor_iff_naturallyMarked Z).1 hp')
  let F := (evaluationRightAdjoint MarkedSSet.{u} c).obj Z
  have hFib (d : C) : IsFibrant (F.obj d) := isFibrant_pi hF _ (fun _ ↦ hZ)
  exact rlp_op_markedRelativeNerveProjection F (fun d ↦ ((hA _).1 (hFib d)).1)
    (fun d ↦ ((hA _).1 (hFib d)).2)

/-- The original marked left adjoint takes all coCartesian equivalences to
pointwise Cartesian equivalences. -/
public theorem absoluteCartesianEquivalences_markedLeftAdjoint_map_of_cocartesian
    {X Y : MarkedSSetOver (nerve C)} (f : X ⟶ Y)
    (hf : cocartesianEquivalences (nerve C) f) (c : C) :
    absoluteCartesianEquivalences (((L).map f).app c) := by
  intro U p hp
  let Z := natural p hp
  let N := cofreeRelativeNerve c Z
  have hN : markedAnodyne.rlp (oppositeFunctor.map N.hom) :=
    cofreeRelativeNerve_isCocartesianFibrant c p hp
  have hTest := categoricalEquivalences_flatMapOverPrecomp_of_cocartesian f hf N hN
  have hPoint : overPointFunctor.obj Z = MarkedSSetOver.mk Z p :=
    congrArg Over.mk (isTerminalSharpPoint.hom_ext _ _)
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  rw [← hPoint]
  let eX := markedValueMappingIso X c Z
  let eY := markedValueMappingIso Y c Z
  apply categoricalEquivalences.of_precomp eY.hom _ (categoricalEquivalences.of_isIso _)
  rw [← markedValueMappingIso_precomp f c Z]
  exact categoricalEquivalences.comp_mem _ _ hTest (categoricalEquivalences.of_isIso _)

/-- HTT Proposition 3.2.5.18(2). The original marked relative nerve is a
right Quillen equivalence for the coCartesian and projective models. -/
public theorem exists_markedRelativeNerveQuillenEquivalence (C : Type u) [SmallCategory C] :
    ∃ (M : ModelCategory (MarkedSSetOver (nerve C)))
      (P : ModelCategory (C ⥤ MarkedSSet.{u})), letI := M; letI := P
      HomotopicalAlgebra.cofibrations (MarkedSSetOver (nerve C)) = cofibrationsOver (nerve C) ∧
      weakEquivalences (MarkedSSetOver (nerve C)) = cocartesianEquivalences (nerve C) ∧
      fibrations (MarkedSSetOver (nerve C)) =
        (cofibrationsOver (nerve C) ⊓ cocartesianEquivalences (nerve C)).rlp ∧
      HomotopicalAlgebra.cofibrations (C ⥤ MarkedSSet.{u}) =
        ((MarkedSSet.cofibrations.rlp).functorCategory C).llp ∧
      weakEquivalences (C ⥤ MarkedSSet.{u}) =
        absoluteCartesianEquivalences.functorCategory C ∧
      fibrations (C ⥤ MarkedSSet.{u}) =
        (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp.functorCategory C ∧
      ∃ h : IsQuillenAdjunction (markedAdjunction (C := C)),
        IsIso h.derivedAdjunction.unit ∧ IsIso h.derivedAdjunction.counit := by
  obtain ⟨M, hmC, hmW, hmF, hmA⟩ := exists_cocartesianModelCategory (nerve C)
  obtain ⟨P, hpC, hpW, hpF, hpA⟩ := exists_markedProjectiveDiagramModel C
  let : ModelCategory (MarkedSSetOver (nerve C)) := M
  let : ModelCategory (C ⥤ MarkedSSet.{u}) := P
  have hW {F H : C ⥤ MarkedSSet.{u}} (f : F ⟶ H) :
      WeakEquivalence f ↔ ∀ c, absoluteCartesianEquivalences (f.app c) := by
    rw [weakEquivalence_iff, hpW]
    rfl
  have h := isQuillenAdjunction_markedRelativeNerve_of_preserves_trivialCofibrations
    hmC hmW hpC (fun f ↦ hW f) (fun f _ hf c ↦
      absoluteCartesianEquivalences_markedLeftAdjoint_map_of_cocartesian f hf c)
  exact ⟨M, P, hmC, hmW, hmF, hpC, hpW, hpF, h,
    markedRelativeNerve_derivedUnitCounit_isIso hmW
      (fun X hX ↦ (hmA X).1 hX) (fun f ↦ hW f) (fun F hF ↦ (hpA F).1 hF) h⟩

end

end HigherToposTheory.RelativeNerve
