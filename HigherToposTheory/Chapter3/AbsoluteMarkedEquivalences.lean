module

public import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import all HigherToposTheory.Chapter3.SharpRightAnodyne
public import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Cartesian equivalences over the point

A cofibration that is a Cartesian equivalence over the point is detected by
lifting against pullback-homs of sharp boundaries and naturally marked terminal
fibrations. These tests give weak saturation. Opposing the flat marked mapping
spaces shows that opposition reflects Cartesian equivalences over the point.
-/

public section

section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
  MorphismProperty Opposite
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

private abbrev point : SSet.{u} := Δ[0]

/-- The maximally marked standard point is terminal among marked simplicial sets. -/
@[expose] def isTerminalSharpPoint : IsTerminal (sharp.obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun X ↦ (sharpHomEquiv X _).symm
    (stdSimplex.isTerminalObj₀.from X.obj))
    (fun _ _ ↦ hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Regard a marked simplicial set as an object over the standard point. -/
@[expose] def overPointFunctor : MarkedSSet.{u} ⥤ MarkedSSetOver (Δ[0] : SSet.{u}) where
  obj X := Over.mk (isTerminalSharpPoint.from X)
  map f := Over.homMk f (isTerminalSharpPoint.hom_ext _ _)
  map_id _X := Over.OverMorphism.ext rfl
  map_comp _f _g := Over.OverMorphism.ext rfl

/-- Cartesian equivalences of marked simplicial sets regarded as objects over the point. -/
@[expose] def absoluteCartesianEquivalences : MorphismProperty MarkedSSet.{u} :=
  (cartesianEquivalences (Δ[0] : SSet.{u})).inverseImage overPointFunctor

private noncomputable def absoluteMappingIso (X Z : MarkedSSet.{u}) :
    markedMapOver (overPointFunctor.obj X) (overPointFunctor.obj Z) ≅ (ihom X).obj Z := by
  let W := (ihom X).obj Z
  let A := flatMapOver (overPointFunctor.obj X) (overPointFunctor.obj Z)
  let e : (A : SSet.{u}) ≅ W.obj :=
    SSet.Subcomplex.eqToIso (flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀
      (overPointFunctor.obj X) (overPointFunctor.obj Z)) ≪≫ SSet.Subcomplex.topIso _
  have he : e.hom = A.ι := rfl
  have h : e.inv ≫ A.ι = 𝟙 _ := he ▸ e.inv_hom_id
  refine { hom := comapHom _ _, inv := ⟨e.inv, ?_⟩, hom_inv_id := ?_, inv_hom_id := ?_ }
  · intro a ha
    change (a ≫ e.inv) ≫ A.ι ∈ W.marked
    rwa [Category.assoc, h, Category.comp_id]
  · apply hom_ext
    change A.ι ≫ e.inv = 𝟙 _
    rw [← he, e.hom_inv_id]
  · exact hom_ext h

set_option maxHeartbeats 1000000 in
private theorem absoluteMappingIso_naturality {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (Z : MarkedSSet.{u}) :
    markedMapOverPrecomp (overPointFunctor.map f) (overPointFunctor.obj Z) ≫
      (absoluteMappingIso A Z).hom = (absoluteMappingIso B Z).hom ≫ (pre f).app Z := by
  let M := markedMapOver (overPointFunctor.obj B) (overPointFunctor.obj Z)
  let q := markedMapOverPrecomp (overPointFunctor.map f) (overPointFunctor.obj Z)
  let a := (absoluteMappingIso A Z).hom
  let b := (absoluteMappingIso B Z).hom
  have hu : uncurryHom (q ≫ a) = f ▷ M ≫ uncurryHom b := by
    have h := markedMapOverEquiv_comp_precomp (overPointFunctor.map f)
      (overPointFunctor.obj Z) (𝟙 M)
    change uncurryHom ((𝟙 M ≫ q) ≫ a) =
      f ▷ M ≫ uncurryHom (𝟙 M ≫ b) at h
    simp only [Category.id_comp] at h
    exact h
  refine ((ihom.adjunction A).homEquiv M Z).symm.injective ?_
  change MonoidalClosed.uncurry (q ≫ a) = MonoidalClosed.uncurry (b ≫ (pre f).app Z)
  rw [uncurry_pre_app]
  change ((ihom.adjunction A).homEquiv M Z).symm (q ≫ a) =
    f ▷ M ≫ ((ihom.adjunction B).homEquiv M Z).symm b
  rw [ihom_adjunction_homEquiv, ihom_adjunction_homEquiv]
  exact hu

private noncomputable def absoluteCofibrationTests
    (t : Σ Z : SSet.{u}, Σ p : Z ⟶ point.{u}, PLift (IsCartesianFibration p))
    (n : ℕ) : Arrow MarkedSSet.{u} :=
  (.op (Arrow.mk (sharp.map (boundary n).ι))) ⋔
    Arrow.mk (isTerminalSharpPoint.from (natural t.2.1 t.2.2.down))

private noncomputable def absoluteTestMaps : MorphismProperty MarkedSSet.{u} :=
  .ofHoms fun t : (Σ Z : SSet.{u}, Σ p : Z ⟶ point.{u}, PLift (IsCartesianFibration p)) × ℕ ↦
    (absoluteCofibrationTests t.1 t.2).hom

private theorem hasLiftingProperty_absoluteCofibrationTest
    {A B : MarkedSSet.{u}} (f : A ⟶ B) {Z : SSet.{u}} (p : Z ⟶ point.{u})
    (hp : IsCartesianFibration p) (n : ℕ) :
    HasLiftingProperty f (absoluteCofibrationTests ⟨Z, p, ⟨hp⟩⟩ n).hom ↔
      HasLiftingProperty (boundary n).ι
        (sharpMapOverPrecomp (overPointFunctor.map f) (MarkedSSetOver.mk (natural p hp) p)) := by
  let Zm := natural p hp
  let E := overPointFunctor.obj Zm
  have he : E = MarkedSSetOver.mk (natural p hp) p := by
    have h : isTerminalSharpPoint.from Zm = naturalHom p hp := isTerminalSharpPoint.hom_ext _ _
    exact congrArg Over.mk h
  rw [← he]
  let q := markedMapOverPrecomp (overPointFunctor.map f) E
  let g := sharp.map (boundary n).ι
  let e : Arrow.mk q ≅ Arrow.mk ((pre f).app Zm) :=
    Arrow.isoMk (absoluteMappingIso B Zm) (absoluteMappingIso A Zm)
      (absoluteMappingIso_naturality f Zm).symm
  change HasLiftingProperty f ((.op (Arrow.mk g)) ⋔
    Arrow.mk (isTerminalSharpPoint.from Zm)).hom ↔ _
  refine (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff'
    (f := f) (g := g) (h := isTerminalSharpPoint.from Zm)).symm.trans ?_
  refine (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (f := f) (g := g) (X := Zm) isTerminalSharpPoint).trans ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_right g e).symm.trans ?_
  rw [sharpMapOverPrecomp_eq_markedCoreMap]
  exact Adjunction.hasLiftingProperty_iff sharpCoreAdjunction (boundary n).ι q

set_option maxHeartbeats 1000000 in
private theorem absoluteTestMaps_llp_iff {A B : MarkedSSet.{u}} (f : A ⟶ B) :
    absoluteTestMaps.llp f ↔
      ∀ (Z : SSet.{u}) (p : Z ⟶ point.{u}) (hp : IsCartesianFibration p),
        trivialKanFibrations
          (sharpMapOverPrecomp (overPointFunctor.map f) (MarkedSSetOver.mk (natural p hp) p)) := by
  refine ⟨fun h Z p hp ↦ (trivialKanFibrations_iff _).2 (fun n ↦ ?_), fun h ↦ ?_⟩
  · let t : (Σ Z : SSet.{u}, Σ p : Z ⟶ point.{u}, PLift (IsCartesianFibration p)) × ℕ :=
      ⟨⟨Z, p, ⟨hp⟩⟩, n⟩
    have ht : absoluteTestMaps (absoluteCofibrationTests t.1 t.2).hom :=
      MorphismProperty.ofHoms.mk t
    exact (hasLiftingProperty_absoluteCofibrationTest f p hp n).1
      (h (absoluteCofibrationTests t.1 t.2).hom ht)
  · rintro _ _ _ ⟨⟨⟨Z, p, ⟨hp⟩⟩, n⟩⟩
    exact (hasLiftingProperty_absoluteCofibrationTest f p hp n).2
      ((trivialKanFibrations_iff _).1 (h Z p hp) n)

private theorem absoluteCartesianEquivalences_and_cofibrations_eq :
    absoluteCartesianEquivalences.{u} ⊓ cofibrations = absoluteTestMaps.llp ⊓ cofibrations := by
  ext A B f
  refine ⟨fun ⟨hf, hc⟩ ↦ ⟨(absoluteTestMaps_llp_iff f).2 (fun Z p hp ↦ ?_), hc⟩,
    fun ⟨hf, hc⟩ ↦ ⟨?_, hc⟩⟩
  · let E := MarkedSSetOver.mk (natural p hp) p
    let q := sharpMapOverPrecomp (overPointFunctor.map f) E
    let : (sharpMapOver (overPointFunctor.obj A) E : SSet.{u}).KanComplex :=
      (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
    have hE : markedAnodyne.rlp E.hom := rlp_markedAnodyne_naturalHom hp
    have hq : rightFibrations q := by
      dsimp only [q]
      rw [sharpMapOverPrecomp_eq_markedCoreMap]
      exact rightFibrations_markedCoreMap
        (rlp_markedAnodyne_markedMapOverPrecomp (overPointFunctor.map f) hc hE)
    have hInv := (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hf p hp
    rw [trivialKanFibrations_iff]
    exact fun n ↦ rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse q hq hInv
      (boundary n).ι (monomorphisms.infer_property _)
  · apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
    intro Z p hp
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [rlp_monomorphisms]
    exact (absoluteTestMaps_llp_iff f).1 hf Z p hp

instance isWeaklySaturated_absoluteCartesianEquivalences_cofibrations :
    IsWeaklySaturated.{u} (absoluteCartesianEquivalences.{u} ⊓ cofibrations) := by
  rw [absoluteCartesianEquivalences_and_cofibrations_eq]
  refine (isWeaklySaturated_iff_of_hasCoproducts _).2 ⟨inferInstance, ?_, inferInstance⟩
  constructor
  intro J _ _ _ _
  rw [isStableUnderTransfiniteCompositionOfShape_iff]
  intro A B f h
  exact ⟨absoluteTestMaps.llp.transfiniteCompositionsOfShape_le J f
      (transfiniteCompositionsOfShape_monotone J inf_le_left f h),
    cofibrations.transfiniteCompositionsOfShape_le J f
      (transfiniteCompositionsOfShape_monotone J inf_le_right f h)⟩

/-- Minimal marking carries categorical equivalences to Cartesian equivalences over the point. -/
theorem absoluteCartesianEquivalences_flat_map {A B : SSet.{u}} (f : A ⟶ B)
    (hf : SSet.categoricalEquivalences f) : absoluteCartesianEquivalences (flat.map f) := by
  have h : overPointFunctor.map (flat.map f) = flatOverPointMap f :=
    Over.OverMorphism.ext rfl
  change IsCartesianEquivalence (overPointFunctor.map (flat.map f))
  rw [h, isCartesianEquivalence_flatOverPointMap_iff]
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hf

/-- Marked anodyne maps are Cartesian equivalences over the point. -/
theorem absoluteCartesianEquivalences_of_markedAnodyne {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (hf : markedAnodyne f) : absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_markedAnodyne (overPointFunctor.map f) hf

instance absoluteCartesianEquivalences_twoOutOfThree :
    absoluteCartesianEquivalences.{u}.HasTwoOutOfThreeProperty :=
  inferInstanceAs (MorphismProperty.inverseImage _ _).HasTwoOutOfThreeProperty

end HigherToposTheory.MarkedSSet

end

section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

private theorem invStruct_unop_iff {X : SSet.{u}} (e : X.op _⦋1⦌) :
    Nonempty (Edge.mk' (SSet.opObjEquiv e)).InvStruct ↔ Nonempty (Edge.mk' e).InvStruct := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨I⟩ := nonempty_invStruct_op (SSet.opObjEquiv e) h
    exact ⟨I.ofEq rfl⟩
  · obtain ⟨I⟩ := nonempty_invStruct_op e h
    exact ⟨(I.map (SSet.opFunctorCompOpFunctorIso.hom.app X)).ofEq rfl⟩

private theorem mem_natural_iff_invStruct_terminal
    {X S : SSet.{u}} [X.Quasicategory] (p : X ⟶ S) (hp : IsCartesianFibration p)
    (hS : IsTerminal S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    e ∈ (natural p hp).marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  change IsCartesianEdge p e ↔ Nonempty a.InvStruct
  conv_lhs => rw [← ha]
  rw [isCartesianEdge_iff_isIso_homMk_of_isTerminal p hS a]
  exact isIso_homMk_iff_nonempty_invStruct a

private theorem oppositeOver_natural_terminal
    {X : SSet.{u}} (p : X ⟶ Δ[0]) (hp : IsCartesianFibration p)
    (hq : IsCartesianFibration (SSet.opFunctor.map p)) :
    (oppositeOver _).obj (MarkedSSetOver.mk (natural p hp) p) =
      MarkedSSetOver.mk (natural (SSet.opFunctor.map p) hq) (SSet.opFunctor.map p) := by
  let : InnerFibration p := hp.innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hS := stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
  have hM : (oppositeFunctor.obj (natural p hp)).marked = (natural (SSet.opFunctor.map p) hq).marked := by
    ext e
    change unopEdge e ∈ (natural p hp).marked ↔ _
    rw [mem_natural_iff_invStruct_terminal p hp stdSimplex.isTerminalObj₀,
      mem_natural_iff_invStruct_terminal _ hq hS, yonedaEquiv_unopEdge]
    exact invStruct_unop_iff _
  let M := oppositeFunctor.obj (natural p hp)
  let N := natural (SSet.opFunctor.map p) hq
  have mkEq {K : SSet.{u}} (U V : Set ((Δ[1] : SSet.{u}) ⟶ K))
      (hU : ∀ x, SSet.const x ∈ U) (hV : ∀ x, SSet.const x ∈ V) (h : U = V) :
      MarkedSSet.mk K U hU = MarkedSSet.mk K V hV := by
    subst V
    rfl
  have h : M = N := mkEq _ _ M.const_mem N.const_mem hM
  change Over.mk (oppositeFunctor.map (naturalHom p hp) ≫ (sharpOppositeIso _).hom) =
    Over.mk (naturalHom (SSet.opFunctor.map p) hq)
  -- The maps to the sharp opposite point agree by terminality after the equality of markings.
  let T : IsTerminal (sharp.obj (SSet.opFunctor.obj (Δ[0] : SSet.{u}))) :=
    isTerminalSharpPoint.ofIso (sharp.mapIso (stdSimplex.opIso ⦋0⦌)).symm
  have lhs : oppositeFunctor.map (naturalHom p hp) ≫ (sharpOppositeIso _).hom = T.from M :=
    T.hom_ext _ _
  have rhs : naturalHom (SSet.opFunctor.map p) hq = T.from N := T.hom_ext _ _
  rw [lhs, rhs]
  exact congrArg (fun Z ↦ Over.mk (T.from Z)) h

private noncomputable def oppPointTransport :
    overPointFunctor.{u} ⋙ oppositeOver (Δ[0] : SSet.{u}) ⋙
      Over.map (sharp.map (stdSimplex.opIso ⦋0⦌).hom) ≅
    oppositeFunctor ⋙ overPointFunctor :=
  NatIso.ofComponents (fun A ↦ Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _))
    (fun {A B} f ↦ Over.OverMorphism.ext (by
      change oppositeFunctor.map f ≫ 𝟙 _ = 𝟙 _ ≫ oppositeFunctor.map f
      rw [Category.comp_id, Category.id_comp]))

/-- Simplicial opposition reflects Cartesian equivalences of marked simplicial sets over the point. -/
theorem absoluteCartesianEquivalences_of_opposite {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (hf : absoluteCartesianEquivalences (oppositeFunctor.map f)) :
    absoluteCartesianEquivalences f := by
  let P := (Δ[0] : SSet.{u})
  let V := overPointFunctor.{u}
  let O := oppositeOver P
  let e := stdSimplex.opIso.{u} ⦋0⦌
  let F := Over.map (sharp.map e.hom)
  let W := cartesianEquivalences P
  have hv : W ((V ⋙ O ⋙ F).map f) := by
    have hn := oppPointTransport.hom.naturality f
    change (V ⋙ O ⋙ F).map f ≫ oppPointTransport.hom.app B =
      oppPointTransport.hom.app A ≫ (oppositeFunctor ⋙ V).map f at hn
    have hA : W (oppPointTransport.hom.app A) := isCartesianEquivalence_of_isIso _
    have hB : W (oppPointTransport.hom.app B) := isCartesianEquivalence_of_isIso _
    exact W.of_postcomp _ _ hB (hn.symm ▸ W.comp_mem _ _ hA hf)
  have hvo := (isCartesianEquivalence_map_baseIso_iff e (O.map (V.map f))).1 hv
  change IsCartesianEquivalence (V.map f)
  intro Z p hp
  let : InnerFibration p := hp.innerFibration
  let : Z.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : Z.op.Quasicategory := HigherToposTheory.quasicategory_op
  let q := SSet.opFunctor.map p
  have hq' : IsCartesianFibration (stdSimplex.isTerminalObj₀.from Z.op ≫ e.inv) :=
    isCartesianFibration_comp (isCartesianFibration_toPoint Z.op)
      (isCartesianFibration_of_isIso e.inv)
  have hq : IsCartesianFibration q := by
    have he := (stdSimplex.isTerminalObj₀.ofIso e.symm).hom_ext q
      (stdSimplex.isTerminalObj₀.from Z.op ≫ e.inv)
    exact he.symm ▸ hq'
  let E := MarkedSSetOver.mk (natural p hp) p
  have hE : O.obj E = MarkedSSetOver.mk (natural q hq) q := oppositeOver_natural_terminal p hp hq
  have hTest := hvo q hq
  rw [← hE] at hTest
  have h := flatMapOverOppositeIso_precomp (V.map f) E
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply (categoricalEquivalences_op_iff _).1
  apply SSet.categoricalEquivalences.of_postcomp _ (flatMapOverOppositeIso (V.obj A) E).hom
    (SSet.categoricalEquivalences.of_isIso (flatMapOverOppositeIso (V.obj A) E).hom)
  rw [h]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hTest)

end HigherToposTheory.MarkedSSet

end
