module

import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import HigherToposTheory.Chapter3.RelativeNerveQuillen

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {C : Type u} [SmallCategory C]

local notation "L" => markedLeftAdjointFunctor (C := C)
local notation "N" => markedRelativeNerveFunctor (C := C)

section Model

variable [ModelCategory (MarkedSSetOver (nerve C))] [ModelCategory (C ⥤ MarkedSSet.{u})]

/-- For the specified actual slice and projective cofibration classes, the
only additional Quillen axiom for the original marked adjunction is the
absolute weak-equivalence condition on images of slice trivial cofibrations. -/
theorem isQuillenAdjunction_markedRelativeNerve_of_preserves_trivialCofibrations
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver (nerve C)) = cofibrationsOver (nerve C))
    (hS : weakEquivalences (MarkedSSetOver (nerve C)) = cocartesianEquivalences (nerve C))
    (hP : HomotopicalAlgebra.cofibrations (C ⥤ MarkedSSet.{u}) =
      ((MarkedSSet.cofibrations.rlp).functorCategory C).llp)
    (hD : ∀ {F G : C ⥤ MarkedSSet.{u}} (a : F ⟶ G),
      WeakEquivalence a ↔ ∀ c, absoluteCartesianEquivalences (a.app c))
    (hw : ∀ {X Y : MarkedSSetOver (nerve C)} (f : X ⟶ Y),
      cofibrationsOver (nerve C) f → cocartesianEquivalences (nerve C) f →
        ∀ c, absoluteCartesianEquivalences (((L).map f).app c)) :
    IsQuillenAdjunction (markedAdjunction (C := C)) where
  map_cofibration _ _ f hf := by
    rw [hC] at hf
    rw [hP]
    intro P Q p hp
    exact hasLiftingProperty_markedLeftAdjoint_map f hf p hp
  map_trivialCofibration X Y f hf := by
    rw [trivialCofibrations, hC, hS] at hf
    rw [trivialCofibrations, hP]
    refine ⟨?_, (weakEquivalence_iff _).1 ((hD _).2 (hw f hf.1 hf.2))⟩
    intro P Q p hp
    exact hasLiftingProperty_markedLeftAdjoint_map f hf.1 p hp

/-- The actual marked mate is the Quillen-equivalence comparison for the
coCartesian slice and the projective marked diagram classes. -/
theorem markedRelativeNerveQuillenCriterion
    (hS : weakEquivalences (MarkedSSetOver (nerve C)) = cocartesianEquivalences (nerve C))
    (hSF : ∀ X : MarkedSSetOver (nerve C), IsFibrant X → markedAnodyne.rlp (oppositeFunctor.map X.hom))
    (hD : ∀ {F G : C ⥤ MarkedSSet.{u}} (a : F ⟶ G),
      WeakEquivalence a ↔ ∀ c, absoluteCartesianEquivalences (a.app c))
    (hDF : ∀ F : C ⥤ MarkedSSet.{u}, IsFibrant F →
      (∀ c, (F.obj c).obj.Quasicategory) ∧
      ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
        e ∈ (F.obj c).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (h : IsQuillenAdjunction (markedAdjunction (C := C))) :
    h.WeakEquivalenceCriterion := by
  intro X F _ hF f
  let a := (markedAdjunction.homEquiv X F).symm f
  have ha : (markedAdjunction.homEquiv X F) a = f := Equiv.apply_symm_apply _ _
  suffices WeakEquivalence ((markedAdjunction.homEquiv X F) a) ↔ WeakEquivalence a by
    simpa only [ha] using this
  let S := MarkedSSetOver (nerve C)
  let d := factorizationData (trivialCofibrations S) (fibrations S) (terminal.from X)
  let j := d.i
  let : Fibration d.p := (fibration_iff _).2 d.hp
  let : IsFibrant (⊤_ S) := (isFibrant_iff_of_isTerminal (𝟙 (⊤_ S)) terminalIsTerminal).2 inferInstance
  have hY : IsFibrant d.Z := isFibrant_of_fibration d.p
  have hj : WeakEquivalence j := (mem_trivialCofibrations_iff j).1 d.hi |>.2
  have hl : trivialCofibrations (C ⥤ MarkedSSet.{u}) ((L).map j) := h.map_trivialCofibration _ d.hi
  have hLj := (mem_trivialCofibrations_iff ((L).map j)).1 hl
  let tp : F ⟶ ⊤_ (C ⥤ MarkedSSet.{u}) := terminal.from F
  let tq : (L).obj d.Z ⟶ ⊤_ (C ⥤ MarkedSSet.{u}) := terminal.from ((L).obj d.Z)
  let sq : CommSq a ((L).map j) tp tq := ⟨terminal.hom_ext _ _⟩
  let : Cofibration ((L).map j) := hLj.1
  let : WeakEquivalence ((L).map j) := hLj.2
  let : Fibration tp := hF
  have hLift : HasLiftingProperty ((L).map j) tp := inferInstance
  obtain ⟨b⟩ := (hLift.sq_hasLift sq).exists_lift
  have hb : a = (L).map j ≫ b.l := b.fac_left.symm
  have hMate :
      (markedAdjunction.homEquiv X F) a = j ≫ (markedAdjunction.homEquiv d.Z F) b.l :=
    (congrArg (markedAdjunction.homEquiv X F) hb).trans
      (markedAdjunction.homEquiv_naturality_left j b.l)
  have hi : cocartesianEquivalences (nerve C) j :=
    hS ▸ (weakEquivalence_iff _).1 hj
  have hMark (Y : S) (g : Y ⟶ (N).obj F) :
      WeakEquivalence g ↔ cocartesianEquivalences (nerve C) g := by
    rw [weakEquivalence_iff, hS]
  have hD' : WeakEquivalence a ↔ WeakEquivalence b.l := by
    rw [weakEquivalence_iff, weakEquivalence_iff]
    let W := weakEquivalences (C ⥤ MarkedSSet.{u})
    have hLj' : W ((L).map j) := (weakEquivalence_iff _).1 hLj.2
    exact (Iff.of_eq (congrArg (fun g ↦ W g) hb)).trans
      ⟨fun hm ↦ W.of_precomp _ _ hLj' hm, fun hm ↦ W.comp_mem _ _ hLj' hm⟩
  have hS' : WeakEquivalence ((markedAdjunction.homEquiv X F) a) ↔
      WeakEquivalence ((markedAdjunction.homEquiv d.Z F) b.l) := by
    rw [hMate, hMark, hMark]
    let W := cocartesianEquivalences (nerve C)
    let : W.HasTwoOutOfThreeProperty := by dsimp only [W, cocartesianEquivalences]; infer_instance
    exact ⟨fun hm ↦ W.of_precomp _ _ hi hm, fun hm ↦ W.comp_mem _ _ hi hm⟩
  obtain ⟨hQ, hM⟩ := hDF F hF
  exact hS'.trans ((hMark _ _).trans
    ((isCartesianEquivalence_oppositeOver_markedAdjunction_mate_iff d.Z (hSF d.Z hY) F hQ hM b.l).trans
      ((hD b.l).symm.trans hD'.symm)))

/-- The derived unit and counit of the original marked relative-nerve
Quillen adjunction are isomorphisms for the actual source weak classes. -/
theorem markedRelativeNerve_derivedUnitCounit_isIso
    (hS : weakEquivalences (MarkedSSetOver (nerve C)) = cocartesianEquivalences (nerve C))
    (hSF : ∀ X : MarkedSSetOver (nerve C), IsFibrant X → markedAnodyne.rlp (oppositeFunctor.map X.hom))
    (hD : ∀ {F G : C ⥤ MarkedSSet.{u}} (a : F ⟶ G),
      WeakEquivalence a ↔ ∀ c, absoluteCartesianEquivalences (a.app c))
    (hDF : ∀ F : C ⥤ MarkedSSet.{u}, IsFibrant F →
      (∀ c, (F.obj c).obj.Quasicategory) ∧
      ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
        e ∈ (F.obj c).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (h : IsQuillenAdjunction (markedAdjunction (C := C))) :
    IsIso h.derivedAdjunction.unit ∧ IsIso h.derivedAdjunction.counit := by
  have : h.leftDerived.IsEquivalence :=
    h.left_isEquivalence_iff_criterion.2 (markedRelativeNerveQuillenCriterion hS hSF hD hDF h)
  have : h.rightDerived.IsEquivalence := h.left_isEquivalence_iff_right.1 inferInstance
  exact ⟨inferInstance, inferInstance⟩

end Model

end

end HigherToposTheory.RelativeNerve
