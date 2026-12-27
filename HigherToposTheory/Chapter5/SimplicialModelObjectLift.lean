module

public import HigherToposTheory.Chapter5.SimplicialQuillenEquivalenceChains
import HigherToposTheory.Chapter1.EnrichedModelCategories

/-!
# Object universe lifts of simplicial model categories

The object presentation keeps the simplicial Homs and transports the model classes along its
ordinary equivalence. This lets a Quillen span with different object universes be used in the
bundled chain interface.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

noncomputable section

universe u v w a

namespace HigherToposTheory

set_option hygiene false in
local notation "V" => SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment V

namespace SplitUniverseQuillen.ObjectPresentation

attribute [local instance] model kanQuillenModelCategory kanQuillen_isMonoidalModelCategory

variable {C : Type v} [EnrichedCategory V C] [ModelCategory (U C)]

set_option backward.isDefEq.respectTransparency false in
private theorem isSimplicialModelCategory_objects (h : IsSimplicialModelCategory.{u} (U C)) :
    IsSimplicialModelCategory.{u} (U (Objects.{a} C)) := by
  obtain ⟨⟨T⟩, ⟨S⟩, hGap⟩ := isEnrichedModelCategory_iff_pullbackComparison.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 h)
  let E := ordinary.{u, v, a} C
  apply isEnrichedModelCategory_iff_isSimplicialModelCategory.1
  apply isEnrichedModelCategory_iff_pullbackComparison.2
  refine ⟨⟨⟨fun X K ↦ E.functor.obj (T.tensor (E.inverse.obj X) K),
    fun X K ↦ T.unit (E.inverse.obj X) K,
    fun X Y K L ↦ T.represents (E.inverse.obj X) (E.inverse.obj Y) K L⟩⟩,
    ⟨⟨fun Y K ↦ E.functor.obj (S.cotensor (E.inverse.obj Y) K),
      fun Y K ↦ S.counit (E.inverse.obj Y) K,
      fun Y X K L ↦ S.represents (E.inverse.obj Y) (E.inverse.obj X) K L⟩⟩, ?_⟩
  intro A B X Y i p P hi hp
  let Q : (eHomFunctor V (U C)).PullbackObjObj (E.inverse.map i) (E.inverse.map p) :=
    ⟨P.pt, P.fst, P.snd, P.isPullback, P.π, P.π_fst, P.π_snd⟩
  obtain ⟨hFib, hTriv⟩ := hGap _ _ Q ⟨hi.1⟩ ⟨hp.1⟩
  exact ⟨hFib, fun h ↦ hTriv (h.imp (fun hi ↦ ⟨hi.1⟩) (fun hp ↦ ⟨hp.1⟩))⟩

variable {D : Type w} [EnrichedCategory V D] [ModelCategory (U D)]
  {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C} {adj : F.forget ⊣ G.forget}

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalence_leftDerived_quillen (q : IsQuillenAdjunction adj)
    (h : q.leftDerived.IsEquivalence) :
    (quillen.{u, v, w, a, a} q).leftDerived.IsEquivalence := by
  apply (quillen q).left_isEquivalence_iff_criterion.2
  intro X Y hX hY f
  have : IsCofibrant ((ordinary.{u, v, a} C).inverse.obj X) := (isCofibrant_iff C X).1 hX
  have : IsFibrant ((ordinary.{u, w, a} D).inverse.obj Y) := (isFibrant_iff D Y).1 hY
  simp only [ordinaryAdjunction, CategoryTheory.Adjunction.mkOfHomEquiv_homEquiv]
  have hCriterion := (q.left_isEquivalence_iff_criterion.1 h) ((ordinary C).inverse.obj X)
    ((ordinary D).inverse.obj Y) f
  exact ⟨fun hf ↦ ⟨(hCriterion.1 ⟨hf.1⟩).1⟩, fun hf ↦ ⟨(hCriterion.2 ⟨hf.1⟩).1⟩⟩

end SplitUniverseQuillen.ObjectPresentation

namespace SimplicialModelCat

/-- Place the objects of a simplicial model category in a larger universe, keeping its simplicial
Homs and pulling back its three model classes. -/
def liftObjects (X : SimplicialModelCat.{u, v}) : SimplicialModelCat.{u, max v a} where
  carrier := Objects.{a} X.carrier
  model := SplitUniverseQuillen.ObjectPresentation.model X.carrier
  isSimplicial := isSimplicialModelCategory_objects X.isSimplicial

/-- The bifibrant nerve of the object lift is the degreewise lift of the original bifibrant nerve. -/
def liftObjectsBifibrantNerveIso (X : SimplicialModelCat.{u, v}) :
    (SSet.uliftFunctor.{max u v a, max u v}).obj X.bifibrantNerve ≅
      (liftObjects.{u, v, a} X).bifibrantNerve :=
  endpointIso X.carrier

set_option backward.isDefEq.respectTransparency false in
/-- The object lifts of a simplicial Quillen equivalence form a step of a bundled chain. -/
theorem isQuillenEquivalentTo_liftObjects
    {X : SimplicialModelCat.{u, v}} {Y : SimplicialModelCat.{u, w}}
    {F : EnrichedFunctor V X.carrier Y.carrier} {G : EnrichedFunctor V Y.carrier X.carrier}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
    (A : Adjunction F G) (hq : q.leftDerived.IsEquivalence) :
    (liftObjects.{u, v, max v w a} X).IsQuillenEquivalentTo (liftObjects.{u, w, max v w a} Y) := by
  let A' := A.present.{u, v, w, a}
  exact ⟨map F, map G, ordinaryAdjunction adj, quillen q, ⟨A'.counit, A'.isIso_mate⟩,
    isEquivalence_leftDerived_quillen q hq⟩

/-- A chain on the presented models induces an equivalence between the original bifibrant nerves
after placing both in the chain universe. -/
theorem exists_categoricalEquivalence_of_liftObjects_isJoinedTo
    {X : SimplicialModelCat.{u, v}} {Y : SimplicialModelCat.{u, w}}
    (h : (liftObjects.{u, v, max v w a} X).IsJoinedTo (liftObjects.{u, w, max v w a} Y)) :
    ∃ f : (SSet.uliftFunctor.{max u v w a, max u v}).obj X.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max u v w a, max u w}).obj Y.bifibrantNerve,
      categoricalEquivalences f := by
  obtain ⟨f, hf⟩ := h.exists_categoricalEquivalence
  let i := liftObjectsBifibrantNerveIso.{u, v, max v w a} X
  let j := liftObjectsBifibrantNerveIso.{u, w, max v w a} Y
  exact ⟨(i.hom ≫ f) ≫ j.inv, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf)
    (categoricalEquivalences.of_isIso _)⟩

end SimplicialModelCat
end HigherToposTheory
