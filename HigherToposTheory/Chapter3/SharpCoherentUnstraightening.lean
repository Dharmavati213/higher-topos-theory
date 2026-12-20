module

public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
public import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Marked coherent unstraightening on fully marked diagrams

For the actual marked straightening of HTT Definition 3.2.1.2, the right-adjoint
correspondence of Corollary 3.2.1.5 on pointwise fully marked diagrams
is represented by fully marking the ordinary coherent unstraightening
(April 2017, printed pp. 171–172, [PDF pp. 189–190](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=189)).
For pointwise Kan diagrams this is precisely the marking by Cartesian edges.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

namespace MarkedSimplicialPresheafDiagram

/-- Give each original enriched presheaf value its maximal marking. -/
def sharp : SimplicialPresheafDiagram B ⥤ MarkedSimplicialPresheafDiagram B where
  obj F :=
    { diagram := F
      marked _ := Set.univ
      const_mem _ _ := trivial
      action_mem := by intros; trivial }
  map a := ⟨a, fun _ _ _ ↦ trivial⟩

/-- Marked maps into a pointwise fully marked diagram are exactly the original transformations. -/
def sharpAdjunction : forget (B := B) ⊣ sharp :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun a := ⟨a, fun _ _ _ ↦ trivial⟩
          invFun a := a.hom
          left_inv _ := rfl
          right_inv _ := Hom.ext rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := Hom.ext rfl }

end MarkedSimplicialPresheafDiagram

/-- The right adjoint after composing marked straightening with forgetting the output marks. -/
@[expose] def sharpCoherentUnstraightening (φ : coherentRealization.obj S ⟶ B) :
    SimplicialPresheafDiagram B ⥤ MarkedSSetOver S :=
  coherentUnstraighteningFunctor φ ⋙ MarkedSSet.sharpOver S

/-- The adjunction for the underlying output of the actual marked straightening. -/
def sharpCoherentUnstraighteningAdjunction (φ : coherentRealization.obj S ⟶ B) :
    coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.forget ⊣
      sharpCoherentUnstraightening φ :=
  ((MarkedSSet.sharpOverAdjunction S).comp (coherentStraighteningAdjunction φ)).ofNatIsoLeft
    (eqToIso (coherentMarkedStraighteningFunctor_forget φ).symm)

/-- The actual marked straightening and the fully marked ordinary unstraightening
give the right-adjoint correspondence for each pointwise fully marked target. -/
def sharpCoherentUnstraighteningHomEquiv (φ : coherentRealization.obj S ⟶ B)
    (X : MarkedSSetOver S) (F : SimplicialPresheafDiagram B) :
    ((coherentMarkedStraighteningFunctor φ).obj X ⟶ MarkedSimplicialPresheafDiagram.sharp.obj F) ≃
      (X ⟶ (sharpCoherentUnstraightening φ).obj F) :=
  ((MarkedSimplicialPresheafDiagram.sharpAdjunction (B := B)).homEquiv _ _).symm.trans
    ((sharpCoherentUnstraighteningAdjunction φ).homEquiv X F)

theorem sharpCoherentUnstraighteningHomEquiv_naturality_left
    (φ : coherentRealization.obj S ⟶ B) {X Y : MarkedSSetOver S} (a : X ⟶ Y)
    {F : SimplicialPresheafDiagram B}
    (f : (coherentMarkedStraighteningFunctor φ).obj Y ⟶ MarkedSimplicialPresheafDiagram.sharp.obj F) :
    sharpCoherentUnstraighteningHomEquiv φ X F ((coherentMarkedStraighteningFunctor φ).map a ≫ f) =
      a ≫ sharpCoherentUnstraighteningHomEquiv φ Y F f := by
  simp only [sharpCoherentUnstraighteningHomEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left_symm, ← Functor.comp_map,
    Adjunction.homEquiv_naturality_left]

theorem sharpCoherentUnstraighteningHomEquiv_naturality_right
    (φ : coherentRealization.obj S ⟶ B) {X : MarkedSSetOver S}
    {F G : SimplicialPresheafDiagram B} (b : F ⟶ G)
    (f : (coherentMarkedStraighteningFunctor φ).obj X ⟶ MarkedSimplicialPresheafDiagram.sharp.obj F) :
    sharpCoherentUnstraighteningHomEquiv φ X G (f ≫ MarkedSimplicialPresheafDiagram.sharp.map b) =
      sharpCoherentUnstraighteningHomEquiv φ X F f ≫ (sharpCoherentUnstraightening φ).map b := by
  simp only [sharpCoherentUnstraighteningHomEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right]

/-- Any right adjoint to the actual marked straightening restricts naturally to this
fully marked unstraightening. -/
def sharpCoherentUnstraighteningIso (φ : coherentRealization.obj S ⟶ B)
    {R : MarkedSimplicialPresheafDiagram B ⥤ MarkedSSetOver S}
    (adj : coherentMarkedStraighteningFunctor φ ⊣ R) :
    MarkedSimplicialPresheafDiagram.sharp ⋙ R ≅ sharpCoherentUnstraightening φ :=
  Adjunction.rightAdjointUniq (adj.comp MarkedSimplicialPresheafDiagram.sharpAdjunction)
    (sharpCoherentUnstraighteningAdjunction φ)

namespace MarkedSSet

/-- Maximal marking of a right fibration is its natural Cartesian marking. -/
def sharpOverIsoNatural {P : Over S} (h : IsRightFibration P.hom) :
    (sharpOver S).obj P ≅ MarkedSSetOver.mk
      (natural P.hom ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge P.hom).1 h).1)
      P.hom := by
  let hP := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge P.hom).1 h
  let e : (sharp.obj P.left) ≅ natural P.hom hP.1 :=
    { hom := ⟨𝟙 _, fun {f} _ ↦ by
        apply (mem_natural_marked_iff hP.1 _).2
        change IsCartesianEdge P.hom (f ≫ 𝟙 P.left)
        simpa only [Category.comp_id] using hP.2 f⟩
      inv := ⟨𝟙 _, fun _ ↦ trivial⟩
      hom_inv_id := hom_ext (Category.id_comp _)
      inv_hom_id := hom_ext (Category.id_comp _) }
  exact Over.isoMk e (hom_ext (Category.id_comp _))

end MarkedSSet

/-- With Kan values, every edge of the actual coherent unstraightening is Cartesian,
so maximal marking has exactly the natural Cartesian marking. -/
def sharpCoherentUnstraighteningIsoNatural (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B) [∀ b : B, (F.presheaf.value b).KanComplex] :=
  MarkedSSet.sharpOverIsoNatural (coherentUnstraighteningFunctor_isRightFibration φ F)

/-- Pointwise Kan diagrams give Cartesian fibrant marked unstraightenings. -/
theorem sharpCoherentUnstraightening_isCartesianFibrant (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B) [∀ b : B, (F.presheaf.value b).KanComplex] :
    MarkedSSet.IsCartesianFibrant ((sharpCoherentUnstraightening φ).obj F) :=
  (MarkedSSet.isCartesianFibrant_natural _ _).of_iso (sharpCoherentUnstraighteningIsoNatural φ F)

end

end HigherToposTheory
