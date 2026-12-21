module

import HigherToposTheory.Chapter4.NativeLimitSpaceSections
import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev TwoPoints := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev projection : interval ⨯ TwoPoints.obj ⟶ interval := prod.fst

private theorem projection_left : leftFibrations projection :=
  leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' interval TwoPoints.obj).flip
    ((leftFibrations_terminal_iff_kanComplex _).2 TwoPoints.property)

-- The original projection has two sections, the constant true and false families.
private def sectionVertex (b : Bool) : (Δ[0] : SSet.{0}) ⟶ sectionSpace projection (𝟙 interval) :=
  (sectionSpaceHomEquiv projection (𝟙 interval) Δ[0]).symm
    ⟨prod.lift (CartesianMonoidalCategory.fst interval Δ[0]) (SSet.const b), by simp [projection]⟩

example : sectionVertex false ≠ sectionVertex true := by
  intro h
  have h' := congrArg (fun s ↦ (sectionSpaceHomEquiv projection (𝟙 interval) Δ[0] s).val ≫
    (prod.snd : interval ⨯ TwoPoints.obj ⟶ TwoPoints.obj)) h
  have hc : (SSet.const false : interval ⊗ Δ[0] ⟶ TwoPoints.obj) = SSet.const true := by
    simpa [sectionVertex] using h'
  let z : (interval ⊗ (Δ[0] : SSet.{0})) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0⟩
  exact Bool.false_ne_true (congrArg (fun f ↦ f.app _ z) hc)

example :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj interval) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app _ ≫ q = smallLeftFibrationDiagram projection ∧ IsLimitDiagram q ∧
        Nonempty (limitConeApexKan q ≅ diagramSectionKanObject projection projection_left (𝟙 interval)) :=
  exists_nativeLimitSpaceSectionsIso projection projection_left (smallLeftFibrationDiagram projection)
    (smallLeftFibration_classification projection projection_left)

private abbrev J := (Δ[1] : SSet.{1})
private instance : FunctorToTypes.Small.{0} J := fun d ↦
  Small.mk' (((uliftStdIso.{0,1} ⦋1⦌).app d).symm.toEquiv.trans Equiv.ulift)

private def collapse : TwoPoints ⟶ onePointSpace.{0} :=
  ObjectProperty.homMk (SSet.const PUnit.unit)

private def collapseEdge : Edge (spaces.ofKan TwoPoints) (spaces.ofKan onePointSpace.{0}) :=
  Edge.mk (ordinaryChainSimplex (ComposableArrows.mk₁ collapse))
    (spaces.vertexEquiv.injective (by rfl)) (spaces.vertexEquiv.injective (by rfl))

private abbrev constantDiagram : spaces.{0} ⟶ (ihom J).obj spaces.{0} :=
  curry (CartesianMonoidalCategory.snd J spaces)

private def collapseMap :
    SSet.HomotopyCategory.mk (constantDiagram.app _ (spaces.ofKan TwoPoints)) ⟶
      SSet.HomotopyCategory.mk (constantDiagram.app _ (spaces.ofKan onePointSpace.{0})) :=
  SSet.HomotopyCategory.homMk (collapseEdge.map constantDiagram)

-- Compare the map of native section models with the apex map for the collapse.
example :
    kanHomotopyUniverseLift.{0,1}.map ((nativeSpaceLimitFunctor J).map collapseMap) ≫
        (nativeSpaceLimitFunctorIso J).hom.app _ =
      (nativeSpaceLimitFunctorIso J).hom.app _ ≫ (liftedLimitFunctor J).map collapseMap :=
  (nativeSpaceLimitFunctorIso J).hom.naturality collapseMap


-- The original base is the interval, and the total spaces use opposite product orders.
-- Relabeling after exchanging the factors gives two actual over-maps.
namespace MovingOriginalSections

universe u v w

open KanHomotopyCategory

abbrev B := (Δ[1] : SSet.{u})
abbrev D := (SimplicialObject.const (Type u)).obj (ULift.{u} Bool)
abbrev p : B.{u} ⨯ D.{u} ⟶ B.{u} := prod.fst
abbrev q : D.{u} ⨯ B.{u} ⟶ B.{u} := prod.snd

theorem hp : leftFibrations p.{u} :=
  leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' B.{u} D.{u}).flip
    ((leftFibrations_terminal_iff_kanComplex _).2 (KanCat.of D.{u}).property)

theorem hq : leftFibrations q.{u} :=
  leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' D.{u} B.{u})
    ((leftFibrations_terminal_iff_kanComplex _).2 (KanCat.of D.{u}).property)

abbrev label (b : Bool) : D.{u} ≅ D.{u} :=
  let changeLabel (a : ULift.{u} Bool) : ULift.{u} Bool := ⟨if b then !a.down else a.down⟩
  have hinv : Function.Involutive changeLabel := by
    rintro ⟨a⟩
    cases b <;> cases a <;> rfl
  (SimplicialObject.const (Type u)).mapIso
    (Equiv.toIso ⟨changeLabel, changeLabel, hinv, hinv⟩)

def recolorIso (b : Bool) : B.{u} ⨯ D.{u} ≅ D.{u} ⨯ B.{u} :=
  prod.braiding _ _ ≪≫ prod.mapIso (label b) (Iso.refl _)

abbrev recolor (b : Bool) := (recolorIso.{u} b).hom

theorem recolor_over (b : Bool) : recolor.{u} b ≫ q = p := by
  simp [recolor, recolorIso]

def post (b : Bool) : sectionSpace p.{u} (𝟙 _) ⟶ sectionSpace q.{u} (𝟙 _) :=
  sectionSpacePostcompose p q (recolor b) (recolor_over b) (𝟙 B)

def originalSection : (Δ[0] : SSet.{u}) ⟶ sectionSpace p.{u} (𝟙 B) :=
  (sectionSpaceHomEquiv p (𝟙 B) Δ[0]).symm
    ⟨prod.lift (CartesianMonoidalCategory.fst B Δ[0]) (SSet.const (ULift.up false)),
      by simp⟩

theorem originalLabel (b : Bool) :
    (sectionSpaceHomEquiv q.{u} (𝟙 B) Δ[0] (originalSection ≫ post b)).val ≫
        (prod.fst : D.{u} ⨯ B.{u} ⟶ D.{u}) =
      SSet.const (ULift.up b) := by
  rw [post, sectionSpaceHomEquiv_comp_postcompose, Category.assoc]
  rw [show recolor b ≫ (prod.fst : D.{u} ⨯ B.{u} ⟶ D.{u}) =
      (prod.snd : B.{u} ⨯ D.{u} ⟶ D.{u}) ≫ (label b).hom by simp [recolor, recolorIso],
    ← Category.assoc, originalSection, Equiv.apply_symm_apply]
  change (prod.lift _ _ ≫ prod.snd) ≫ (label b).hom = _
  rw [prod.lift_snd, SSet.const_comp]
  cases b <;> rfl

theorem post_false_ne_true : post.{u} false ≠ post.{u} true := by
  intro he
  have h₀ := originalLabel.{u} false
  rw [he, originalLabel] at h₀
  let z : (B.{u} ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0⟩
  exact Bool.false_ne_true (congrArg (fun f ↦ (f.app _ z).down) h₀).symm

def readLabel : sectionSpace q.{u} (𝟙 B) ⟶ D.{u} :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    (sectionSpaceHomEquiv q (𝟙 B) _ (𝟙 _)).val ≫ prod.fst

theorem readLabel_original (b : Bool) :
    originalSection.{u} ≫ post b ≫ readLabel = SSet.const (ULift.up b) := by
  let s := originalSection.{u} ≫ post b
  have h : (sectionSpaceHomEquiv q.{u} (𝟙 B) Δ[0] s).val =
      B ◁ s ≫ (sectionSpaceHomEquiv q (𝟙 B) _ (𝟙 _)).val := by
    simpa only [Category.comp_id] using
      sectionSpaceHomEquiv_comp_parameter q.{u} (𝟙 B) (𝟙 (sectionSpace q (𝟙 B))) s
  have h' := originalLabel.{u} b
  change (sectionSpaceHomEquiv q (𝟙 B) Δ[0] s).val ≫ _ = _ at h'
  let atVertex {A : SSet.{u}} : A ⟶ B ⊗ A :=
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have he : s ≫ atVertex = atVertex ≫ B ◁ s := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [atVertex, SSet.comp_const]
  change s ≫ atVertex ≫ _ ≫ _ = _
  rw [← Category.assoc s, he, Category.assoc, ← Category.assoc (B ◁ s), ← h,
    h', SSet.comp_const]

theorem post_classes_distinct :
    classOf (X := diagramSectionKanObject p.{u} hp (𝟙 B))
      (Y := diagramSectionKanObject q hq (𝟙 B)) (post false) ≠ classOf (post true) := by
  intro hs
  obtain ⟨H⟩ := (classOf_eq_iff_homotopy _ _).1 hs
  let t := H.toSimplicialObjectHomotopy
  have d₀ := t.h_zero_comp_δ_zero 0
  have d₁ := t.h_last_comp_δ_last 0
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₀ := congrArg (fun f ↦ (f.app (op ⦋0⦌) z).down) (readLabel_original.{u} false)
  have h₁ := congrArg (fun f ↦ (f.app (op ⦋0⦌) z).down) (readLabel_original.{u} true)
  let x := originalSection.{u}.app (op ⦋0⦌) z
  have hf : (readLabel.{u}.app (op ⦋0⦌) ((post false).app (op ⦋0⦌) x)).down = false := h₀
  have ht : (readLabel.{u}.app (op ⦋0⦌) ((post true).app (op ⦋0⦌) x)).down = true := h₁
  have he (i : Fin 2) (y : (sectionSpace q.{u} (𝟙 B)) _⦋1⦌) :
      readLabel.{u}.app (op ⦋0⦌) ((sectionSpace q (𝟙 B)).δ i y) =
        readLabel.{u}.app (op ⦋1⦌) y := by
    have h' := congrArg (fun m ↦ m y) (readLabel.{u}.naturality (SimplexCategory.δ i).op)
    exact h'
  rw [← congrArg (fun m ↦ m x) d₁, Fin.last_zero] at hf
  rw [← congrArg (fun m ↦ m x) d₀] at ht
  change (readLabel.{u}.app (op ⦋0⦌) ((sectionSpace q (𝟙 B)).δ _ (t.h 0 x))).down = false at hf
  change (readLabel.{u}.app (op ⦋0⦌) ((sectionSpace q (𝟙 B)).δ _ (t.h 0 x))).down = true at ht
  rw [he] at hf ht
  exact Bool.false_ne_true (hf.symm.trans ht)

abbrev raise := SSet.uliftFunctor.{v,u}
abbrev raisePost (b : Bool) :
    sectionSpace (raise.{u,v}.map p) (raise.{u,v}.map (𝟙 B)) ⟶
    sectionSpace (raise.{u,v}.map q) (raise.{u,v}.map (𝟙 B)) :=
  sectionSpacePostcompose (raise.{u,v}.map p) (raise.{u,v}.map q)
    (raise.{u,v}.map (recolor b)) (by rw [← Functor.map_comp, recolor_over])
    (raise.{u,v}.map (𝟙 B))

theorem raised_post_false_ne_true : raisePost.{u,v} false ≠ raisePost.{u,v} true := by
  intro he
  have h₀ := uliftClassifiedSectionIso_postcompose.{u,v} p q (recolor false) (recolor_over false) (𝟙 B)
  have h₁ := uliftClassifiedSectionIso_postcompose.{u,v} p q (recolor true) (recolor_over true) (𝟙 B)
  have h : raise.{u,v}.map (post false) ≫ (uliftClassifiedSectionIso.{u,v} q (𝟙 B)).hom =
      raise.{u,v}.map (post true) ≫ (uliftClassifiedSectionIso.{u,v} q (𝟙 B)).hom :=
    by
      change _ = _ ≫ raisePost.{u,v} false at h₀
      change _ = _ ≫ raisePost.{u,v} true at h₁
      exact h₀.trans ((congrArg (fun m ↦ (uliftClassifiedSectionIso.{u,v} p (𝟙 B)).hom ≫ m) he).trans h₁.symm)
  exact post_false_ne_true.{u} (fullyFaithfulSSetULift.map_injective ((cancel_mono _).1 h))

-- Use two independent target levels, with the original projections in the same universe.
example : raisePost.{u,v} false ≠ raisePost.{u,v} true ∧
    raisePost.{u,w} false ≠ raisePost.{u,w} true :=
  ⟨raised_post_false_ne_true.{u,v}, raised_post_false_ne_true.{u,w}⟩


abbrev J := (SSet.uliftFunctor.{u+1,u}).obj B.{u}
local instance : FunctorToTypes.Small.{u} J.{u} :=
  fun d ↦ Small.mk' (Equiv.ulift : ULift.{u+1} (B.{u}.obj d) ≃ B.{u}.obj d)

abbrev classifier := smallLeftFibrationDiagram p.{u}
abbrev x := diagramHomotopyObject classifier.{u}

def sourceComparison : ClassifiedSectionComparison p.{u} hp x :=
  classifiedSectionComparisonOfPullback hp classifier
    (smallLeftFibration_classification p hp |>.nonempty_sectionIso (𝟙 J)).some

-- Keep the original source, target and comparison fixed. A single diagram arrow
-- cannot make both relabelings compatible, even after passage to homotopy classes.
theorem not_both_compatible {y : SpacesDiagramHomotopyCategory J.{u}}
    (target : ClassifiedSectionComparison q.{u} hq y) (a : x ⟶ y)
    (hfalse : ClassifiedSectionMapCompatible hp hq sourceComparison target (recolor false)
      (recolor_over false) a)
    (htrue : ClassifiedSectionMapCompatible hp hq sourceComparison target (recolor true)
      (recolor_over true) a) : False := by
  have hf := nativeLimitSectionComparison_naturality hp hq sourceComparison target
    (recolor false) (recolor_over false) a hfalse
  have ht := nativeLimitSectionComparison_naturality hp hq sourceComparison target
    (recolor true) (recolor_over true) a htrue
  exact post_classes_distinct ((cancel_epi (nativeLimitSectionComparison hp sourceComparison).hom).1
    (hf.symm.trans ht))

-- When the target uses the classifier transported along the actual over-isomorphism,
-- the diagram arrow is the identity and compatibility is witnessed for each label.
private def movedSections (b : Bool) : liftedOriginalSectionKan p.{u} hp ≅ liftedOriginalSectionKan q hq := by
  let L := SSet.uliftFunctor.{u+1,u}
  let i := L.mapIso (recolorIso.{u} b)
  let r := L.map p
  let r' := L.map q
  have hi : i.hom ≫ r' = r := by
    change L.map (recolor b) ≫ L.map q = L.map p
    rw [← Functor.map_comp, recolor_over]
  have hj : i.inv ≫ r = r' := by rw [← hi, Iso.inv_hom_id_assoc]
  let j : sectionSpace r (𝟙 J) ≅ sectionSpace r' (𝟙 J) :=
    { hom := sectionSpacePostcompose r r' i.hom hi (𝟙 J)
      inv := sectionSpacePostcompose r' r i.inv hj (𝟙 J)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [sectionSpacePostcompose, Category.assoc, ← Functor.map_comp]
        · simp [sectionSpacePostcompose]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [sectionSpacePostcompose, Category.assoc, ← Functor.map_comp]
        · simp [sectionSpacePostcompose] }
  let A := liftedOriginalSectionKan p.{u} hp
  let A' := liftedOriginalSectionKan q.{u} hq
  exact
    { hom := classOf j.hom
      inv := classOf j.inv
      hom_inv_id := (classOf_comp (X := A) (Y := A') (Z := A) j.hom j.inv).symm.trans
        ((congrArg (classOf (X := A) (Y := A)) j.hom_inv_id).trans (classOf_id A))
      inv_hom_id := (classOf_comp (X := A') (Y := A) (Z := A') j.inv j.hom).symm.trans
        ((congrArg (classOf (X := A') (Y := A')) j.inv_hom_id).trans (classOf_id A')) }

private def targetComparison (b : Bool) : ClassifiedSectionComparison q.{u} hq x :=
  (movedSections b).symm ≪≫ sourceComparison

private theorem compatible (b : Bool) :
    ClassifiedSectionMapCompatible hp hq sourceComparison (targetComparison b)
      (recolor b) (recolor_over b) (𝟙 x) := by
  have h : (movedSections b).hom = liftedOriginalSectionMap hp hq (recolor b) (recolor_over b) := rfl
  unfold ClassifiedSectionMapCompatible
  rw [← h]
  simp [targetComparison]

-- Any actual chosen cone map over this arrow gives the indicated square for
-- the literal section maps; the upper and lower labels above remain distinct.
theorem apex_square (b : Bool) (k : chosenLimitingCone x.{u} ⟶ chosenLimitingCone x.{u})
    (hk : (limitingConeBaseDiagramFunctor J).map k =
      eqToHom (chosenLimitingCone_base x) ≫ 𝟙 x ≫ eqToHom (chosenLimitingCone_base x).symm) :
    kanHomotopyUniverseLift.{u,u+1}.map
      (classOf (X := diagramSectionKanObject p hp (𝟙 B))
        (Y := diagramSectionKanObject q hq (𝟙 B)) (post b)) ≫
          (classifiedSectionsChosenLimitIso hq (targetComparison b)).hom =
      (classifiedSectionsChosenLimitIso hp sourceComparison).hom ≫ (limitingApexSpaceFunctor J).map k :=
  classifiedSectionsChosenLimitIso_naturality hp hq sourceComparison (targetComparison b)
    (recolor b) (recolor_over b) (𝟙 x) (compatible b) k hk

end MovingOriginalSections
