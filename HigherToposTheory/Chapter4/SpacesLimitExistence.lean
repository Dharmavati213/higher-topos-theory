module

public import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
public import HigherToposTheory.Chapter4.PointedSectionSpaces
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.FiniteColimits
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Limits of small diagrams of spaces

A Kan model of the pointed section space supplies a universal family of
points. The comparison of a point undercategory with the fibrewise
cotensor turns this family into a cone. Its evaluation on the identity
at the apex and on the base are homotopy equivalences, so the actual
pointed section restriction detects that this cone is a limit.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev withPoint (A : SSet.{u}) : A ⟶ A ⊗ Δ[0] :=
  lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A)

private def sectionPoint {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (f : B ⟶ E) (hf : f ≫ p = b) : Δ[0] ⟶ sectionSpace p b :=
  (sectionSpaceHomEquiv p b Δ[0]).symm ⟨fst B Δ[0] ≫ f, by rw [Category.assoc, hf]⟩

private theorem sectionPoint_val {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (f : B ⟶ E) (hf : f ≫ p = b) :
    (sectionSpaceHomEquiv p b Δ[0] (sectionPoint p b f hf)).val = fst B Δ[0] ≫ f := by
  rw [sectionPoint, Equiv.apply_symm_apply]

private theorem sectionPoint_surjective {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (z : Δ[0] ⟶ sectionSpace p b) : ∃ f : B ⟶ E, ∃ hf : f ≫ p = b, sectionPoint p b f hf = z := by
  let t := sectionSpaceHomEquiv p b Δ[0] z
  let f := withPoint B ≫ t.val
  have hf : f ≫ p = b := by
    rw [Category.assoc, t.property, lift_fst_assoc, Category.id_comp]
  refine ⟨f, hf, (sectionSpaceHomEquiv p b Δ[0]).injective (Subtype.ext ?_)⟩
  rw [sectionPoint_val, ← Category.assoc]
  have h : fst B Δ[0] ≫ withPoint B = 𝟙 (B ⊗ (Δ[0] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, Category.id_comp]

private theorem sectionPoint_postcompose {E F S B : SSet.{u}} (p : E ⟶ S) (p' : F ⟶ S)
    (b : B ⟶ S) (j : E ⟶ F) (hj : j ≫ p' = p) (f : B ⟶ E) (hf : f ≫ p = b) :
    sectionPoint p b f hf ≫ sectionSpacePostcompose p p' j hj b =
      sectionPoint p' b (f ≫ j) (by rw [Category.assoc, hj, hf]) := by
  apply (sectionSpaceHomEquiv p' b Δ[0]).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose, sectionPoint_val, sectionPoint_val, Category.assoc]

private theorem sectionPoint_congr {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    {f g : B ⟶ E} (h : f = g) (hf : f ≫ p = b) (hg : g ≫ p = b) :
    sectionPoint p b f hf = sectionPoint p b g hg := by
  subst g
  rfl

private theorem sectionPoint_restriction {E S B D : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (i : D ⟶ B) (f : B ⟶ E) (hf : f ≫ p = b) :
    sectionPoint p b f hf ≫ sectionSpaceRestriction i p b =
      sectionPoint p (i ≫ b) (i ≫ f) (by rw [Category.assoc, hf]) := by
  apply (sectionSpaceHomEquiv p (i ≫ b) Δ[0]).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_restriction, sectionPoint_val, sectionPoint_val, whiskerRight_fst_assoc]

private def cotensorPointFamily {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    (s : Δ[0] ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) : A ⟶ sectionSpace p b :=
  withPoint A ≫ uncurry (s ≫ (leftFibrationCotensorSectionsIso p b A).hom)

private def cotensorPointOfFamily {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    (g : A ⟶ sectionSpace p b) : Δ[0] ⟶ sectionSpace (leftFibrationCotensorProjection p A) b :=
  curry (fst A Δ[0] ≫ g) ≫ (leftFibrationCotensorSectionsIso p b A).inv

private theorem cotensorPointFamily_of_family {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    (g : A ⟶ sectionSpace p b) : cotensorPointFamily p b A (cotensorPointOfFamily p b A g) = g := by
  rw [cotensorPointFamily, cotensorPointOfFamily, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

private theorem cotensorPointFamily_restriction {E S B D : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    (i : D ⟶ B) (s : Δ[0] ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    cotensorPointFamily p b A s ≫ sectionSpaceRestriction i p b =
      cotensorPointFamily p (i ≫ b) A (s ≫ sectionSpaceRestriction i (leftFibrationCotensorProjection p A) b) := by
  rw [cotensorPointFamily, cotensorPointFamily, Category.assoc, ← uncurry_natural_right, Category.assoc, Category.assoc,
    leftFibrationCotensorSectionsIso_restriction]

set_option backward.isDefEq.respectTransparency false in
private theorem cotensorPointFamily_homotopy {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    {s t : Δ[0] ⟶ sectionSpace (leftFibrationCotensorProjection p A) b} (H : SSet.Homotopy s t) :
    Nonempty (SSet.Homotopy (cotensorPointFamily p b A s) (cotensorPointFamily p b A t)) := by
  let e := (leftFibrationCotensorSectionsIso p b A).hom
  let k : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have he (i : Fin 2) :
      lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ (A ◁ k) =
        withPoint A ≫ (A ◁ lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) := by
    rfl
  refine ⟨simplicialHomotopyOfCylinder ((A ◁ k) ≫ uncurry (H.h ≫ e)) ?_ ?_⟩
  · change (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ _ ≫ _) = _
    rw [← Category.assoc, he 0, Category.assoc, ← uncurry_natural_left, ← Category.assoc]
    have h₀ : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H.h = s := H.h₀
    rw [h₀]
    rfl
  · change (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ _ ≫ _) = _
    rw [← Category.assoc, he 1, Category.assoc, ← uncurry_natural_left, ← Category.assoc]
    have h₁ : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H.h = t := H.h₁
    rw [h₁]
    rfl

private abbrev lifted (A : KanCat.{u}) := (SSet.uliftFunctor.{u + 1, u}).obj A.obj
private abbrev pointTarget := fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{u})
private abbrev atSpace (A : KanCat.{u}) : Δ[0] ⟶ spaces.{u} := SSet.const (spaces.ofKan A)
private abbrev fixedSource (A : KanCat.{u}) := fixedSourceArrows (spaces.ofKan A)
private abbrev joinSource (A : KanCat.{u}) := simplicialUndercategory (atSpace A)
private abbrev joinTarget (A : KanCat.{u}) := simplicialUndercategoryProjection (atSpace A)
private abbrev toFixed (A : KanCat.{u}) : joinSource A ⟶ fixedSource A :=
  undercategoryToFixedSource (rfl : atSpace A = SSet.const (spaces.ofKan A))

private abbrev sharedId (A : KanCat.{u}) : Δ[0] ⟶ joinExtensions (atSpace A) :=
  SSet.const (pointUndercategoryIdentity (spaces.ofKan A))

private def joinId (A : KanCat.{u}) : Δ[0] ⟶ joinSource A :=
  sharedId A ≫ (simplicialUndercategoryIsoShared (atSpace A)).inv

private theorem joinId_comp_shared (A : KanCat.{u}) :
    joinId A ≫ (simplicialUndercategoryIsoShared (atSpace A)).hom = sharedId A := by
  rw [joinId, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem joinId_over (A : KanCat.{u}) : joinId A ≫ joinTarget A = atSpace A := by
  change joinId A ≫ simplicialUndercategoryProjection (atSpace A) = _
  rw [← simplicialUndercategoryIsoShared_projection, ← Category.assoc, joinId_comp_shared]
  exact pointUndercategoryIdentity_comp_projection _

private theorem joinId_initial (A : KanCat.{u}) : IsInitial (joinSource A) (SSet.yonedaEquiv (joinId A)) := by
  have hx := IsFinal.map_iso (isInitial_pointUndercategoryIdentity (spaces.ofKan A))
    (SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared (atSpace A)).symm)
  rw [joinId, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact hx

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSourceId_cylinder (A : KanCat.{u}) :
    (fixedSourceArrowsHomEquiv (spaces.ofKan A) (joinId A ≫ toFixed A)).val =
      SSet.const (spaces.ofKan A) := by
  have h : joinId A ≫ toFixed A = sharedId A ≫ pointUndercategoryToFixedSourceArrows (spaces.ofKan A) := by
    change joinId A ≫ ((simplicialUndercategoryIsoShared (atSpace A)).hom ≫
      pointUndercategoryToFixedSourceArrows (spaces.ofKan A)) = _
    rw [← Category.assoc, joinId_comp_shared]
  rw [h, pointUndercategoryToFixedSourceArrows_computation]
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u + 1})).homEquiv (Δ[0] : SSet.{u + 1})
    (Under.mk (SSet.const (spaces.ofKan A)))
  have he := simplicialJoinUnderLeft_homEquiv_app_right (e.symm (sharedId A)) (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
  change ((e (e.symm (sharedId A))).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))).right = _ at he
  rw [show e (e.symm (sharedId A)) = sharedId A from e.apply_symm_apply _,
    Equiv.symm_apply_apply, ← prod_id] at he
  rw [LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id
    ((Δ[0] : SSet.{u + 1}), (Δ[0] : SSet.{u + 1})), Category.id_comp] at he
  have hv := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u + 1})) (sharedId A)
  rw [Category.id_comp] at hv
  change SSet.yonedaEquiv (SSet.const (pointUndercategoryIdentity (spaces.ofKan A))) = _ at hv
  rw [SSet.yonedaEquiv_const] at hv
  have he' := (congrArg (fun v : (joinExtensions (atSpace A)) _⦋0⦌ ↦ v.right) hv).trans he
  change cylinderToPrefixPointJoin 0 ≫ (e.symm (sharedId A)).right = _
  rw [← he', pointUndercategoryIdentity_right, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem extend_joinId {K : SSet.{u + 1}} (A : KanCat.{u}) (s : K ⟶ joinSource A) :
    ∃ Q : simplicialLeftCone K ⟶ joinSource A, simplicialLeftConeDiagram.app K ≫ Q = s ∧
      simplicialLeftConePoint.app K ≫ Q = joinId A := by
  let x := SSet.yonedaEquiv (joinId A)
  have hx : IsInitial (joinSource A) x := joinId_initial A
  let p := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ joinSource A)
  have hp : (monomorphisms SSet.{u + 1}).rlp p := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 hx
  let j : (⊥_ SSet.{u + 1}) ⟶ K := initial.to K
  let sq : CommSq (initial.to _) j p s := ⟨initial.hom_ext _ _⟩
  obtain ⟨r⟩ := ((hp j inferInstance).sq_hasLift sq).exists_lift
  let Q := simplicialUndercategoryHomEquiv (SSet.const x) K r.l
  refine ⟨Q.val, (simplicialUndercategoryProjection_homEquiv _ r.l).symm.trans r.fac_right, ?_⟩
  exact Q.property.trans ((SSet.yonedaEquiv_symm_zero x).symm.trans (Equiv.symm_apply_apply _ _))

private abbrev cotensor (A : KanCat.{u}) := leftFibrationCotensor pointTarget (lifted A)
private abbrev cotensorπ (A : KanCat.{u}) := leftFibrationCotensorProjection pointTarget (lifted A)

private def joinCotensor (A : KanCat.{u}) : Over.mk (joinTarget A) ⟶ Over.mk (cotensorπ A) :=
  (Over.homMk (toFixed A) (undercategoryToFixedSource_projection rfl) :
    Over.mk (joinTarget A) ⟶ Over.mk (fixedSourceArrowsTarget (spaces.ofKan A))) ≫
      fixedSourceCotensorComparison A

private theorem joinCotensor_section_lift {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) (A : KanCat.{u})
    (z : Δ[0] ⟶ sectionSpace (cotensorπ A) b) :
    ∃ s : K ⟶ joinSource A, ∃ hs : s ≫ joinTarget A = b,
      Nonempty (SSet.Homotopy (sectionPoint (cotensorπ A) b (s ≫ (joinCotensor A).left)
        (by rw [Category.assoc, show (joinCotensor A).left ≫ cotensorπ A = joinTarget A from (joinCotensor A).w, hs])) z) := by
  let f : Over.mk (joinTarget A) ⟶ Over.mk (fixedSourceArrowsTarget (spaces.ofKan A)) :=
    Over.homMk (toFixed A) (undercategoryToFixedSource_projection rfl)
  let j := fixedSourceCotensorComparison A
  let v := sectionSpacePostcompose (joinTarget A) (fixedSourceArrowsTarget (spaces.ofKan A)) f.left f.w b
  let w := sectionSpacePostcompose (fixedSourceArrowsTarget (spaces.ofKan A)) (cotensorπ A) j.left j.w b
  obtain ⟨hk, hm, hv⟩ := undercategoryToFixedSource_sectionEquivalence (a := spaces.ofKan A) rfl (Over.mk b)
  obtain ⟨_, ht, hw⟩ := fixedSourceCotensorComparison_sectionEquivalence A (Over.mk b)
  let : (sectionSpace (joinTarget A) b).KanComplex := hk
  let : (sectionSpace (fixedSourceArrowsTarget (spaces.ofKan A)) b).KanComplex := hm
  let : (sectionSpace (cotensorπ A) b).KanComplex := ht
  have hvw : HasSimplicialHomotopyInverse (v ≫ w) := by
    have := (isIso_toKanHomotopyCategory_map_iff_of_kan v).2 hv
    have := (isIso_toKanHomotopyCategory_map_iff_of_kan w).2 hw
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨s, hs, hz⟩ := sectionPoint_surjective (joinTarget A) b (z ≫ hvw.choose)
  obtain ⟨H⟩ := hvw.choose_spec.2
  refine ⟨s, hs, ?_⟩
  have hsw : sectionPoint (cotensorπ A) b (s ≫ (joinCotensor A).left)
      (by rw [Category.assoc, show (joinCotensor A).left ≫ cotensorπ A = joinTarget A from (joinCotensor A).w, hs]) = sectionPoint (joinTarget A) b s hs ≫ v ≫ w := by
    have hv' := sectionPoint_postcompose (joinTarget A) (fixedSourceArrowsTarget (spaces.ofKan A))
      b f.left f.w s hs
    have hw' := sectionPoint_postcompose (fixedSourceArrowsTarget (spaces.ofKan A)) (cotensorπ A)
      b j.left j.w (s ≫ f.left) (by
        change (s ≫ f.left) ≫ (Over.mk (fixedSourceArrowsTarget (spaces.ofKan A))).hom = b
        rw [Category.assoc, show f.left ≫ (Over.mk (fixedSourceArrowsTarget (spaces.ofKan A))).hom =
          joinTarget A from f.w]
        exact hs)
    calc
      _ = sectionPoint (cotensorπ A) b ((s ≫ f.left) ≫ j.left) _ :=
        sectionPoint_congr _ _ (Category.assoc _ _ _).symm _ _
      _ = sectionPoint _ _ (s ≫ f.left) _ ≫ w := hw'.symm
      _ = (sectionPoint _ _ s hs ≫ v) ≫ w := congrArg (· ≫ w) hv'.symm
      _ = _ := Category.assoc _ _ _
  rw [hsw, hz, Category.assoc, ← Category.comp_id z]
  exact KanHomotopyCategory.homotopy_precomp z H

private def joinPointFamily {B : SSet.{u + 1}} (A : KanCat.{u}) (b : B ⟶ spaces.{u})
    (s : B ⟶ joinSource A) (hs : s ≫ joinTarget A = b) : lifted A ⟶ sectionSpace pointTarget b :=
  cotensorPointFamily pointTarget b (lifted A) (sectionPoint (cotensorπ A) b (s ≫ (joinCotensor A).left)
    (by rw [Category.assoc, show (joinCotensor A).left ≫ cotensorπ A = joinTarget A from (joinCotensor A).w, hs]))

private theorem joinPointFamily_restrictTo {B D : SSet.{u + 1}} (A : KanCat.{u}) (b : B ⟶ spaces.{u})
    (s : B ⟶ joinSource A) (hs : s ≫ joinTarget A = b) (i : D ⟶ B) (t : D ⟶ joinSource A)
    (ht : i ≫ s = t) {b' : D ⟶ spaces.{u}} (hb : i ≫ b = b') (htb : t ≫ joinTarget A = b') :
    joinPointFamily A b s hs ≫ sectionSpaceRestrictTo pointTarget i hb = joinPointFamily A b' t htb := by
  subst b'
  rw [sectionSpaceRestrictTo_rfl, joinPointFamily, cotensorPointFamily_restriction, sectionPoint_restriction, joinPointFamily]
  apply congrArg (cotensorPointFamily pointTarget (i ≫ b) (lifted A))
  apply sectionPoint_congr
  rw [← Category.assoc, ht]

private theorem pointSectionSpaceIso_family {E S T : SSet.{u}} (p : E ⟶ S) (x : Δ[0] ⟶ S)
    (g : T ⟶ sectionSpace p x) :
    g ≫ (pointSectionSpaceIso p x).hom ≫ pullback.fst p x =
      lift (SSet.stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ (sectionSpaceHomEquiv p x T g).val := by
  rw [pointSectionSpaceIso_hom_fst, pointCotensorNatIso_hom_app]
  change _ = _ ≫ uncurry (g ≫ pullback.fst ((ihom Δ[0]).map p) (functionSpaceDiagramPoint x))
  rw [uncurry_eq]
  simp only [← Category.assoc]
  apply congrArg (· ≫ (ihom.ev Δ[0]).app E)
  apply CartesianMonoidalCategory.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, Category.id_comp,
      Category.comp_id]

private theorem joinPointFamily_identity_inverse (A : KanCat.{u}) :
    HasSimplicialHomotopyInverse (joinPointFamily A (atSpace A) (joinId A) (joinId_over A)) := by
  let f := joinId A ≫ (joinCotensor A).left
  let r := joinId A ≫ toFixed A
  have h : f ≫ cotensorπ A = atSpace A := by
    change (joinId A ≫ (joinCotensor A).left) ≫ (Over.mk (cotensorπ A)).hom = _
    rw [Category.assoc, (joinCotensor A).w]
    exact joinId_over A
  have hr : r ≫ fixedSourceArrowsTarget (spaces.ofKan A) = atSpace A := by
    rw [Category.assoc, undercategoryToFixedSource_projection rfl]
    exact joinId_over A
  let g := joinPointFamily A (atSpace A) (joinId A) (joinId_over A)
  let e := pointSectionSpaceIso pointTarget (atSpace A)
  have hg : g ≫ e.hom = fixedSourcePointEvaluationAt A A r hr := by
    apply pullback.hom_ext
    · change g ≫ (pointSectionSpaceIso pointTarget (atSpace A)).hom ≫ _ = _
      rw [pointSectionSpaceIso_family, fixedSourcePointEvaluationAt_fst]
      have hfam := leftFibrationCotensorSectionsIso_hom_familyAtPoint pointTarget (atSpace A) (lifted A)
        (sectionPoint (cotensorπ A) (atSpace A) f h) f (sectionPoint_val (cotensorπ A) (atSpace A) f h)
      change _ ≫ (sectionSpaceHomEquiv pointTarget (atSpace A) (lifted A) g).val = _
      rw [show (sectionSpaceHomEquiv pointTarget (atSpace A) (lifted A) g).val = _ from hfam]
      have hf : f ≫ pullback.fst _ _ = r ≫ curry (fixedSourcePointEvaluation A) := by
        change (joinId A ≫ toFixed A ≫ (fixedSourceCotensorComparison A).left) ≫ _ = _
        simp only [Category.assoc, fixedSourceCotensorComparison_fst, r]
      rw [hf, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      apply congrArg (· ≫ fixedSourcePointEvaluation A)
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerLeft_fst, braiding_hom_fst, lift_snd, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, Category.assoc, braiding_hom_snd_assoc, lift_fst_assoc, lift_snd]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : A.obj.KanComplex := A.property
  let : (lifted A).KanComplex := inferInstance
  let : (sectionSpace pointTarget (atSpace A)).KanComplex :=
    kanComplex_sectionSpace_left (leftFibrations_fixedSourceArrowsTarget _) _
  let F := toKanHomotopyCategory.{u + 1}
  have hm : IsIso (F.map (fixedSourcePointEvaluationAt A A r hr)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (fixedSourcePointEvaluationAt_identity_inverse A r hr (fixedSourceId_cylinder A)))
  rw [← hg, F.map_comp] at hm
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  exact IsIso.of_isIso_comp_right (F.map g) (F.map e.hom)

private theorem isIso_map_restrictTo_iff {E S D B : SSet.{u}} (p : E ⟶ S) (q : B ⟶ S)
    (i : D ⟶ B) {b : D ⟶ S} (h : i ≫ q = b) :
    IsIso (toKanHomotopyCategory.map (sectionSpaceRestrictTo p i h)) ↔
      IsIso (toKanHomotopyCategory.map (sectionSpaceRestriction i p q)) := by
  subst b
  rfl

/-- A homotopy equivalence from the lifted apex space to the actual
pointed section space constructs a limiting cone with that apex. -/
theorem exists_limitDiagram_spaces_of_sectionEquivalence {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (A : KanCat.{u})
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A.obj ⟶ sectionSpace pointedSpacesProjection b)
    (hg : HasSimplicialHomotopyInverse g) :
    ∃ q : simplicialLeftCone K ⟶ spaces.{u}, simplicialLeftConeDiagram.app K ≫ q = b ∧
      simplicialLeftConePoint.app K ≫ q = SSet.const (spaces.ofKan A) ∧ IsLimitDiagram q := by
  let i := simplicialLeftConeDiagram.app K
  let a := simplicialLeftConePoint.app K
  let L := toKanHomotopyCategory.{u + 1}
  let p := pointedSpacesProjection.{u}
  let hpoint : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace) :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
  let f : Over.mk p ⟶ Over.mk pointTarget :=
    Over.homMk (undercategoryToFixedSource hpoint) (undercategoryToFixedSource_projection hpoint)
  have hf := undercategoryToFixedSource_sectionEquivalence hpoint
  let g' := g ≫ sectionSpacePostcompose p pointTarget f.left f.w b
  have hmap {X Y : SSet.{u + 1}} (x : X ⟶ Y) (hx : HasSimplicialHomotopyInverse x) : IsIso (L.map x) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences x
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hx)
  have : IsIso (L.map g) := hmap g hg
  obtain ⟨_, _, hbMap⟩ := hf (Over.mk b)
  have : IsIso (L.map (sectionSpacePostcompose p pointTarget f.left f.w b)) := hmap _ hbMap
  have hg' : IsIso (L.map g') := by
    rw [Functor.map_comp]
    infer_instance
  let z := cotensorPointOfFamily pointTarget b (lifted A) g'
  obtain ⟨s, hs, ⟨H⟩⟩ := joinCotensor_section_lift b A z
  obtain ⟨Q, hbase, hapex⟩ := extend_joinId A s
  let q := Q ≫ joinTarget A
  have hb : i ≫ q = b := by
    rw [← Category.assoc, hbase, hs]
  have ha : a ≫ q = atSpace A := by
    rw [← Category.assoc, hapex, joinId_over]
  let d := joinPointFamily A q Q rfl
  have h₀ : d ≫ sectionSpaceRestrictTo pointTarget a ha = joinPointFamily A (atSpace A) (joinId A) (joinId_over A) :=
    joinPointFamily_restrictTo A q Q rfl a (joinId A) hapex ha (joinId_over A)
  have haTriv : leftAnodyneExtensions a := leftAnodyneExtensions_simplicialJoinInl_point K
  have haInv := (isLeftCofinal_of_leftAnodyne haTriv).hasSimplicialHomotopyInverse_restriction
    (leftFibrations_fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{u})) q
  have : IsIso (L.map (sectionSpaceRestrictTo pointTarget a ha)) :=
    (isIso_map_restrictTo_iff pointTarget q a ha).2 (hmap _ haInv)
  have : IsIso (L.map d ≫ L.map (sectionSpaceRestrictTo pointTarget a ha)) := by
    rw [← L.map_comp, h₀]
    exact hmap _ (joinPointFamily_identity_inverse A)
  have hd : IsIso (L.map d) := IsIso.of_isIso_comp_right _ (L.map (sectionSpaceRestrictTo pointTarget a ha))
  have h₁ : d ≫ sectionSpaceRestrictTo pointTarget i hb = joinPointFamily A b s hs :=
    joinPointFamily_restrictTo A q Q rfl i s hbase hb hs
  have hH := cotensorPointFamily_homotopy pointTarget b (lifted A) H
  rw [cotensorPointFamily_of_family] at hH
  let : (sectionSpace pointTarget b).KanComplex := kanComplex_sectionSpace_left
    (leftFibrations_fixedSourceArrowsTarget _) b
  have hClass : L.map (joinPointFamily A b s hs) = L.map g' :=
    (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hH
  have : IsIso (L.map d ≫ L.map (sectionSpaceRestrictTo pointTarget i hb)) := by
    rw [← L.map_comp, h₁, hClass]
    exact hg'
  have hbaseIso : IsIso (L.map (sectionSpaceRestriction i pointTarget q)) :=
    (isIso_map_restrictTo_iff pointTarget q i hb).1 (IsIso.of_isIso_comp_left (L.map d) _)
  let : (sectionSpace pointTarget q).KanComplex := kanComplex_sectionSpace_left
    (leftFibrations_fixedSourceArrowsTarget _) q
  let : (sectionSpace pointTarget (i ≫ q)).KanComplex := kanComplex_sectionSpace_left
    (leftFibrations_fixedSourceArrowsTarget _) (i ≫ q)
  refine ⟨q, hb, ha, (isLimitDiagram_iff_pointedSectionRestriction q).2 ?_⟩
  have hx : HasSimplicialHomotopyInverse (sectionSpaceRestriction i pointTarget q) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hbaseIso
  exact (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence f hf q i).2 hx

/-- Every small simplicial diagram of spaces has a limiting cone with
apex the small Kan model of its pointed sections. -/
theorem exists_limitDiagram_spaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) :
    ∃ q : simplicialLeftCone K ⟶ spaces.{u}, simplicialLeftConeDiagram.app K ≫ q = b ∧
      simplicialLeftConePoint.app K ≫ q = SSet.const (spaces.ofKan (pointedSectionKan b)) ∧ IsLimitDiagram q := by
  let f := (pointedSectionKanIso b).hom
  let : (sectionSpace pointedSpacesProjection b).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection b
  let : (pointedSectionKan b).obj.KanComplex := (pointedSectionKan b).property
  let : (lifted (pointedSectionKan b)).KanComplex := inferInstance
  exact exists_limitDiagram_spaces_of_sectionEquivalence b _ f
    ((isIso_toKanHomotopyCategory_map_iff_of_kan f).1 inferInstance)

end

end HigherToposTheory
