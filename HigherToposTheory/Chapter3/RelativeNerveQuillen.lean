module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.CovariantModelCategory
import HigherToposTheory.Chapter3.MarkedAnodyne
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.OneSidedFactorizations

/-!
# The original relative-nerve adjunction and the covariant model structure

The unmarked comparison in [HTT Proposition 3.2.5.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=221)
uses the actual
strict fibers of left fibrations, together with the terminal identity
of the ordinary slice at each diagram value.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

/-- The nerve of the ordinary slice forgetful functor is the simplicial
overcategory right fibration at the same vertex. -/
theorem rightFibrations_nerveMap_overForget (c : C) :
    rightFibrations (nerveMap (Over.forget c)) := by
  let e := nerveOvercategoryIso C c
  have he : e.hom ≫ nerveMap (Over.forget c) =
      simplicialOvercategoryProjection (nervePoint c) := by
    apply NatTrans.ext
    funext d
    obtain ⟨⟨n⟩⟩ := d
    apply ConcreteCategory.hom_ext
    intro x
    rw [NatTrans.comp_app, comp_apply]
    change ((e.hom.app (op ⦋n⦌) x : ComposableArrows (Over c) n) ⋙ Over.forget c) = _
    rw [nerveOvercategoryIso_hom_app_forget]
    let a := (simplicialOvercategorySimplexEquiv (nervePoint c) ⦋n⦌ x).val
    have hh := simplicialOvercategoryProjection_homEquiv (nervePoint c)
      (SSet.yonedaEquiv.symm x)
    rw [simplicialOvercategoryHomEquiv_stdSimplex] at hh
    change _ = simplicialJoinInl Δ[n] Δ[0] ≫
      (simplicialOvercategorySimplexEquiv (nervePoint c) ⦋n⦌
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))).val at hh
    rw [Equiv.apply_symm_apply] at hh
    have h := congrArg SSet.yonedaEquiv hh
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    change (nerve C).map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).op
      (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ a)) = _
    change _ = SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ a) at h
    rw [h, SSet.yonedaEquiv_naturality]
    apply congrArg SSet.yonedaEquiv
    change SSet.stdSimplex.map _ ≫ (simplicialJoinStdIso n 0).inv ≫ a =
      simplicialJoinInl Δ[n] Δ[0] ≫ a
    rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]
  have h : rightFibrations (e.hom ≫ nerveMap (Over.forget c)) := he ▸
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection (nervePoint c))
  exact (rightFibrations.cancel_left_of_respectsIso e.hom _).1 h

private def leftAdjointValueIso (X : Over (nerve C)) (c : C) :
    (leftAdjointFunctor.obj X).obj c ≅ pullback X.hom (nerveMap (Over.forget c)) :=
  (isPullback_leftAdjointValue X c).isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem leftAdjointValueIso_naturality {X Y : Over (nerve C)} (f : X ⟶ Y) (c : C) :
    (leftAdjointFunctor.map f).app c ≫ (leftAdjointValueIso Y c).hom =
      (leftAdjointValueIso X c).hom ≫ ((Over.pullback (nerveMap (Over.forget c))).map f).left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, leftAdjointValueIso, IsPullback.isoPullback_hom_fst,
      Over.pullback_map_left, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    rfl
  · simp only [Category.assoc, leftAdjointValueIso, IsPullback.isoPullback_hom_snd,
      Over.pullback_map_left, pullback.lift_snd]
    rfl

private theorem leftAdjoint_map_leftAnodyne {X Y : Over (nerve C)} (f : X ⟶ Y)
    (hf : leftAnodyneExtensions f.left) (c : C) :
    simplicialGeometricWeakEquivalences ((leftAdjointFunctor.map f).app c) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  have h := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyne_pullback_of_rightFibrations (rightFibrations_nerveMap_overForget c) f hf))
  change W _ at h ⊢
  exact (W.cancel_right_of_respectsIso _ (leftAdjointValueIso Y c).hom).1 (by
    rw [leftAdjointValueIso_naturality, W.cancel_left_of_respectsIso]
    exact h)

private theorem leftAdjoint_map_covariant_of_leftFibrations {X Y : Over (nerve C)}
    (f : X ⟶ Y) (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hf : covariantHEquivalences (nerve C) f) (c : C) :
    simplicialGeometricWeakEquivalences ((leftAdjointFunctor.map f).app c) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hs := simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue X c hX
  have ht := simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue Y c hY
  have h := (covariantHEquivalences_iff_geometric_vertexFibres f hX hY).1 hf (nervePoint c)
  apply W.of_precomp _ _ hs
  rw [← strictFiberToLeftAdjointValue_naturality]
  exact W.comp_mem _ _ h ht

/-- The original left adjoint sends covariant equivalences to
objectwise geometric weak equivalences. -/
theorem leftAdjoint_map_covariantHEquivalences {X Y : Over (nerve C)} (f : X ⟶ Y)
    (hf : covariantHEquivalences (nerve C) f) (c : C) :
    simplicialGeometricWeakEquivalences ((leftAdjointFunctor.map f).app c) := by
  let G := factorizationData leftAnodyneExtensions leftFibrations Y.hom
  let Y' := Over.mk G.p
  let j : Y ⟶ Y' := Over.homMk G.i G.fac
  let F := factorizationData leftAnodyneExtensions leftFibrations (f.left ≫ G.i)
  let X' := Over.mk (F.p ≫ G.p)
  let i : X ⟶ X' := Over.homMk F.i (by
    change F.i ≫ F.p ≫ G.p = X.hom
    rw [← Category.assoc, F.fac, Category.assoc, G.fac, f.w])
  let g : X' ⟶ Y' := Over.homMk F.p rfl
  have fac : i ≫ g = f ≫ j := Over.OverMorphism.ext F.fac
  have hj := covariantHEquivalences_of_isLeftAnodyne j
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 G.hi)
  have hi := covariantHEquivalences_of_isLeftAnodyne i
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 F.hi)
  let K := simplicialRelativeLeftConeFunctor (nerve C)
  have hg : covariantHEquivalences (nerve C) g := by
    rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hi hj hf ⊢
    apply hi.of_precomp
    change SimplicialMap.IsCategoricalEquivalence (K.map i ≫ K.map g)
    rw [← K.map_comp, fac, K.map_comp]
    exact hf.comp hj
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let L := leftAdjointFunctor (C := C) ⋙ (evaluation C SSet.{u}).obj c
  change W (L.map f)
  have hLj : W (L.map j) := leftAdjoint_map_leftAnodyne j G.hi c
  apply W.of_postcomp _ (L.map j) hLj
  rw [← L.map_comp, ← fac, L.map_comp]
  exact W.comp_mem _ _ (leftAdjoint_map_leftAnodyne i F.hi c)
    (leftAdjoint_map_covariant_of_leftFibrations g (leftFibrations.comp_mem _ _ F.hp G.hp) G.hp hg c)

/-- On maps between left fibrations, weak equivalences of original diagram
values detect covariant equivalences by their strict vertex fibers. -/
theorem leftAdjoint_map_geometric_iff_of_leftFibrations {X Y : Over (nerve C)}
    (f : X ⟶ Y) (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) :
    (∀ c, simplicialGeometricWeakEquivalences ((leftAdjointFunctor.map f).app c)) ↔
      covariantHEquivalences (nerve C) f := by
  refine ⟨fun hf ↦ (covariantHEquivalences_iff_geometric_vertexFibres f hX hY).2 ?_,
    fun hf c ↦ leftAdjoint_map_covariant_of_leftFibrations f hX hY hf c⟩
  intro v
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  obtain ⟨c, rfl⟩ := (show Function.Surjective (nerveEquiv (C := C)).symm from
    (nerveEquiv (C := C)).symm.surjective) x
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W ((Over.pullback (nervePoint c)).map f).left
  apply W.of_postcomp _ _ (simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue Y c hY)
  rw [strictFiberToLeftAdjointValue_naturality]
  exact W.comp_mem _ _ (simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue X c hX) (hf c)

/-- The original adjunction's mate criterion, tested on actual covariant fibers. -/
theorem covariantHEquivalences_iff_geometric_mate {X : Over (nerve C)} {F : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (f : X ⟶ relativeNerveFunctor.obj F) :
    covariantHEquivalences (nerve C) f ↔
      ∀ c, simplicialGeometricWeakEquivalences (((adjunction.homEquiv X F).symm f).app c) := by
  let Y := relativeNerveFunctor.obj F
  have hY : leftFibrations Y.hom := leftFibrations_relativeNerveProjection F hF
  let A := factorizationData leftAnodyneExtensions leftFibrations f.left
  let X' := Over.mk (A.p ≫ Y.hom)
  let i : X ⟶ X' := Over.homMk A.i (by
    change A.i ≫ A.p ≫ Y.hom = X.hom
    rw [← Category.assoc, A.fac, f.w])
  let g : X' ⟶ Y := Over.homMk A.p rfl
  have fac : i ≫ g = f := Over.OverMorphism.ext A.fac
  have hi := covariantHEquivalences_of_isLeftAnodyne i
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 A.hi)
  have hX' : leftFibrations X'.hom := leftFibrations.comp_mem _ _ A.hp hY
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hm (c : C) :
      W (((adjunction.homEquiv X F).symm f).app c) ↔ W ((leftAdjointFunctor.map g).app c) := by
    rw [Adjunction.homEquiv_counit, ← fac, Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app]
    have hi' : W ((leftAdjointFunctor.map i).app c) := leftAdjoint_map_leftAnodyne i A.hi c
    have hε : W ((adjunction.counit.app F).app c) :=
      simplicialGeometricWeakEquivalences_counit_app F hF c
    rw [W.postcomp_iff _ _ hε, W.precomp_iff _ _ hi']
  let K := simplicialRelativeLeftConeFunctor (nerve C)
  have hg : covariantHEquivalences (nerve C) f ↔ covariantHEquivalences (nerve C) g := by
    refine ⟨fun hf ↦ ?_, fun hg ↦ fac ▸ covariantHEquivalences_comp hi hg⟩
    rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hi hf ⊢
    apply hi.of_precomp
    change SimplicialMap.IsCategoricalEquivalence (K.map i ≫ K.map g)
    rwa [← K.map_comp, fac]
  exact hg.trans ((leftAdjoint_map_geometric_iff_of_leftFibrations g hX' hY).symm.trans
    ⟨fun hg c ↦ (hm c).2 (hg c), fun hf c ↦ (hm c).1 (hf c)⟩)

section Boundaries

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private abbrev simplexOver (σ : ComposableArrows C n) :=
  Over.mk ((SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm σ)

private abbrev boundaryOver (σ : ComposableArrows C n) :=
  Over.mk ((SSet.boundary n).ι ≫ (SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm σ)

private abbrev boundaryInclusion (σ : ComposableArrows C n) :
    boundaryOver σ ⟶ simplexOver σ :=
  covariantBoundaryInclusion ((SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm σ)

private abbrev top (σ : ComposableArrows C n) := σ.obj (Fin.last n)

private def topMap (σ : ComposableArrows C n) :
    Δ[n] ⟶ (leftAdjointObj (simplexOver σ)).obj (top σ) :=
  SSet.yonedaEquiv.symm
    (⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), σ, rfl, 𝟙 _⟩ :
      LeftAdjointSimplex (simplexOver σ) (top σ) (op ⦋n⦌))

private theorem topMap_toInput (σ : ComposableArrows C n) :
    topMap σ ≫ leftAdjointValueToInput (simplexOver σ) (top σ) = 𝟙 (Δ[n] : SSet.{u}) := by
  unfold topMap
  erw [SSet.yonedaEquiv_symm_comp]
  exact SSet.yonedaEquiv_symm_stdSimplex_id _

private def topBoundaryMap (σ : ComposableArrows C n) :
    (SSet.boundary n).toSSet ⟶ (leftAdjointObj (boundaryOver σ)).obj (top σ) :=
  (isPullback_leftAdjointValue (boundaryOver σ) (top σ)).lift (𝟙 _)
    ((SSet.boundary n).ι ≫ topMap σ ≫ leftAdjointValueToOverNerve (simplexOver σ) (top σ)) (by
      have h := (isPullback_leftAdjointValue (simplexOver σ) (top σ)).w
      simp only [Category.id_comp, Category.assoc, ← h]
      erw [← Category.assoc (topMap σ), topMap_toInput, Category.id_comp]
      rfl)

private theorem topBoundaryMap_w (σ : ComposableArrows C n) :
    topBoundaryMap σ ≫ (leftAdjointFunctor.map (boundaryInclusion σ)).app (top σ) =
      (SSet.boundary n).ι ≫ topMap σ := by
  apply (isPullback_leftAdjointValue (simplexOver σ) (top σ)).hom_ext
  · have h : (leftAdjointFunctor.map (boundaryInclusion σ)).app (top σ) ≫
        leftAdjointValueToInput (simplexOver σ) (top σ) =
          leftAdjointValueToInput (boundaryOver σ) (top σ) ≫ (SSet.boundary n).ι := rfl
    have hl : topBoundaryMap σ ≫ leftAdjointValueToInput (boundaryOver σ) (top σ) = 𝟙 _ :=
      (isPullback_leftAdjointValue (boundaryOver σ) (top σ)).lift_fst _ _ _
    rw [Category.assoc, h, ← Category.assoc, hl, Category.id_comp, Category.assoc, topMap_toInput,
      Category.comp_id]
  · have h : (leftAdjointFunctor.map (boundaryInclusion σ)).app (top σ) ≫
        leftAdjointValueToOverNerve (simplexOver σ) (top σ) =
          leftAdjointValueToOverNerve (boundaryOver σ) (top σ) := rfl
    rw [Category.assoc, h, Category.assoc]
    exact (isPullback_leftAdjointValue (boundaryOver σ) (top σ)).lift_snd _ _ _

private def topData (σ : ComposableArrows C n) {c : C}
    (f : top σ ⟶ c) {d : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj d) :
    LeftAdjointSimplex (simplexOver σ) c d :=
  ((leftAdjointObj (simplexOver σ)).map f).app d ((topMap σ).app d x)

private theorem topData_eq (σ : ComposableArrows C n) {c : C}
    (f : top σ ⟶ c) {d : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj d) :
    topData σ f x =
      ⟨x, (nerve C).map (SSet.stdSimplex.objEquiv x).op σ, rfl,
        LeftAdjointSimplex.lastMap (SSet.stdSimplex.objEquiv x).op σ ≫ 𝟙 _ ≫ f⟩ := by
  unfold topData topMap
  erw [SSet.yonedaEquiv_symm_app]
  dsimp only [leftAdjointObj, LeftAdjointSimplex.restrict, LeftAdjointSimplex.postcomp, comp_apply]
  apply LeftAdjointSimplex.ext_data
  · change Δ[n].map (SSet.stdSimplex.objEquiv x).op (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = x
    rw [← SSet.yonedaEquiv_symm_app, SSet.yonedaEquiv_symm_stdSimplex_id]
    rfl
  · rfl
  · apply heq_of_eq
    exact Category.assoc _ _ _

private theorem lastMap_isIso_of_notMem_boundary (σ : ComposableArrows C n) {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj d) (hx : x ∉ (SSet.boundary n).obj d) :
    IsIso (LeftAdjointSimplex.lastMap (SSet.stdSimplex.objEquiv x).op σ) := by
  obtain ⟨⟨m⟩⟩ := d
  have h : (SSet.stdSimplex.objEquiv x).toOrderHom (Fin.last m) = Fin.last n := by
    rw [SSet.mem_boundary_iff_notMem_range] at hx
    push Not at hx
    obtain ⟨j, hj⟩ := hx (Fin.last n)
    apply le_antisymm (Fin.le_last _)
    exact hj ▸ (SSet.stdSimplex.objEquiv x).toOrderHom.monotone (Fin.le_last j)
  erw [LeftAdjointSimplex.lastMap_eq]
  have hm : homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv x).toOrderHom (Fin.last m))) =
      eqToHom h := Subsingleton.elim _ _
  rw [hm]
  exact σ.map_isIso _
private def boundaryData (σ : ComposableArrows C n) {c : C} {d : SimplexCategoryᵒᵖ}
    (s : LeftAdjointSimplex (simplexOver σ) c d) (h : s.simplex ∈ (SSet.boundary n).obj d) :
    LeftAdjointSimplex (boundaryOver σ) c d :=
  ⟨⟨s.simplex, h⟩, s.base, s.over, s.hom⟩

private theorem boundaryData_map (σ : ComposableArrows C n) {c : C} {d : SimplexCategoryᵒᵖ}
    (s : LeftAdjointSimplex (boundaryOver σ) c d) :
    boundaryData σ (s.map (boundaryInclusion σ)) s.simplex.property = s := rfl

private theorem topData_restrict (σ : ComposableArrows C n) {c : C}
    (f : top σ ⟶ c) {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (x : (Δ[n] : SSet.{u}).obj d) :
    (topData σ f x).restrict g = topData σ f (Δ[n].map g x) := by
  let t := topMap σ ≫ (leftAdjointObj (simplexOver σ)).map f
  have h := (t.naturality_apply g x).symm
  exact h

private theorem topData_postcomp (σ : ComposableArrows C n) {c c' : C}
    (f : top σ ⟶ c) (g : c ⟶ c') {d : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj d) :
    (topData σ f x).postcomp g = topData σ (f ≫ g) x := by
  have eq := (leftAdjointObj (simplexOver σ)).map_comp f g
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app eq d) ((topMap σ).app d x)).symm

private theorem boundary_or_top (σ : ComposableArrows C n) {c : C} {d : SimplexCategoryᵒᵖ}
    (s : LeftAdjointSimplex (simplexOver σ) c d) :
    (∃ t : LeftAdjointSimplex (boundaryOver σ) c d, t.map (boundaryInclusion σ) = s) ∨
      ∃ (f : top σ ⟶ c) (x : (Δ[n] : SSet.{u}).obj d), topData σ f x = s := by
  classical
  by_cases h : s.simplex ∈ (SSet.boundary n).obj d
  · exact Or.inl ⟨boundaryData σ s h, rfl⟩
  · refine Or.inr ?_
    obtain ⟨x, b, hb, f⟩ := s
    subst b
    let k := LeftAdjointSimplex.lastMap (SSet.stdSimplex.objEquiv x).op σ
    have : IsIso k := lastMap_isIso_of_notMem_boundary σ x h
    refine ⟨inv k ≫ f, x, ?_⟩
    erw [topData_eq]
    refine LeftAdjointSimplex.ext_data rfl ?_ ?_
    · rfl
    · apply heq_of_eq
      change k ≫ 𝟙 _ ≫ inv k ≫ f = f
      rw [Category.id_comp]
      exact IsIso.hom_inv_id_assoc _ _

private theorem hasLiftingProperty_leftAdjoint_boundary (σ : ComposableArrows C n)
    {P Q : C ⥤ SSet.{u}} (p : P ⟶ Q)
    (hp : ∀ c, trivialKanFibrations (p.app c)) :
    HasLiftingProperty (leftAdjointFunctor.map (boundaryInclusion σ)) p := by
  classical
  constructor
  intro a b sq
  let i := (boundaryInclusion σ)
  let j := leftAdjointFunctor.map i
  let c₀ := top σ
  have w : (topBoundaryMap σ ≫ a.app c₀) ≫ p.app c₀ =
      (SSet.boundary n).ι ≫ (topMap σ ≫ b.app c₀) := by
    have h := congrArg (fun t : leftAdjointFunctor.obj (boundaryOver σ) ⟶ Q ↦ t.app c₀) sq.w
    change a.app c₀ ≫ p.app c₀ = j.app c₀ ≫ b.app c₀ at h
    erw [Category.assoc, h, ← Category.assoc, topBoundaryMap_w, Category.assoc]
  let sq' : CommSq (topBoundaryMap σ ≫ a.app c₀) (SSet.boundary n).ι (p.app c₀)
      (topMap σ ≫ b.app c₀) := ⟨w⟩
  let : HasLiftingProperty (SSet.boundary n).ι (p.app c₀) := hp c₀ _ ⟨n⟩
  let l := sq'.lift
  have hl₁ : (SSet.boundary n).ι ≫ l = topBoundaryMap σ ≫ a.app c₀ := sq'.fac_left
  have hl₂ : l ≫ p.app c₀ = topMap σ ≫ b.app c₀ := sq'.fac_right
  let k (c : C) (d : SimplexCategoryᵒᵖ) (s : LeftAdjointSimplex (simplexOver σ) c d) :
      (P.obj c).obj d :=
    if h : s.simplex ∈ (SSet.boundary n).obj d then (a.app c).app d (boundaryData σ s h)
    else
      let v := LeftAdjointSimplex.lastMap (SSet.stdSimplex.objEquiv s.simplex).op σ
      letI : IsIso v := lastMap_isIso_of_notMem_boundary σ s.simplex h
      (P.map (inv v ≫ eqToHom (congrArg (fun γ : ComposableArrows C d.unop.len ↦
        γ.obj (Fin.last d.unop.len)) s.over) ≫ s.hom)).app d (l.app d s.simplex)
  have hk₁ (c : C) (d : SimplexCategoryᵒᵖ) (s : LeftAdjointSimplex (boundaryOver σ) c d) :
      k c d (s.map i) = (a.app c).app d s := by
    have h : (s.map i).simplex ∈ (SSet.boundary n).obj d := s.simplex.property
    dsimp only [k]
    erw [dite_eq_left h, boundaryData_map]
  have hk₂ (c : C) (d : SimplexCategoryᵒᵖ) (f : c₀ ⟶ c) (x : (Δ[n] : SSet.{u}).obj d) :
      k c d (topData σ f x) = (P.map f).app d (l.app d x) := by
    by_cases h : x ∈ (SSet.boundary n).obj d
    · let z : (SSet.boundary n).toSSet.obj d := ⟨x, h⟩
      have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (topBoundaryMap_w σ) d) z
      change ((topBoundaryMap σ).app d z : LeftAdjointSimplex (boundaryOver σ) c₀ d).map i =
        (topMap σ).app d x at hw
      have hz : topData σ f x =
          (LeftAdjointSimplex.postcomp f ((topBoundaryMap σ).app d z)).map i :=
        congrArg (LeftAdjointSimplex.postcomp f) hw.symm
      rw [hz, hk₁]
      have hs := ConcreteCategory.congr_hom
        (NatTrans.congr_app (a.naturality f) d) ((topBoundaryMap σ).app d z)
      change (a.app c).app d (LeftAdjointSimplex.postcomp f ((topBoundaryMap σ).app d z)) =
        (P.map f).app d ((a.app c₀).app d ((topBoundaryMap σ).app d z)) at hs
      have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ d) z
      change l.app d x = (a.app c₀).app d ((topBoundaryMap σ).app d z) at ht
      rw [hs, ht]
    · rw [topData_eq]
      change (dite (x ∈ (SSet.boundary n).obj d) _ _) = _
      rw [dite_eq_right h]
      apply congrArg (fun f : c₀ ⟶ c ↦ (P.map f).app d (l.app d x))
      dsimp only
      simp
  let kHom : leftAdjointFunctor.obj (simplexOver σ) ⟶ P :=
    { app := fun c ↦
        { app := fun d ↦ ↾k c d
          naturality := by
            intro d e g
            apply ConcreteCategory.hom_ext
            intro s
            change k c e (s.restrict g) = (P.obj c).map g (k c d s)
            obtain ⟨t, rfl⟩ | ⟨f, x, rfl⟩ := boundary_or_top σ s
            · change k c e ((t.restrict g).map i) = _
              rw [hk₁, hk₁]
              exact (a.app c).naturality_apply g t
            · rw [topData_restrict, hk₂, hk₂]
              rw [l.naturality_apply]
              exact (P.map f).naturality_apply g (l.app d x) }
      naturality := by
        intro c c' f
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro s
        change k c' d (s.postcomp f) = (P.map f).app d (k c d s)
        obtain ⟨t, rfl⟩ | ⟨g, x, rfl⟩ := boundary_or_top σ s
        · change k c' d ((t.postcomp f).map i) = _
          rw [hk₁, hk₁]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) d) t
        · rw [topData_postcomp, hk₂, hk₂]
          rw [Functor.map_comp]
          rfl }
  refine CommSq.HasLift.mk' ⟨kHom, ?_, ?_⟩
  · apply NatTrans.ext
    funext c
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    exact hk₁ c d s
  · apply NatTrans.ext
    funext c
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    change (p.app c).app d (k c d s) = (b.app c).app d s
    obtain ⟨t, rfl⟩ | ⟨f, x, rfl⟩ := boundary_or_top σ s
    · rw [hk₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun t : leftAdjointFunctor.obj (boundaryOver σ) ⟶ Q ↦ t.app c) sq.w) d) t
    · rw [hk₂]
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality f) d) (l.app d x)
      change (p.app c).app d ((P.map f).app d (l.app d x)) =
        (Q.map f).app d ((p.app c₀).app d (l.app d x)) at h
      rw [h]
      have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ d) x
      change (p.app c₀).app d (l.app d x) = (b.app c₀).app d ((topMap σ).app d x) at ht
      rw [ht]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality f) d)
        ((topMap σ).app d x)).symm

end Boundaries

/-- The original left adjoint sends a slice monomorphism to a map lifting
against every objectwise trivial Kan fibration. -/
theorem hasLiftingProperty_leftAdjoint_map {X Y : Over (nerve C)} (f : X ⟶ Y)
    (hf : Mono f.left) {P Q : C ⥤ SSet.{u}} (p : P ⟶ Q)
    (hp : ∀ c, trivialKanFibrations (p.app c)) :
    HasLiftingProperty (leftAdjointFunctor.map f) p := by
  let T := trivialKanFibrations.{u}.functorCategory C
  let W := T.llp.inverseImage (leftAdjointFunctor (C := C))
  have : IsWeaklySaturated.{u} W := isWeaklySaturated_inverseImage adjunction T.llp
  have hgen : covariantBoundaryGenerators (nerve C) ≤ W := by
    rintro _ _ _ ⟨⟨n, σ⟩⟩
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
    intro _ _ p hp
    exact hasLiftingProperty_leftAdjoint_boundary s p hp
  have h : weakSaturation.{u} (covariantBoundaryGenerators (nerve C)) f :=
    (weakSaturation_covariantBoundaryGenerators (nerve C)).symm ▸ (covariantCofibrations_iff f).2 hf
  exact (weakSaturation_le hgen _ h) p hp

section Model

open scoped SSet.modelCategoryQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory
local instance : ModelCategory (C ⥤ SSet.{u}) := projectiveKanQuillenModelCategory C

private theorem trivialKanFibrations_app {P Q : C ⥤ SSet.{u}} (p : P ⟶ Q)
    (h₁ : projectiveFibrations C SSet.{u} p) (h₂ : diagramWeakEquivalences C SSet.{u} p)
    (c : C) : trivialKanFibrations (p.app c) := by
  let : Fibration (p.app c) := (projectiveFibrations_iff p).1 h₁ c
  have h : WeakEquivalence (p.app c) := (diagramWeakEquivalences_iff p).1 h₂ c
  have hp := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration (p.app c)).2
    ((weakEquivalence_iff _).1 h)
  exact (trivialKanFibrations_iff (p.app c)).2 fun n ↦ hp (SSet.boundary n).ι inferInstance

private theorem kanComplex_obj_of_projectiveFibrant (F : C ⥤ SSet.{u}) [IsFibrant F] (c : C) :
    (F.obj c).KanComplex := by
  have h : projectiveFibrations C SSet.{u} (terminal.from F) :=
    (projectiveKanQuillenModelCategory_fibrations C) ▸
      (fibration_iff _).1 (inferInstance : Fibration (terminal.from F))
  let : Fibration ((terminal.from F).app c) := (projectiveFibrations_iff _).1 h c
  let e := (evaluation C SSet.{u}).obj c
  have ht := terminalIsTerminal.isTerminalObj e (⊤_ (C ⥤ SSet.{u}))
  exact (isFibrant_iff_of_isTerminal ((terminal.from F).app c) ht).2 inferInstance

variable [ModelCategory (Over (nerve C))]

/-- The mate condition uses the exact covariant and projective weak equivalences. -/
theorem relativeNerveQuillenCriterion
    (hW : weakEquivalences (Over (nerve C)) = covariantHEquivalences (nerve C))
    (h : IsQuillenAdjunction (adjunction (C := C))) :
    h.WeakEquivalenceCriterion := by
  intro X F _ _ f
  rw [weakEquivalence_iff, hW, weakEquivalence_iff,
    projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  exact covariantHEquivalences_iff_geometric_mate (kanComplex_obj_of_projectiveFibrant F) f

/-- The literal relative-nerve adjunction is Quillen for the covariant and projective classes. -/
theorem isQuillenAdjunction_relativeNerve
    (hC : cofibrations (Over (nerve C)) = covariantCofibrations (nerve C))
    (hW : weakEquivalences (Over (nerve C)) = covariantHEquivalences (nerve C)) :
    IsQuillenAdjunction (adjunction (C := C)) where
  map_cofibration X Y f hf := by
    rw [hC] at hf
    rw [projectiveKanQuillenModelCategory_cofibrations]
    exact (projectiveCofibrations_iff _).2 fun {_ _} p h₁ h₂ ↦
      hasLiftingProperty_leftAdjoint_map f ((covariantCofibrations_iff f).1 hf) p (trivialKanFibrations_app p h₁ h₂)
  map_trivialCofibration X Y f hf := by
    rw [trivialCofibrations, hC, hW] at hf
    rw [trivialCofibrations, projectiveKanQuillenModelCategory_cofibrations,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact ⟨(projectiveCofibrations_iff _).2 fun {_ _} p h₁ h₂ ↦
      hasLiftingProperty_leftAdjoint_map f ((covariantCofibrations_iff f).1 hf.1) p (trivialKanFibrations_app p h₁ h₂),
      leftAdjoint_map_covariantHEquivalences f hf.2⟩

/-- The derived unit and counit of the original unmarked adjunction are isomorphisms. -/
theorem relativeNerve_derivedUnitCounit_isIso
    (hW : weakEquivalences (Over (nerve C)) = covariantHEquivalences (nerve C))
    (h : IsQuillenAdjunction (adjunction (C := C))) :
    IsIso h.derivedAdjunction.unit ∧ IsIso h.derivedAdjunction.counit := by
  have : h.leftDerived.IsEquivalence :=
    h.left_isEquivalence_iff_criterion.2 (relativeNerveQuillenCriterion hW h)
  have : h.rightDerived.IsEquivalence := h.left_isEquivalence_iff_right.1 inferInstance
  exact ⟨inferInstance, inferInstance⟩

end Model

/-- HTT Proposition 3.2.5.18(1) for the actual covariant model and the
projective Kan–Quillen model on diagrams on a small ordinary category. -/
theorem exists_relativeNerveQuillenEquivalence (C : Type u) [SmallCategory C] :
    ∃ M : ModelCategory (Over (nerve C)), letI := M
      letI := projectiveKanQuillenModelCategory C
      cofibrations (Over (nerve C)) = covariantCofibrations (nerve C) ∧
      weakEquivalences (Over (nerve C)) = covariantHEquivalences (nerve C) ∧
      fibrations (Over (nerve C)) = covariantHFibrations (nerve C) ∧
      ∃ h : IsQuillenAdjunction (adjunction (C := C)),
        IsIso h.derivedAdjunction.unit ∧ IsIso h.derivedAdjunction.counit := by
  obtain ⟨M, _, _, hC, hW, hF, _, _⟩ := exists_covariantModelCategory (nerve C)
  let := M
  exact ⟨M, hC, hW, hF, isQuillenAdjunction_relativeNerve hC hW,
    relativeNerve_derivedUnitCounit_isIso hW _⟩

end

end HigherToposTheory.RelativeNerve
