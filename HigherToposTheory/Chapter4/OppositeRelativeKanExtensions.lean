module

public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FibrationDuality
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Pointwise relative right Kan extensions

[HTT Remark 4.3.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=303)
(April 2017, printed p. 285) obtains relative right Kan extensions by simplicial
opposition. The comparison uses the undercategory comma simplicial sets and
the actual evaluations on their joined left cones.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (joinExtensionsOpIso joinExtensionsOpIso_projection joinExtensionsOpIso_hom_app_right
    joinExtensionsProjection oppositeUnderJoinSimplexIso simplicialJoinUnderRightAdjunction
    simplicialJoinUnderRight_homEquiv_app_right simplicialJoinOpIso simplicialJoinOpIso_inl
    simplicialJoinOpIso_inr simplicialJoinOpIso_naturality yonedaEquiv_map_op)

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {A B S T D E : SSet.{u}}

local notation "O" => SSet.opFunctor
private abbrev joinMap {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :=
  simplicialJoinBifunctor.map (f ×ₘ g)

/-- The relative comma simplicial set of arrows out of the diagram `σ`. -/
abbrev relativeCoLink (i : A ⟶ B) (σ : S ⟶ B) : SSet.{u} :=
  pullback (simplicialUndercategoryProjection σ) i

/-- Projection to the target of an arrow in the relative comma simplicial set. -/
abbrev coLinkProjection (i : A ⟶ B) (σ : S ⟶ B) : relativeCoLink i σ ⟶ A :=
  pullback.snd _ _

/-- Evaluation of the actual join `S ⋆ relativeCoLink i σ` in the ambient simplicial set. -/
def coLinkEvaluation (i : A ⟶ B) (σ : S ⟶ B) :
    simplicialJoin S (relativeCoLink i σ) ⟶ B :=
  (simplicialUndercategoryHomEquiv σ _ (pullback.fst _ _)).val

@[reassoc (attr := simp)]
theorem coLinkEvaluation_inl (i : A ⟶ B) (σ : S ⟶ B) :
    simplicialJoinInl _ _ ≫ coLinkEvaluation i σ = σ :=
  (simplicialUndercategoryHomEquiv σ _ (pullback.fst _ _)).property

@[reassoc (attr := simp)]
theorem coLinkEvaluation_inr (i : A ⟶ B) (σ : S ⟶ B) :
    simplicialJoinInr _ _ ≫ coLinkEvaluation i σ = coLinkProjection i σ ≫ i := by
  rw [coLinkEvaluation, ← simplicialUndercategoryProjection_homEquiv, pullback.condition]

private theorem oppositeUndercategory_projection (σ : S ⟶ B) :
    (simplicialUndercategoryOpIso σ).hom ≫ simplicialOvercategoryProjection ((O).map σ) =
      (O).map (simplicialUndercategoryProjection σ) := by
  rw [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← simplicialOvercategoryIsoShared_projection ((O).map σ), Iso.inv_hom_id_assoc,
    joinExtensionsOpIso_projection]
  change (O).map (simplicialUndercategoryIsoShared σ).hom ≫ (O).map (joinExtensionsProjection σ) = _
  rw [← (O).map_comp, simplicialUndercategoryIsoShared_projection]

private abbrev joinOpIso (X Y : SSet.{u}) :
    (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  simplicialJoinOpIso X Y

set_option backward.isDefEq.respectTransparency false in
private theorem joinOpInv_naturality {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    joinMap ((O).map g) ((O).map f) ≫ (joinOpIso X' Y').inv =
      (joinOpIso X Y).inv ≫ (O).map (joinMap f g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (simplicialJoinOpIso_naturality f g).symm

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeUndercategory_homEquiv (σ : S ⟶ B) (g : T ⟶ simplicialUndercategory σ) :
    (simplicialOvercategoryHomEquiv ((O).map σ) T.op
      ((O).map g ≫ (simplicialUndercategoryOpIso σ).hom)).val =
      (joinOpIso S T).inv ≫ (O).map (simplicialUndercategoryHomEquiv σ T g).val := by
  let a := (simplicialUndercategoryHomEquiv σ T g).val
  let b := (joinOpIso S T).inv ≫ (O).map a
  have hb : simplicialJoinInr T.op S.op ≫ b = (O).map σ := by
    have h : simplicialJoinInr T.op S.op ≫ (joinOpIso S T).inv =
        (O).map (simplicialJoinInl S T) := by
      rw [Iso.comp_inv_eq]
      exact (simplicialJoinOpIso_inl S T).symm
    dsimp only [b]
    rw [← Category.assoc, h, ← (O).map_comp,
      (simplicialUndercategoryHomEquiv σ T g).property]
  let e := (simplicialJoinUnderRightAdjunction S.op).homEquiv T.op (Under.mk ((O).map σ))
  have h : ((O).map g ≫ (simplicialUndercategoryOpIso σ).hom) ≫
      (simplicialOvercategoryIsoShared ((O).map σ)).hom = e (Under.homMk b hb) := by
    simp only [simplicialUndercategoryOpIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro y
    apply Under.UnderMorphism.ext
    let k : SSet.stdSimplex.obj d.unop ⟶ T := SSet.yonedaEquiv.symm (SSet.opObjEquiv y)
    let j := (SSet.stdSimplex.opIso d.unop).inv
    have hj : SSet.yonedaEquiv (j ≫ (O).map k) = y := by
      rw [yonedaEquiv_map_op, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [show y = SSet.yonedaEquiv (j ≫ (O).map k) from hj.symm]
    have hright := simplicialJoinUnderRight_homEquiv_app_right
      (U := T.op) (p := Under.mk ((O).map σ)) (Under.homMk b hb) d
      (SSet.yonedaEquiv (j ≫ (O).map k))
    change ((e (Under.homMk b hb)).app d (SSet.yonedaEquiv (j ≫ (O).map k))).right =
      _ at hright
    refine Eq.trans ?_ hright.symm
    rw [Equiv.symm_apply_apply]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
      joinExtensionsOpIso_hom_app_right]
    have hk : SSet.opObjEquiv (SSet.yonedaEquiv (j ≫ (O).map k)) = SSet.yonedaEquiv k := by
      rw [yonedaEquiv_map_op, Equiv.apply_symm_apply]
    let t := SSet.yonedaEquiv (j ≫ (O).map k)
    have hg : SSet.opObjEquiv
        (((O).map (simplicialUndercategoryIsoShared σ).hom).app d (((O).map g).app d t)) =
        (simplicialUndercategoryIsoShared σ).hom.app d (SSet.yonedaEquiv (k ≫ g)) := by
      calc
        _ = (simplicialUndercategoryIsoShared σ).hom.app d
              (g.app d (SSet.opObjEquiv t)) := rfl
        _ = (simplicialUndercategoryIsoShared σ).hom.app d (g.app d (SSet.yonedaEquiv k)) :=
          congrArg (fun z ↦ (simplicialUndercategoryIsoShared σ).hom.app d (g.app d z)) hk
        _ = _ := congrArg (fun z ↦ (simplicialUndercategoryIsoShared σ).hom.app d z)
          (SSet.yonedaEquiv_comp k g).symm
    refine (congrArg (fun w ↦ (oppositeUnderJoinSimplexIso S d.unop).inv ≫ (O).map w.right)
      hg).trans ?_
    rw [simplicialUndercategoryIsoShared_hom_app_right,
      ← simplicialUndercategoryHomEquiv_stdSimplex_right, simplicialUndercategoryHomEquiv_naturality]
    change (oppositeUnderJoinSimplexIso S d.unop).inv ≫ (O).map (joinMap (𝟙 S) k ≫ a) =
      joinMap (j ≫ (O).map k) (𝟙 S.op) ≫ b
    have hn := joinOpInv_naturality (𝟙 S) k
    rw [CategoryTheory.Functor.map_id] at hn
    have hjk : joinMap (j ≫ (O).map k) (𝟙 S.op) =
        joinMap j (𝟙 S.op) ≫ joinMap ((O).map k) (𝟙 S.op) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    calc
      _ = joinMap j (𝟙 S.op) ≫
            ((joinOpIso S _).inv ≫ (O).map (joinMap (𝟙 S) k)) ≫ (O).map a := by
        rw [(O).map_comp, oppositeUnderJoinSimplexIso, Iso.trans_inv,
          CategoryTheory.Functor.mapIso_inv]
        change (joinMap j (𝟙 S.op) ≫ (joinOpIso S _).inv) ≫
            (O).map (joinMap (𝟙 S) k) ≫ (O).map a = _
        simp only [Category.assoc]
      _ = _ := by rw [← hn, Category.assoc, ← Category.assoc (joinMap j _), ← hjk]
  rw [← simplicialOvercategoryIsoShared_homEquiv, h]
  exact congrArg Under.Hom.right (e.symm_apply_apply (Under.homMk b hb))


/-- The vertices selected for the full subcategory in the opposite simplicial set. -/
def oppositeObjectProperty (P : ObjectProperty B.HomotopyCategory) :
    ObjectProperty B.op.HomotopyCategory :=
  fun x ↦ P (SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv x)))

@[simp]
theorem oppositeObjectProperty_mk (P : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :
    oppositeObjectProperty P (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm x)) ↔
      P (SSet.HomotopyCategory.mk x) := by
  change P (SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm x))) ↔ _
  rw [Equiv.apply_symm_apply]

private theorem rev_map_rev {n m : SimplexCategory} (v : n ⟶ m) :
    SimplexCategory.rev.map (SimplexCategory.rev.map v) = v := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro a
  rw [SimplexCategory.rev_map_apply, SimplexCategory.rev_map_apply, Fin.rev_rev, Fin.rev_rev]

private theorem mem_fullSubcategory_opposite (P : ObjectProperty B.HomotopyCategory)
    {d : SimplexCategoryᵒᵖ} (x : B.op.obj d) :
    x ∈ (fullSubcategory B.op (oppositeObjectProperty P)).obj d ↔
      SSet.opObjEquiv x ∈ (fullSubcategory B P).obj d := by
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  change (∀ v : ⦋0⦌ ⟶ d.unop,
    P (SSet.HomotopyCategory.mk (B.map (SimplexCategory.rev.map v).op (SSet.opObjEquiv x)))) ↔ _
  exact ⟨fun h v ↦ by simpa only [rev_map_rev] using h (SimplexCategory.rev.map v),
    fun h v ↦ h (SimplexCategory.rev.map v)⟩

private theorem fullSubcategoryOpposite_range (P : ObjectProperty B.HomotopyCategory) :
    SSet.Subcomplex.range ((O).map (fullSubcategory B P).ι) ≤
      fullSubcategory B.op (oppositeObjectProperty P) := by
  rintro d _ ⟨x, rfl⟩
  rw [mem_fullSubcategory_opposite, SSet.opFunctor_map, Equiv.apply_symm_apply]
  exact (SSet.opObjEquiv x).property

private def fullSubcategoryOppositeHom (P : ObjectProperty B.HomotopyCategory) :
    (fullSubcategory B P : SSet.{u}).op ⟶ (fullSubcategory B.op (oppositeObjectProperty P) : SSet.{u}) :=
  SSet.Subcomplex.lift ((O).map (fullSubcategory B P).ι) (fullSubcategoryOpposite_range P)

private theorem isIso_fullSubcategoryOppositeHom (P : ObjectProperty B.HomotopyCategory) :
    IsIso (fullSubcategoryOppositeHom P) := by
  suffices ∀ d, IsIso ((fullSubcategoryOppositeHom P).app d) by
    exact NatIso.isIso_of_isIso_app _
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    exact congrArg (fun x ↦ SSet.opObjEquiv x.val) h
  · intro y
    exact ⟨SSet.opObjEquiv.symm ⟨SSet.opObjEquiv y.val,
      (mem_fullSubcategory_opposite P y.val).1 y.property⟩, Subtype.ext rfl⟩

/-- Opposite identifies the strict full subcategory with the full subcategory on the
opposite vertices. -/
def fullSubcategoryOppositeIso (P : ObjectProperty B.HomotopyCategory) :
    (fullSubcategory B P : SSet.{u}).op ≅ (fullSubcategory B.op (oppositeObjectProperty P) : SSet.{u}) :=
  letI := isIso_fullSubcategoryOppositeHom P
  asIso (fullSubcategoryOppositeHom P)

@[reassoc (attr := simp)]
theorem fullSubcategoryOppositeIso_hom_ι (P : ObjectProperty B.HomotopyCategory) :
    (fullSubcategoryOppositeIso P).hom ≫ (fullSubcategory B.op (oppositeObjectProperty P)).ι =
      (O).map (fullSubcategory B P).ι :=
  SSet.Subcomplex.lift_ι _ (fullSubcategoryOpposite_range P)


private theorem isIso_overcategoryRestrict {S' : SSet.{u}} (k : S' ⟶ S) [IsIso k]
    (σ : S ⟶ B) : IsIso (simplicialOvercategoryRestrict k (p := σ) rfl) := by
  have := LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict k σ
  have h := simplicialOvercategoryRestrict_isoShared k σ
  exact (MorphismProperty.isomorphisms SSet).arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared σ) (simplicialOvercategoryIsoShared (k ≫ σ))
      h.symm) |>.2 ‹_›

private def oppositeUndercategoryRestrictIso {S' : SSet.{u}} (σ : S ⟶ B)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    (simplicialUndercategory σ).op ≅ simplicialOvercategory σ' := by
  subst σ'
  letI := isIso_overcategoryRestrict k.hom ((O).map σ)
  exact simplicialUndercategoryOpIso σ ≪≫ asIso (simplicialOvercategoryRestrict k.hom rfl)

private theorem oppositeUndercategoryRestrictIso_hom {S' : SSet.{u}} (σ : S ⟶ B)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    (oppositeUndercategoryRestrictIso σ k hk).hom =
      (simplicialUndercategoryOpIso σ).hom ≫ simplicialOvercategoryRestrict k.hom hk := by
  subst σ'
  rfl

private theorem oppositeUndercategoryRestrictIso_projection {S' : SSet.{u}} (σ : S ⟶ B)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    (oppositeUndercategoryRestrictIso σ k hk).hom ≫ simplicialOvercategoryProjection σ' =
      (O).map (simplicialUndercategoryProjection σ) := by
  rw [oppositeUndercategoryRestrictIso_hom, Category.assoc,
    simplicialOvercategoryRestrict_projection, oppositeUndercategory_projection]

private theorem oppositeRelativeLink_isPullback
    {A' S' : SSet.{u}} (i : A ⟶ B) (σ : S ⟶ B)
    (e : A.op ≅ A') {i' : A' ⟶ B.op} (he : e.hom ≫ i' = (O).map i)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    IsPullback ((O).map (pullback.fst (simplicialUndercategoryProjection σ) i) ≫
      (oppositeUndercategoryRestrictIso σ k hk).hom)
      ((O).map (coLinkProjection i σ) ≫ e.hom) (simplicialOvercategoryProjection σ') i' := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact ((IsPullback.of_hasPullback (simplicialUndercategoryProjection σ) i).map (O)).of_iso
    (Iso.refl _) (oppositeUndercategoryRestrictIso σ k hk) e (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans (oppositeUndercategoryRestrictIso_projection σ k hk).symm)
    ((Category.comp_id _).trans he.symm)

/-- The opposite of a relative outgoing comma construction is the incoming
comma construction of the opposite diagrams, including isomorphic presentations
of the fixed source and the original diagram shape. -/
def oppositeRelativeLinkIso {A' S' : SSet.{u}} (i : A ⟶ B) (σ : S ⟶ B)
    (e : A.op ≅ A') {i' : A' ⟶ B.op} (he : e.hom ≫ i' = (O).map i)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    (relativeCoLink i σ).op ≅ relativeLink i' σ' :=
  (oppositeRelativeLink_isPullback i σ e he k hk).isoPullback

@[reassoc]
theorem oppositeRelativeLinkIso_projection {A' S' : SSet.{u}} (i : A ⟶ B) (σ : S ⟶ B)
    (e : A.op ≅ A') {i' : A' ⟶ B.op} (he : e.hom ≫ i' = (O).map i)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    (oppositeRelativeLinkIso i σ e he k hk).hom ≫ linkProjection i' σ' =
      (O).map (coLinkProjection i σ) ≫ e.hom :=
  (oppositeRelativeLink_isPullback i σ e he k hk).isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeRelativeLinkIso_evaluation {A' S' : SSet.{u}} (i : A ⟶ B) (σ : S ⟶ B)
    (e : A.op ≅ A') {i' : A' ⟶ B.op} (he : e.hom ≫ i' = (O).map i)
    (k : S' ≅ S.op) {σ' : S' ⟶ B.op} (hk : k.hom ≫ (O).map σ = σ') :
    joinMap (oppositeRelativeLinkIso i σ e he k hk).hom (𝟙 S') ≫ linkEvaluation i' σ' =
      joinMap (𝟙 (relativeCoLink i σ).op) k.hom ≫
        (joinOpIso S (relativeCoLink i σ)).inv ≫ (O).map (coLinkEvaluation i σ) := by
  rw [linkEvaluation_on_probe, oppositeRelativeLinkIso,
    (oppositeRelativeLink_isPullback i σ e he k hk).isoPullback_hom_fst,
    oppositeUndercategoryRestrictIso_hom, ← Category.assoc
      ((O).map (pullback.fst (simplicialUndercategoryProjection σ) i)),
    simplicialOvercategoryHomEquiv_restrict, oppositeUndercategory_homEquiv, coLinkEvaluation]


/-- A joined left cone is a relative limit when its opposite cocone is a relative
colimit over the opposite of the same structure map. -/
@[expose]
def IsRelativeLimitDiagram {K : SSet.{u}} (p : D ⟶ E) (c : simplicialLeftCone K ⟶ D) : Prop :=
  IsRelativeColimitDiagram ((O).map p) (oppositeLimitConeDiagram c)

variable (P : ObjectProperty B.HomotopyCategory)

/-- The comma simplicial set of arrows from `x` to the full subcategory on `P`. -/
abbrev rightCommaLink (x : B _⦋0⦌) : SSet.{u} :=
  relativeCoLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)

/-- The left cone obtained by evaluating the actual outgoing comma diagram. -/
abbrev inducedRightCommaCone (F : B ⟶ D) (x : B _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D :=
  coLinkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F

variable (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D) (p : D ⟶ E) (G : B ⟶ E)

/-- A limiting left cone on the outgoing comma diagram over the fixed base. -/
structure IsRelativeCommaLimit {x : B _⦋0⦌} (c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D) :
    Prop where
  prefix_eq : simplicialJoinInr _ _ ≫ c =
    coLinkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F₀
  base_eq : c ≫ p = inducedRightCommaCone P G x
  isLimit : IsRelativeLimitDiagram p c

/-- The original diagram has a relative comma limit over every ambient vertex. -/
@[expose]
def HasRelativeCommaLimits : Prop :=
  ∀ x : B _⦋0⦌, ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D, IsRelativeCommaLimit P F₀ p G c

/-- **HTT Remark 4.3.2.18.** A strict extension over the base is pointwise
relative right Kan if each induced outgoing comma cone is limiting. -/
structure IsPointwiseRelativeRightKanExtension (F : B ⟶ D) : Prop where
  prefix_eq : (fullSubcategory B P).ι ≫ F = F₀
  base_eq : F ≫ p = G
  pointwise : ∀ x : B _⦋0⦌, IsRelativeLimitDiagram p (inducedRightCommaCone P F x)

/-- The opposite of the original diagram, expressed on the full opposite subcategory. -/
def oppositeFullSubcategoryDiagram :
    (fullSubcategory B.op (oppositeObjectProperty P) : SSet.{u}) ⟶ D.op :=
  (fullSubcategoryOppositeIso P).inv ≫ (O).map F₀

private theorem oppositePoint (x : B _⦋0⦌) :
    (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ (O).map (SSet.yonedaEquiv.symm x) =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_map_op, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The ordinary opposite of the outgoing comma simplicial set identifies with
the incoming comma simplicial set at the opposite vertex. -/
def oppositeRightCommaLinkIso (x : B _⦋0⦌) :
    (rightCommaLink P x).op ≅ commaLink (oppositeObjectProperty P) (SSet.opObjEquiv.symm x) :=
  oppositeRelativeLinkIso (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)
    (fullSubcategoryOppositeIso P) (fullSubcategoryOppositeIso_hom_ι P)
    (SSet.stdSimplex.opIso.{u} ⦋0⦌).symm (oppositePoint x)

/-- The comma cone identification over the isomorphism reversing the entire joined shape. -/
def oppositeRightCommaConeIso (x : B _⦋0⦌) :
    (simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x)).op ≅
      simplicialJoin (commaLink (oppositeObjectProperty P) (SSet.opObjEquiv.symm x)) (Δ[0] : SSet.{u}) :=
  simplicialLeftConeOpIso (rightCommaLink P x) ≪≫
    simplicialRightConeFunctor.mapIso (oppositeRightCommaLinkIso P x)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends the actual incoming comma evaluation to the opposite
of the actual outgoing comma evaluation. -/
theorem oppositeRightCommaConeIso_evaluation (x : B _⦋0⦌) :
    (oppositeRightCommaConeIso P x).hom ≫
      linkEvaluation (fullSubcategory B.op (oppositeObjectProperty P)).ι
        (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x)) =
    (O).map (coLinkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)) := by
  let e := oppositeRightCommaLinkIso P x
  have h := oppositeRelativeLinkIso_evaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)
    (fullSubcategoryOppositeIso P) (fullSubcategoryOppositeIso_hom_ι P)
    (SSet.stdSimplex.opIso.{u} ⦋0⦌).symm (oppositePoint x)
  rw [oppositeRightCommaConeIso, Iso.trans_hom, Category.assoc]
  change (simplicialLeftConeOpIso (rightCommaLink P x)).hom ≫
    joinMap e.hom (𝟙 (Δ[0] : SSet.{u})) ≫ _ = _
  have he : joinMap e.hom (𝟙 (Δ[0] : SSet.{u})) ≫
      linkEvaluation (fullSubcategory B.op (oppositeObjectProperty P)).ι
        (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x)) = _ := h
  refine (congrArg ((simplicialLeftConeOpIso (rightCommaLink P x)).hom ≫ ·) he).trans ?_
  let K := (rightCommaLink P x).op
  let t := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have ht : joinMap (𝟙 K) t.hom ≫ joinMap (𝟙 K) t.inv = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id,
      ← prod_id, CategoryTheory.Functor.map_id]
  let q := joinOpIso (Δ[0] : SSet.{u}) (rightCommaLink P x)
  let f := (O).map (coLinkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x))
  change (q.hom ≫ joinMap (𝟙 K) t.hom) ≫ joinMap (𝟙 K) t.inv ≫ q.inv ≫ f = f
  rw [Category.assoc, reassoc_of% ht, Iso.hom_inv_id_assoc]

/-- Reverse a left comma cone by reversing both its simplicial map and its joined shape. -/
def oppositeRightCommaCone {x : B _⦋0⦌}
    (c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D) :
    simplicialJoin (commaLink (oppositeObjectProperty P) (SSet.opObjEquiv.symm x)) (Δ[0] : SSet.{u}) ⟶ D.op :=
  (oppositeRightCommaConeIso P x).inv ≫ (O).map c

@[reassoc]
theorem oppositeRightCommaCone_postcomp {x : B _⦋0⦌}
    (c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D) (f : D ⟶ E) :
    oppositeRightCommaCone P (c ≫ f) = oppositeRightCommaCone P c ≫ (O).map f := by
  simp only [oppositeRightCommaCone, CategoryTheory.Functor.map_comp, Category.assoc]

theorem oppositeRightCommaCone_induced (F : B ⟶ D) (x : B _⦋0⦌) :
    oppositeRightCommaCone P (inducedRightCommaCone P F x) =
      inducedCommaCone (oppositeObjectProperty P) ((O).map F) (SSet.opObjEquiv.symm x) := by
  rw [inducedRightCommaCone, oppositeRightCommaCone_postcomp, oppositeRightCommaCone,
    ← oppositeRightCommaConeIso_evaluation P x, Iso.inv_hom_id_assoc]

theorem IsPointwiseRelativeRightKanExtension.hasRelativeCommaLimits {F : B ⟶ D}
    (hF : IsPointwiseRelativeRightKanExtension P F₀ p G F) : HasRelativeCommaLimits P F₀ p G := by
  intro x
  refine ⟨inducedRightCommaCone P F x, ?_, ?_, hF.pointwise x⟩
  · rw [inducedRightCommaCone, coLinkEvaluation_inr_assoc, hF.prefix_eq]
  · rw [inducedRightCommaCone, Category.assoc, hF.base_eq]


set_option backward.isDefEq.respectTransparency false in
private theorem oppositeRightCommaCone_prefix {x : B _⦋0⦌}
    (c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D) :
    simplicialJoinInl _ _ ≫ oppositeRightCommaCone P c =
      (oppositeRightCommaLinkIso P x).inv ≫ (O).map (simplicialJoinInr _ _ ≫ c) := by
  rw [oppositeRightCommaCone, oppositeRightCommaConeIso, Iso.trans_inv, Functor.mapIso_inv]
  change simplicialJoinInl _ _ ≫ joinMap (oppositeRightCommaLinkIso P x).inv (𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialLeftConeOpIso (rightCommaLink P x)).inv ≫ (O).map c = _
  rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc]
  exact congrArg ((oppositeRightCommaLinkIso P x).inv ≫ ·)
    ((simplicialLeftConeOpIso_inv_diagram_assoc (rightCommaLink P x) _).trans
      ((O).map_comp _ _).symm)

private theorem oppositeRightCommaLink_projection (x : B _⦋0⦌) :
    linkProjection (fullSubcategory B.op (oppositeObjectProperty P)).ι
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x)) ≫ oppositeFullSubcategoryDiagram P F₀ =
    (oppositeRightCommaLinkIso P x).inv ≫
      (O).map (coLinkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F₀) := by
  let e := oppositeRightCommaLinkIso P x
  have he := oppositeRelativeLinkIso_projection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)
    (fullSubcategoryOppositeIso P) (fullSubcategoryOppositeIso_hom_ι P)
    (SSet.stdSimplex.opIso.{u} ⦋0⦌).symm (oppositePoint x)
  change e.hom ≫ _ = _ at he
  rw [oppositeFullSubcategoryDiagram, CategoryTheory.Functor.map_comp, ← cancel_epi e.hom,
    Iso.hom_inv_id_assoc, ← Category.assoc e.hom, he, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The relative limit condition on an outgoing comma cone corresponds to
the relative colimit condition on its opposite incoming cone. -/
theorem isRelativeLimitDiagram_iff_oppositeRightCommaCone [E.Quasicategory]
    [SSet.InnerFibration p] {x : B _⦋0⦌}
    (c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D) :
    IsRelativeLimitDiagram p c ↔ IsRelativeColimitDiagram ((O).map p) (oppositeRightCommaCone P c) := by
  let : E.op.Quasicategory := quasicategory_op
  let : SSet.InnerFibration ((O).map p) := (SSet.innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (SSet.mem_innerFibrations p))
  let : D.op.Quasicategory := SSet.quasicategory_of_innerFibration ((O).map p)
  have he : oppositeRightCommaCone P c =
      joinMap (oppositeRightCommaLinkIso P x).inv (𝟙 (Δ[0] : SSet.{u})) ≫ oppositeLimitConeDiagram c := by
    rw [oppositeRightCommaCone, oppositeRightCommaConeIso, Iso.trans_inv,
      CategoryTheory.Functor.mapIso_inv, oppositeLimitConeDiagram, Category.assoc]
    rfl
  change IsRelativeColimitDiagram ((O).map p) (oppositeLimitConeDiagram c) ↔ _
  rw [he]
  let q := oppositeLimitConeDiagram c
  let e := (oppositeRightCommaLinkIso P x).inv
  rw [isRelativeColimitDiagram_iff_rlp, isRelativeColimitDiagram_iff_rlp]
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ q
    ((O).map p)).symm.trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      ((O).map p) (isCofinal_of_isIso e) q).trans
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _
      (joinMap e (𝟙 (Δ[0] : SSet.{u})) ≫ q) ((O).map p)))

set_option backward.isDefEq.respectTransparency false in
/-- The cone comparison preserves and reflects the two strict triangles as
well as the relative universal property. -/
theorem isRelativeCommaLimit_iff_opposite [E.Quasicategory] [SSet.InnerFibration p]
    {x : B _⦋0⦌} (c : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ D) :
    IsRelativeCommaLimit P F₀ p G c ↔
      IsRelativeCommaColimit (oppositeObjectProperty P) (oppositeFullSubcategoryDiagram P F₀)
        ((O).map p) ((O).map G) (oppositeRightCommaCone P c) := by
  have hprefix :
      (simplicialJoinInl _ _ ≫ oppositeRightCommaCone P c =
        linkProjection (fullSubcategory B.op (oppositeObjectProperty P)).ι
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x)) ≫ oppositeFullSubcategoryDiagram P F₀) ↔
      (simplicialJoinInr _ _ ≫ c =
        coLinkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F₀) := by
    rw [oppositeRightCommaCone_prefix, oppositeRightCommaLink_projection, cancel_epi]
    exact ⟨fun h ↦ SSet.opEquivalence.functor.map_injective h, congrArg (O).map⟩
  have hbase : (oppositeRightCommaCone P c ≫ (O).map p = inducedCommaCone (oppositeObjectProperty P)
        ((O).map G) (SSet.opObjEquiv.symm x)) ↔ (c ≫ p = inducedRightCommaCone P G x) := by
    rw [← oppositeRightCommaCone_induced P G x, ← oppositeRightCommaCone_postcomp,
      oppositeRightCommaCone, oppositeRightCommaCone, cancel_epi]
    exact ⟨fun h ↦ SSet.opEquivalence.functor.map_injective h, congrArg (O).map⟩
  have huniv := isRelativeLimitDiagram_iff_oppositeRightCommaCone P p c
  exact ⟨fun h ↦ ⟨hprefix.2 h.prefix_eq, hbase.2 h.base_eq, huniv.1 h.isLimit⟩,
    fun h ↦ ⟨hprefix.1 h.prefix_eq, hbase.1 h.base_eq, huniv.2 h.isColimit⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeRightCommaCone_surjective (x : B _⦋0⦌) :
    Function.Surjective (oppositeRightCommaCone P (D := D) (x := x)) := by
  intro c
  let e := oppositeRightCommaConeIso P x
  obtain ⟨q, hq⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective (e.hom ≫ c)
  change (O).map q = _ at hq
  refine ⟨q, ?_⟩
  change e.inv ≫ (O).map q = c
  rw [hq, Iso.inv_hom_id_assoc]

/-- Pointwise existence of strict relative comma limits is equivalent to
pointwise existence of strict relative comma colimits after opposition. -/
theorem hasRelativeCommaLimits_iff_opposite [E.Quasicategory] [SSet.InnerFibration p] :
    HasRelativeCommaLimits P F₀ p G ↔
      HasRelativeCommaColimits (oppositeObjectProperty P) (oppositeFullSubcategoryDiagram P F₀)
        ((O).map p) ((O).map G) := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    obtain ⟨c, hc⟩ := h x
    exact ⟨oppositeRightCommaCone P c, (isRelativeCommaLimit_iff_opposite P F₀ p G c).1 hc⟩
  · intro h x
    obtain ⟨c, hc⟩ := h (SSet.opObjEquiv.symm x)
    obtain ⟨q, rfl⟩ := oppositeRightCommaCone_surjective P x c
    exact ⟨q, (isRelativeCommaLimit_iff_opposite P F₀ p G q).2 hc⟩

private theorem oppositeFullSubcategoryDiagram_prefix_iff (F : B ⟶ D) :
    ((fullSubcategory B.op (oppositeObjectProperty P)).ι ≫ (O).map F =
      oppositeFullSubcategoryDiagram P F₀) ↔ ((fullSubcategory B P).ι ≫ F = F₀) := by
  rw [oppositeFullSubcategoryDiagram, ← cancel_epi (fullSubcategoryOppositeIso P).hom,
    Iso.hom_inv_id_assoc, ← Category.assoc, fullSubcategoryOppositeIso_hom_ι,
    ← CategoryTheory.Functor.map_comp]
  exact ⟨fun h ↦ SSet.opEquivalence.functor.map_injective h, congrArg (O).map⟩

private theorem oppositeBase_iff (F : B ⟶ D) :
    ((O).map F ≫ (O).map p = (O).map G) ↔ F ≫ p = G := by
  rw [← CategoryTheory.Functor.map_comp]
  exact ⟨fun h ↦ SSet.opEquivalence.functor.map_injective h, congrArg (O).map⟩

/-- A literal right Kan extension over the specified base is precisely the
left Kan extension of the reversed literal diagram over the reversed base. -/
theorem isPointwiseRelativeRightKanExtension_iff_opposite [E.Quasicategory]
    [SSet.InnerFibration p] (F : B ⟶ D) :
    IsPointwiseRelativeRightKanExtension P F₀ p G F ↔
      IsPointwiseRelativeLeftKanExtension (oppositeObjectProperty P)
        (oppositeFullSubcategoryDiagram P F₀) ((O).map p) ((O).map G) ((O).map F) := by
  have hprefix := oppositeFullSubcategoryDiagram_prefix_iff P F₀ F
  have hbase := oppositeBase_iff p G F
  constructor
  · intro h
    refine ⟨hprefix.2 h.prefix_eq, hbase.2 h.base_eq, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [← oppositeRightCommaCone_induced P F x]
    exact (isRelativeLimitDiagram_iff_oppositeRightCommaCone P p _).1 (h.pointwise x)
  · intro h
    refine ⟨hprefix.1 h.prefix_eq, hbase.1 h.base_eq, fun x ↦ ?_⟩
    apply (isRelativeLimitDiagram_iff_oppositeRightCommaCone P p _).2
    rw [oppositeRightCommaCone_induced]
    exact h.pointwise (SSet.opObjEquiv.symm x)


private theorem vertexAt_zero (x : B _⦋0⦌) : vertexAt x 0 = SSet.HomotopyCategory.mk x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  simp [vertexAt, h]

/-- Simplicial opposition preserves whether a fixed vertex belongs to the full subcategory. -/
@[simp]
theorem oppositeObjectProperty_vertexAt (x : B _⦋0⦌) :
    oppositeObjectProperty P (vertexAt (SSet.opObjEquiv.symm x) 0) ↔ P (vertexAt x 0) := by
  rw [vertexAt_zero, vertexAt_zero, oppositeObjectProperty_mk]

/-- At an included vertex every strict extension induces a relative comma limit. -/
theorem isRelativeLimitDiagram_inducedRightCommaCone_of_included [B.Quasicategory]
    [E.Quasicategory] [SSet.InnerFibration p] (F : B ⟶ D) (x : B _⦋0⦌)
    (hx : P (vertexAt x 0)) : IsRelativeLimitDiagram p (inducedRightCommaCone P F x) := by
  let : B.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let : SSet.InnerFibration ((O).map p) := (SSet.innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (SSet.mem_innerFibrations p))
  apply (isRelativeLimitDiagram_iff_oppositeRightCommaCone P p _).2
  rw [oppositeRightCommaCone_induced]
  exact isRelativeColimitDiagram_inducedCommaCone_of_included (p := (O).map p) ((O).map F)
    (SSet.opObjEquiv.symm x) ((oppositeObjectProperty_vertexAt P x).2 hx)

private def oppositeOutsideVertexEquiv :
    OutsideVertex P ≃ OutsideVertex (oppositeObjectProperty P) :=
  SSet.opObjEquiv.symm.subtypeEquiv (fun x ↦ (not_congr (oppositeObjectProperty_vertexAt P x)).symm)

private theorem categoricalFibrations_op (hp : SSet.categoricalFibrations p) :
    SSet.categoricalFibrations ((O).map p) := by
  intro A₁ B₁ i hi
  let : Mono i := hi.1
  exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
    (hp _ ⟨inferInstanceAs (Mono (SSet.opEquivalence.functor.map i)),
      (SSet.categoricalEquivalences_op_iff i).2 hi.2⟩)

private theorem oppositeFullSubcategoryDiagram_base
    (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G) :
    oppositeFullSubcategoryDiagram P F₀ ≫ (O).map p =
      (fullSubcategory B.op (oppositeObjectProperty P)).ι ≫ (O).map G := by
  rw [oppositeFullSubcategoryDiagram, Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, ← fullSubcategoryOppositeIso_hom_ι, Category.assoc,
    Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The strict extension may be chosen to retain each prescribed relative comma
limit at the outside vertices. -/
theorem exists_strictExtension_of_outsideRelativeCommaLimits [B.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (q : ∀ x : OutsideVertex P, simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x.val) ⟶ D)
    (hq : ∀ x : OutsideVertex P, IsRelativeCommaLimit P F₀ p G (q x)) :
    ∃ F : B ⟶ D, (fullSubcategory B P).ι ≫ F = F₀ ∧ F ≫ p = G ∧
      ∀ x : OutsideVertex P, inducedRightCommaCone P F x.val = q x := by
  let : SSet.InnerFibration p :=
    ((SSet.quasicategoryIsofibrations_iff p).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  let : B.op.Quasicategory := quasicategory_op
  let e := oppositeOutsideVertexEquiv P
  let r : OutsideVertexCones (oppositeObjectProperty P) D.op := fun y ↦
    oppositeRightCommaCone P (q (e.symm y))
  have hr (x : OutsideVertex P) : r (e x) = oppositeRightCommaCone P (q x) := by
    rfl
  have hrlim (y : OutsideVertex (oppositeObjectProperty P)) :
      IsRelativeCommaColimit (oppositeObjectProperty P) (oppositeFullSubcategoryDiagram P F₀)
        ((O).map p) ((O).map G) (r y) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (isRelativeCommaLimit_iff_opposite P F₀ p G (q x)).1 (hq x)
  obtain ⟨H, hF, hG, hH⟩ := exists_strictExtension_of_outsideRelativeCommaColimits
    (oppositeObjectProperty P) (oppositeFullSubcategoryDiagram P F₀) ((O).map p) ((O).map G)
    (categoricalFibrations_op p hp) (oppositeFullSubcategoryDiagram_base P F₀ p G h) r hrlim
  obtain ⟨F, rfl⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective H
  refine ⟨F, (oppositeFullSubcategoryDiagram_prefix_iff P F₀ F).1 hF,
    (oppositeBase_iff p G F).1 hG, fun x ↦ ?_⟩
  apply SSet.opEquivalence.functor.map_injective
  apply (cancel_epi (oppositeRightCommaConeIso P x.val).inv).1
  change oppositeRightCommaCone P (inducedRightCommaCone P F x.val) =
    oppositeRightCommaCone P (q x)
  rw [oppositeRightCommaCone_induced]
  exact (hH (e x)).trans (hr x)

/-- **HTT Remark 4.3.2.18**, dual to Lemma 4.3.2.13. A strict pointwise
relative right Kan extension exists exactly when each outgoing comma
diagram has a relative limit over the prescribed base. -/
theorem exists_pointwiseRelativeRightKanExtension_iff [B.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G) :
    (∃ F, IsPointwiseRelativeRightKanExtension P F₀ p G F) ↔ HasRelativeCommaLimits P F₀ p G := by
  let : SSet.InnerFibration p :=
    ((SSet.quasicategoryIsofibrations_iff p).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  let : B.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  refine ⟨fun ⟨_, hF⟩ ↦ hF.hasRelativeCommaLimits P F₀ p G, fun hlim ↦ ?_⟩
  have hop := oppositeFullSubcategoryDiagram_base P F₀ p G h
  obtain ⟨H, hH⟩ := (exists_pointwiseRelativeLeftKanExtension_iff (oppositeObjectProperty P)
    (oppositeFullSubcategoryDiagram P F₀) ((O).map p) ((O).map G) (categoricalFibrations_op p hp) hop).2
    ((hasRelativeCommaLimits_iff_opposite P F₀ p G).1 hlim)
  obtain ⟨F, rfl⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective H
  exact ⟨F, (isPointwiseRelativeRightKanExtension_iff_opposite P F₀ p G F).2 hH⟩

end

end HigherToposTheory.PointwiseKanExtension
