module

public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter2.SimplicialWalkingArrow
import HigherToposTheory.Chapter1.KanComplexes
import LeanFormalizations.Quasicategories.RightMappingTranspose
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
import all HigherToposTheory.Chapter2.RightMappingGeometricCounit

/-!
# The strict fiber of the coherent unstraightening representer

For a specified one-apex correspondence, the coherent nerve slice at its
apex represents marked maps out of the actual relative cone. The strict
fiber is the Q-singular complex of the actual forward Hom, as in the
construction on [IAS HTT pp. 73–74](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=91)
and the fiber formula of [Remark 2.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=95).
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (rightMappingSingular rightMappingAdjoint_vertex
  rightMappingRealizationProjection
  projectionMate toKanHomotopyCategory HasSimplicialHomotopyInverse isIso_toKanHomotopyCategory_map_iff_of_kan
  isIso_map_projectionMate isIso_map_rightMappingRealizationProjection
  simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}} {D : SmallSimplicialCategory.{u}}

/-- The map of the point simplex selecting the original object of the coherent nerve. -/
abbrev coherentUnstraighteningNervePoint (a : D) : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D :=
  SSet.const ((coherentNerveVertexEquiv D).symm a)

/-- The actual pulled-back nerve slice for a specified apex and old-base map. -/
@[expose] def coherentUnstraightening (φ : coherentRealization.obj S ⟶ D) (a : D) : Over S :=
  (Over.pullback ((coherentRealizationAdjunction.homEquiv S D) φ)).obj
    (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)))

/-- The object of the correspondence selected by the original vertex. -/
abbrev coherentUnstraighteningLabel (φ : coherentRealization.obj S ⟶ D) (s : S _⦋0⦌) : D :=
  φ.obj (vertex coherentRealization coherentRealizationObjectsIso s)

private theorem coherentTranspose_vertex (φ : coherentRealization.obj S ⟶ D) (s : S _⦋0⦌) :
    ((coherentRealizationAdjunction.homEquiv S D) φ).app (op ⦋0⦌) s =
      (coherentNerveVertexEquiv D).symm (coherentUnstraighteningLabel φ s) := by
  apply (coherentNerveVertexEquiv D).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_apply]
  have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
    ((coherentRealizationAdjunction.homEquiv S D) φ) (a := s) rfl
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The transpose sends the point at an original vertex to the nerve point
of the original label. -/
theorem coherentTranspose_point (φ : coherentRealization.obj S ⟶ D) (s : S _⦋0⦌) :
    (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ (coherentRealizationAdjunction.homEquiv S D) φ =
      coherentUnstraighteningNervePoint (coherentUnstraighteningLabel φ s) := by
  rw [SSet.const_comp, coherentTranspose_vertex]

/-- The strict pullback over the specified vertex of the original base. -/
abbrev coherentUnstraighteningFiber (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌) : SSet.{u} :=
  pullback (coherentUnstraightening φ a).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)

/-- Pullback pasting identifies the strict fiber with the right mapping space
between the specified nerve vertices. -/
def coherentUnstraighteningFiberRightMappingIso (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌) :
    coherentUnstraighteningFiber φ a s ≅
      rightMappingSpace ((coherentNerveVertexEquiv D).symm (coherentUnstraighteningLabel φ s))
        ((coherentNerveVertexEquiv D).symm a) :=
  pullbackLeftPullbackSndIso (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
    ((coherentRealizationAdjunction.homEquiv S D) φ) (SSet.const s) ≪≫
      pullback.congrHom rfl (coherentTranspose_point φ s)

set_option backward.isDefEq.respectTransparency false in
/-- The strict-fiber restriction uses the original two pullback projections. -/
theorem coherentUnstraighteningFiber_restriction (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌) :
    (coherentUnstraighteningFiberRightMappingIso φ a s).hom ≫
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel φ s)) =
      pullback.fst (coherentUnstraightening φ a).hom (SSet.const s) ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv S D) φ) := by
  unfold coherentUnstraighteningFiberRightMappingIso
  simp only [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_fst,
    Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same strict-fiber restriction retains the actual point projection. -/
theorem coherentUnstraighteningFiber_restriction_point (φ : coherentRealization.obj S ⟶ D)
    (a : D) (s : S _⦋0⦌) :
    (coherentUnstraighteningFiberRightMappingIso φ a s).hom ≫
      pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel φ s)) =
      pullback.snd (coherentUnstraightening φ a).hom (SSet.const s) := by
  unfold coherentUnstraighteningFiberRightMappingIso
  simp only [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_snd,
    Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]
  rfl

/-- The strict fiber of the specified coherent unstraightening is the
Q-singular complex of the actual forward Hom. -/
def coherentUnstraighteningFiberIso (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌) :
    coherentUnstraighteningFiber φ a s ≅
      (rightMappingSingular coherentRealizationObjectsIso).obj (coherentUnstraighteningLabel φ s ⟶[SSet.{u}] a) :=
  coherentUnstraighteningFiberRightMappingIso φ a s ≪≫
    coherentNerveRightMappingIsoOfObjects (coherentUnstraighteningLabel φ s) a

/-- The strict-fiber isomorphism first restricts to the right mapping space, then
identifies that strict space with the actual Q-singular complex. -/
theorem coherentUnstraighteningFiberIso_hom (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌) :
    (coherentUnstraighteningFiberIso φ a s).hom =
      (coherentUnstraighteningFiberRightMappingIso φ a s).hom ≫
        (coherentNerveRightMappingIsoOfObjects (coherentUnstraighteningLabel φ s) a).hom := by
  rw [coherentUnstraighteningFiberIso, Iso.trans_hom]

variable {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}

/-- The original apex in the coherent realization of the simplicial cone. -/
abbrev coherentConeVertex (X : SSet.{u}) : coherentRealization.obj (simplicialJoin X (Δ[0] : SSet.{u})) :=
  vertex coherentRealization coherentRealizationObjectsIso
    (SSet.yonedaEquiv (simplicialJoinInr X (Δ[0] : SSet.{u})))

/-- The actual enriched pushout used to define straightening in HTT §2.2.1. -/
@[expose] def coherentRelativeCone (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    SmallSimplicialCategory.{u} :=
  pushout (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))) (coherentRealization.map p ≫ φ)

/-- The inclusion of the chosen old base in the actual relative cone. -/
abbrev coherentRelativeConeBase (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    B ⟶ coherentRelativeCone p φ :=
  pushout.inr (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))) (coherentRealization.map p ≫ φ)

/-- The image of the original cone vertex in the actual relative cone. -/
abbrev coherentRelativeConeApex (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) : coherentRelativeCone p φ :=
  (pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
    (coherentRealization.map p ≫ φ)).obj (coherentConeVertex X)

private abbrev unstraighteningJoinExtensions (p : X ⟶ S) (ψ : coherentRealization.obj S ⟶ D) (a : D) :=
  {g : simplicialJoin X (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D //
    simplicialJoinInl X (Δ[0] : SSet.{u}) ≫ g =
      p ≫ (coherentRealizationAdjunction.homEquiv S D) ψ ∧
    simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ g = coherentUnstraighteningNervePoint a}

set_option backward.isDefEq.respectTransparency false in
private def coherentUnstraighteningJoinEquiv (p : X ⟶ S) (ψ : coherentRealization.obj S ⟶ D) (a : D) :
    (Over.mk p ⟶ coherentUnstraightening ψ a) ≃ unstraighteningJoinExtensions p ψ a := by
  let b := (coherentRealizationAdjunction.homEquiv S D) ψ
  let t := coherentUnstraighteningNervePoint a
  let π := simplicialOvercategoryProjection t
  let e := simplicialOvercategoryHomEquiv t X
  refine {
    toFun := fun m ↦ ⟨(e (m.left ≫ pullback.fst π b)).val, ?_, (e _).property⟩
    invFun := fun g ↦
      Over.homMk (pullback.lift (e.symm ⟨g.val, g.property.2⟩) p ?_) (pullback.lift_snd _ _ _)
    left_inv := ?_
    right_inv := ?_ }
  · rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun f ↦ f ≫ b) (Over.w m)
  · change e.symm ⟨g.val, g.property.2⟩ ≫ simplicialOvercategoryProjection t = p ≫ b
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact g.property.1
  · intro m
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift (e.symm ⟨(e (m.left ≫ pullback.fst π b)).val, _⟩) p _ ≫
        pullback.fst π b = m.left ≫ pullback.fst π b
      rw [pullback.lift_fst, Equiv.symm_apply_apply]
    · change pullback.lift _ p _ ≫ pullback.snd π b = m.left ≫ pullback.snd π b
      rw [pullback.lift_snd]
      exact (Over.w m).symm
  · intro g
    apply Subtype.ext
    change (e (pullback.lift _ _ _ ≫ pullback.fst _ _)).val = _
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem coherentJoinAdjoint_apex (a : D)
    (g : simplicialJoin X (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    ((coherentRealizationAdjunction.homEquiv _ D).symm g).obj (coherentConeVertex X) = a ↔
      simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ g = coherentUnstraighteningNervePoint a := by
  have h := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction g
    (a := SSet.yonedaEquiv (simplicialJoinInr X (Δ[0] : SSet.{u})))
    (x := SSet.yonedaEquiv (simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ g)) (SSet.yonedaEquiv_comp _ _).symm
  rw [← coherentNerveVertexEquiv_apply] at h
  rw [h]
  constructor
  · intro hEq
    apply SSet.yonedaEquiv.injective
    change _ = SSet.yonedaEquiv (SSet.const _)
    rw [SSet.yonedaEquiv_const]
    exact (coherentNerveVertexEquiv D).injective (hEq.trans ((coherentNerveVertexEquiv D).apply_symm_apply a).symm)
  · intro hEq
    rw [hEq]
    change coherentNerveVertexEquiv D (SSet.yonedaEquiv (SSet.const _)) = _
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

private def coherentJoinAdjointEquiv (p : X ⟶ S) (ψ : coherentRealization.obj S ⟶ D) (a : D) :
    unstraighteningJoinExtensions p ψ a ≃
      {F : coherentRealization.obj (simplicialJoin X (Δ[0] : SSet.{u})) ⟶ D //
        coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫ F =
          coherentRealization.map p ≫ ψ ∧ F.obj (coherentConeVertex X) = a} := by
  refine (coherentRealizationAdjunction.homEquiv _ D).symm.subtypeEquiv fun g ↦ ?_
  apply and_congr
  · rw [← coherentRealizationAdjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_eq,
      coherentRealizationAdjunction.homEquiv_naturality_left]
  · exact (coherentJoinAdjoint_apex a g).symm

set_option backward.isDefEq.respectTransparency false in
private def coherentRelativeConeDescEquiv (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (a : D) :
    {F : coherentRealization.obj (simplicialJoin X (Δ[0] : SSet.{u})) ⟶ D //
        coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫ F =
          coherentRealization.map p ≫ (φ ≫ i) ∧ F.obj (coherentConeVertex X) = a} ≃
      {F : coherentRelativeCone p φ ⟶ D //
        coherentRelativeConeBase p φ ≫ F = i ∧ F.obj (coherentRelativeConeApex p φ) = a} := by
  let f := coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))
  let g := coherentRealization.map p ≫ φ
  refine {
    toFun := fun F ↦ ⟨pushout.desc F.val i (F.property.1.trans (Category.assoc _ _ _).symm), ?_, ?_⟩
    invFun := fun F ↦ ⟨pushout.inl f g ≫ F.val, ?_, F.property.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact pushout.inr_desc _ _ _
  · change (pushout.inl f g ≫ pushout.desc _ _ _).obj (coherentConeVertex X) = _
    rw [pushout.inl_desc]
    exact F.property.2
  · rw [pushout.condition_assoc, F.property.1, Category.assoc]
  · intro F
    apply Subtype.ext
    exact pushout.inl_desc _ _ _
  · intro F
    apply Subtype.ext
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact (pushout.inr_desc _ _ _).trans F.property.1.symm

/-- Maps over the base into the actual pullback correspond to enriched maps
out of the relative cone with the old-base map and the apex prescribed. -/
def coherentUnstraighteningHomEquiv (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :
    (Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) ≃
      {F : coherentRelativeCone p φ ⟶ D //
        coherentRelativeConeBase p φ ≫ F = i ∧ F.obj (coherentRelativeConeApex p φ) = a} :=
  (coherentUnstraighteningJoinEquiv p (φ ≫ i) a).trans
    ((coherentJoinAdjointEquiv p (φ ≫ i) a).trans (coherentRelativeConeDescEquiv p φ i a))


set_option backward.isDefEq.respectTransparency false in
/-- A map over the base acts on the free factor of the actual relative cone. -/
def coherentRelativeConeMap {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) (φ : coherentRealization.obj S ⟶ B) :
    coherentRelativeCone p φ ⟶ coherentRelativeCone q φ := by
  refine pushout.desc (coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
    pushout.inl _ _) (coherentRelativeConeBase q φ) ?_
  have hJoin : simplicialJoinInl X (Δ[0] : SSet.{u}) ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) =
      f ≫ simplicialJoinInl Y (Δ[0] : SSet.{u}) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality f (𝟙 (Δ[0] : SSet.{u}))
  have hmap : coherentRealization.map f ≫ (coherentRealization.map q ≫ φ) = coherentRealization.map p ≫ φ := by
    rw [← Category.assoc, ← coherentRealization.map_comp, h]
  rw [← Category.assoc, ← coherentRealization.map_comp, hJoin, coherentRealization.map_comp,
    Category.assoc, pushout.condition, ← Category.assoc, hmap]

/-- On the free leg, the cone map is induced by the original join map. -/
theorem coherentRelativeConeMap_coneLeg {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) (φ : coherentRealization.obj S ⟶ B) :
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))) (coherentRealization.map p ≫ φ) ≫
      coherentRelativeConeMap f h φ =
      coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

/-- The cone map preserves the chosen inclusion of the old base. -/
theorem coherentRelativeConeMap_base {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) (φ : coherentRealization.obj S ⟶ B) :
    coherentRelativeConeBase p φ ≫ coherentRelativeConeMap f h φ = coherentRelativeConeBase q φ :=
  pushout.inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- On the original join leg, the slice-map classification is the transpose
of the corresponding join extension. -/
theorem coherentUnstraighteningHomEquiv_coneLeg (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (a : D) (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))) (coherentRealization.map p ≫ φ) ≫
      (coherentUnstraighteningHomEquiv p φ i a m).val =
        (coherentRealizationAdjunction.homEquiv _ D).symm
          ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) X)
            (m.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              ((coherentRealizationAdjunction.homEquiv S D) (φ ≫ i)))).val := by
  exact pushout.inl_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The classification is natural in the actual probe over the base. -/
theorem coherentUnstraighteningHomEquiv_naturality {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D)
    (m : Over.mk q ⟶ coherentUnstraightening (φ ≫ i) a) :
    (coherentUnstraighteningHomEquiv p φ i a ((Over.homMk f h : Over.mk p ⟶ Over.mk q) ≫ m)).val =
      coherentRelativeConeMap f h φ ≫ (coherentUnstraighteningHomEquiv q φ i a m).val := by
  let F := coherentUnstraighteningHomEquiv p φ i a ((Over.homMk f h : Over.mk p ⟶ Over.mk q) ≫ m)
  let G := coherentUnstraighteningHomEquiv q φ i a m
  apply pushout.hom_ext
  · rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc,
      coherentUnstraighteningHomEquiv_coneLeg, coherentUnstraighteningHomEquiv_coneLeg,
      ← coherentRealizationAdjunction.homEquiv_naturality_left_symm]
    apply congrArg (coherentRealizationAdjunction.homEquiv _ D).symm
    change ((simplicialOvercategoryHomEquiv _ X) ((f ≫ m.left) ≫ pullback.fst _ _)).val = _
    rw [Category.assoc]
    exact simplicialOvercategoryHomEquiv_naturality _ f _
  · rw [← Category.assoc]
    change coherentRelativeConeBase p φ ≫ F.val = (coherentRelativeConeBase p φ ≫ _ ) ≫ G.val
    rw [coherentRelativeConeMap_base, F.property.1, G.property.1]

private theorem tensorUnit_kanComplex : (𝟙_ SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let t := (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_ SSet.{u}))
  exact ⟨t.from _, t.hom_ext _ _⟩

private theorem emptyHom_kanComplex : ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  obtain ⟨j, hj⟩ := exists_ne i
  let x := (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    (SSet.horn.face i j hj)
  exact (f.app _ x).property.elim

private theorem walkingArrow_kanHom (K : SSet.{u}) [K.KanComplex] (x y : SimplicialWalkingArrow.asSCat K) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  change SimplicialWalkingArrow K at x y
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
  · exact tensorUnit_kanComplex
  · exact inferInstanceAs K.KanComplex
  · exact emptyHom_kanComplex
  · exact tensorUnit_kanComplex

/-- Q-singular complexes of Kan simplicial sets are Kan, using the actual
walking simplicial arrow with the specified forward Hom. -/
theorem coherentRightMappingSingular_kanComplex (K : SSet.{u}) [K.KanComplex] :
    ((rightMappingSingular coherentRealizationObjectsIso).obj K).KanComplex := by
  let C := SimplicialWalkingArrow.asSCat K
  let x := (coherentNerveVertexEquiv C).symm (SimplicialWalkingArrow.source K)
  let y := (coherentNerveVertexEquiv C).symm (SimplicialWalkingArrow.target K)
  let i := coherentNerveRightMappingIsoOfObjects (C := C)
    (SimplicialWalkingArrow.source K) (SimplicialWalkingArrow.target K)
  let : (simplicialNerveFunctor.obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _ (walkingArrow_kanHom K)
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have h : Fibration i.inv := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ i.inv h inferInstance

/-- The canonical comparison sends the specified forward Hom to the strict
fiber by the mate of the actual Q maximum projection. -/
def coherentUnstraighteningFiberComparison (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌) :
    (coherentUnstraighteningLabel φ s ⟶[SSet.{u}] a) ⟶ coherentUnstraighteningFiber φ a s :=
  (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
    (coherentUnstraighteningFiberIso φ a s).inv

/-- The strict-fiber isomorphism sends the canonical comparison to the
transpose of the actual Q maximum projection. -/
theorem coherentUnstraighteningFiberComparison_comp_iso (φ : coherentRealization.obj S ⟶ D)
    (a : D) (s : S _⦋0⦌) :
    coherentUnstraighteningFiberComparison φ a s ≫ (coherentUnstraighteningFiberIso φ a s).hom =
      (coherentRightMappingAdjunction.homEquiv _ _) (coherentRightMappingProjection.app _) := by
  simp only [coherentUnstraighteningFiberComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- If the specified forward Hom is Kan, the canonical map to the strict fiber
has a simplicial homotopy inverse. -/
theorem coherentUnstraighteningFiberComparison_homotopyInverse
    (φ : coherentRealization.obj S ⟶ D) (a : D) (s : S _⦋0⦌)
    [(coherentUnstraighteningLabel φ s ⟶[SSet.{u}] a).KanComplex] :
    HasSimplicialHomotopyInverse (coherentUnstraighteningFiberComparison φ a s) := by
  let H := coherentUnstraighteningLabel φ s ⟶[SSet.{u}] a
  let e := coherentUnstraighteningFiberIso φ a s
  let : ((rightMappingSingular coherentRealizationObjectsIso).obj H).KanComplex :=
    coherentRightMappingSingular_kanComplex H
  have hFib : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  let : (coherentUnstraighteningFiber φ a s).KanComplex :=
    @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom hFib inferInstance
  have hproj (X : SSet.{u}) : IsIso (toKanHomotopyCategory.map (coherentRightMappingProjection.app X)) :=
    isIso_map_rightMappingRealizationProjection coherentRealizationObjectsIso qOrdinals
      coherentRightMapping_preserves X
  have hMate := isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection hproj H
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp
  rw [coherentUnstraighteningFiberComparison, CategoryTheory.Functor.map_comp]
  infer_instance

end

end HigherToposTheory
